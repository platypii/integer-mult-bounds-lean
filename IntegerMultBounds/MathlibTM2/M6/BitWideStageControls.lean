module

public import IntegerMultBounds.MathlibTM2.M6.BitWindowWorkerSeed
public import IntegerMultBounds.MathlibTM2.M6.BitCompactBandStage

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)

/-- Load the wide stage's seven control words from the caller's sweep record,
preserving its live MOVE controls and every tape outside the loader. -/
theorem loadWideStageControls {P U : Type} {H Q T : ℕ} (body : P → Pr P H Q prime U)
    (archive : Fin (80+273) ↪ Fin H) (outer : Fin 6 ↪ Fin H) (dims : Fin 7 ↪ Fin H)
    (parent : Fin T ↪ Fin H) (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T)
    (cut : Fin T) (count : Fin 9 ↪ Fin T) (tmp buf : Fin T)
    (source : Fin 12 → Fin H) (unread : ∀ j : Fin 9, source (j.succ.castAdd 2) ≠ dims 6)
    (away : ∀ i (j : Fin 9), archive i ≠ source (j.succ.castAdd 2))
    (capacity : (fun {q : ℕ} (_ : Program 38 q prime) => q) (RecursiveRowsNodeHeaders.program 142080) ≤ Q)
    (outerOff : ∀ i j, outer i ≠ archive j) (dimsOff : ∀ i j, dims i ≠ archive j)
    (apart : ∀ i j, outer i ≠ dims j)
    (pa : ∀ i j, archive i ≠ parent j) (po : ∀ i j, outer i ≠ parent j)
    (pd : ∀ i j, dims i ≠ parent j) :
    ∃ code rate, ∀ (c : CutoffNodeInput) u S,
      MoveControls c r fields cut count tmp buf (embStk parent S) →
      (∀ i, S.R (source i) = nodeSeedWords c i) →
      (∀ i, S.L (archive i) = [] ∧ S.R (archive i) = []) →
      (∀ i, S.R (outer i) = []) → (∀ i, S.R (dims i) = []) →
      ∃ z F t, Exec body code (mk u S) t (mk z F) ∧ z.user = u.user ∧ CleanupBound S F t (rate*c.cells) ∧
        (∀ i j, F.R (archive (borrowedHeaders 80 i j)) =
          (Routines.hdr (helperAdjacentView (c.w+1) 1 (c.B*prime^(64*((c.w+1)*64))*c.stageFactor) i) j).map bitSymbol) ∧
        F.L (dims 4) = S.L (dims 4) ∧ StagePhaseControls c r fields cut count tmp buf parent dims F ∧
        ∀ j, (∀ i, archive i ≠ j) → (∀ i, outer i ≠ j) → (∀ i, dims i ≠ j) →
          F.L j = S.L j ∧ F.R j = S.R j := by
  obtain ⟨code,rate,load⟩ := loadCompactDimensions body archive outer dims (fun i : Fin 9 => source (i.succ.castAdd 2)) away capacity outerOff dimsOff apart
  let copy := bcopy (P := P) (Q := Q) (U := U) (A := prime) (parent cut) (dims 6) (archive 0) (archive 1)
  refine ⟨copy.seq code,142+rate,?_⟩
  intro c u S controls words free clear empty
  have distinct : [parent cut,dims 6,archive 0,archive 1].Nodup := by
    simp [List.nodup_cons,(pd 6 cut).symm,(pa 0 cut).symm,(pa 1 cut).symm,
      dimsOff,archive.injective.eq_iff]
  obtain ⟨v,same,start⟩ := bcopy_exec body distinct u S (free 0).2 (free 1).2
  let A := {S with R := Function.update S.R (dims 6) (S.R (parent cut) ++ S.R (dims 6))}
  have off j (h : j ≠ dims 6) : A.R j = S.R j := Function.update_of_ne h ..
  have read (j : Fin 9) : A.R (source (j.succ.castAdd 2)) = sweepSeedWords c j.succ := by
    rw [off _ (unread j)]
    simpa only [nodeSeedWords,Fin.addCases_left] using words (j.succ.castAdd 2)
  have loadedCut : A.R (dims 6) = sweepSeedWords c 0 := by
    change Function.update _ _ _ _ = _
    rw [Function.update_self,empty,List.append_nil]
    exact controls.stop
  obtain ⟨z,F,t,exec,user,paid,headers,loaded,_,_,frame⟩ := load c v A read
    (fun i => ⟨(free i).1,(off _ (dimsOff 6 i).symm).trans (free i).2⟩)
    (fun i => (off _ (apart i 6)).trans (clear i))
    (fun i => (off _ (dims.injective.ne (by have := i.isLt; intro h; apply_fun Fin.val at h; simp at h; omega))).trans (empty _))
    loadedCut
  have kept j a o d : F.L j = S.L j ∧ F.R j = S.R j :=
    ⟨(frame j a o d).1,(frame j a o d).2.trans (off j (d 6).symm)⟩
  have ready := controls.restore (F := embStk parent F) (fun j _ => kept _ (fun i => pa i j)
    (fun i => po i j) (fun i => pd i j))
  have cost : CleanupBound S A (6*(S.R (parent cut)).length+6) (142*c.cells) := by
    intro js nd
    change 6*(S.R (parent cut)).length+6+tapeCharge cleanupWeight js A ≤ tapeCharge cleanupWeight js S+142*c.cells
    have charge := prependedWordCharge S (dims 6) (S.R (parent cut)) js nd
    change tapeCharge cleanupWeight js A ≤ _ at charge
    have len : (S.R (parent cut)).length = c.root.width.size := by
      rw [show S.R (parent cut) = binSyms c.root.width.size c.cutoff from controls.stop]
      simp [binSyms]
    have room := c.remainderSetup_le 1
    omega
  exact ⟨z,F,_,start.seq exec,user.trans same,by simpa only [Nat.add_mul] using cost.seq paid,headers.1,headers.2,
    ⟨ready,loaded 0,loaded 1,loaded 2,loaded 3,loaded 4,loaded 5,loaded 6⟩,kept⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
