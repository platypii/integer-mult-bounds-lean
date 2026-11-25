module

public import IntegerMultBounds.MathlibTM2.M6.BitPreparedStageWindow
public import IntegerMultBounds.MathlibTM2.M6.BitPreparedWidePrefix
@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance wideSixNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

private theorem firstSixBill (time : ℕ → ℕ) :
    ((nodeProgram.take 6).map (wideChildBill time)).sum =
      ((nodeProgram.take 4).map (wideChildBill time)).sum +
        (wideChildBill time (.stage 2)+∑ j : Fin idleCopies.length, time (idleDirectoryIndex (1,j)).val) := by
  rw [show nodeProgram.take 6 = nodeProgram.take 4 ++ [.stage 2,.remainder 1] from rfl,
    List.map_append,List.sum_append,List.map_cons,List.map_cons,List.map_nil,List.sum_cons,List.sum_cons,List.sum_nil,Nat.add_zero]
  rfl

/-- The first six entries of the selected node schedule on one owner bank. -/
theorem preparedWideSix {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (idleSource temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (first : WideStageOn blocks 0 registers directory counters split temp buffer D R dst host)
    (second : WideStageOn blocks 1 registers directory counters split temp buffer D R dst host)
    (third : WideStageOn blocks 2 registers directory counters split temp buffer D R dst host)
    (installed : ∀ w : Fin 9, ∀ j : Fin idleCopies.length, IdlePackOn blocks registers directory counters split
      idleSource temp buffer D R dst host w idleCopies[j.val].2 (idleDirectoryIndex (w,j))) :
    wideNodeStates ≤ Q →
    let caller := Fin.castAddEmb N (n := T)
    let regs := registers.trans caller
    let fields := caller ∘ directory
    let count := counters.trans caller
    let bank := split.trans caller
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    let reset := parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer
    reset.Nodup → idleSource ∉ reset → (∀ j k, bank j ≠ regs k) → (∀ j, caller idleSource ≠ bank j) →
    ∃ (H : ℕ) (live : Fin (142081+2) ↪ Fin H) (control : Fin (T+N) ↪ Fin H)
      (source : Fin 9 ↪ Fin H) (F : Type)
      (machine : F → Pr F H Q prime U) (program : Pr F H Q prime U) (cost : CutoffNodeInput → ℕ),
      (∃ C : ℝ, ∀ p, (cost p : ℝ) ≤ C*((p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)) ∧
      (∀ i j, live i ≠ source j) ∧ (∀ i j, control i ≠ source j) ∧
      (∀ i j, live i ≠ control j) ∧
    ∀ localRate leafRate : ℝ, D ≤ localRate → R ≤ leafRate → ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      let child := fun stage phase j => stagePhaseChild stage phase (invocationPart j)
      64*p.cutoff < 49*(p.w+1) →
      (∀ stage ∈ ([0,1,2] : List (Fin 9)), ∀ phase j i, 4096*p.cutoff < 49*(nodeChildren5[(child stage phase j i).val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
          localRate leafRate p (child stage phase j i)) →
      let V := p.cells
      let time := fun i : ℕ => if h : i < nodeChildren5.length then
        cutoffTreeBudget localRate leafRate p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ⟨i,h⟩) else 0
      let idx (w : Fin 9) (j : Fin idleCopies.length) := idleDirectoryIndex (w,j)
      (∀ w ∈ ([0,1] : List (Fin 9)), ∀ j, 4096*p.cutoff < 49*(nodeChildren5[(idx w j).val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))) localRate leafRate p (idx w j)) →
      WideProgramRun machine program live control source V
        (fun C S => MoveControls p r fields cut count (caller temp) (caller buffer) C ∧
          ∀ i, S.R i = sweepSeedWords p i.succ)
        (Set.range (fun j : Fin (p.idleWidth*142080) => fun v =>
          flatWindowEquiv (p.w+1) (p.idleWidth*142080) (windowState (p.w+1) v,j)))
        (nodeProgram.take 6) (cost p+((nodeProgram.take 6).map (wideChildBill time)).sum) := by
  have left := preparedWidePrefix blocks registers directory counters split idleSource temp buffer D R dst host first second (installed 0)
  have right := preparedStageWindow blocks 2 1 registers directory counters split idleSource temp buffer D R dst host third (installed 1)
  intro room caller regs fields count bank r cut reset unique so bo sb
  obtain ⟨m,x,c,s,_,_,A,f,ac,L,lb,xs,cs,_,xc,_,_,runL⟩ := left room unique so bo sb
  obtain ⟨n,y,d,t,B,g,bc,M,mb,yt,dt,yd,runR⟩ := right room unique so bo sb
  obtain ⟨place,join⟩ := wideProgramJoin x c s y d t xc xs cs yd yt dt f g ac bc
  let front := Fin.castAddEmb n (n := m)
  refine ⟨_,x.trans front,c.trans front,s.trans front,A ⊕ B,Sum.elim (fun k => embProg front Sum.inl (f k)) (fun k => embProg place Sum.inr (g k)),(embProg front Sum.inl ac).seq (embProg place Sum.inr bc),fun p => L p+M p,
    ?_,fun i j => front.injective.ne (xs i j),fun i j => front.injective.ne (cs i j),
    fun i j => front.injective.ne (xc i j),?_⟩
  · obtain ⟨C,h⟩ := lb
    obtain ⟨E,k⟩ := mb
    exact ⟨C+E,fun p => by simpa only [Nat.cast_add,add_mul] using add_le_add (h p) (k p)⟩
  intro localRate leafRate localRoom leafRoom p pos rows align off child wide rec V time idx idleRec
  let before := ((nodeProgram.take 4).map (wideChildBill time)).sum
  let after := wideChildBill time (.stage 2)+∑ j : Fin idleCopies.length, time (idx 1 j).val
  have pieces : nodeProgram.take 6 = nodeProgram.take 4 ++ [.stage 2,.remainder 1] := rfl
  have total : ((nodeProgram.take 6).map (wideChildBill time)).sum = before+after := firstSixBill time
  rw [total,pieces]
  change WideProgramRun _ _ _ _ _ _ _ _ _ (L p+M p+(before+after))
  rw [show L p+M p+(before+after) = (L p+before)+(M p+after) by omega]
  apply join
  · intro P P' S S' same words h
    exact ⟨h.1.restore (fun j _ => same j),fun i => (words i).2.trans (h.2 i)⟩
  · intro data u S live stock h free
    obtain ⟨z,F,n,out,exec,user,paid,ready,compact,cp,sp,_,act⟩ :=
      runL localRate leafRate localRoom leafRoom p pos rows align off wide (fun i hi => rec i (List.mem_append_left [2] hi)) (idleRec 0 (by simp)) data u S live stock h.1 h.2 free
    exact ⟨z,F,n,out,exec,user,paid,ready,compact,cp,sp,fun _ ⟨j,eq⟩ => eq ▸ act j⟩
  · dsimp only [after]
    rw [← Nat.add_assoc (M p)]
    exact runR localRate leafRate localRoom leafRoom p pos rows align off wide (rec 2 (by simp)) (idleRec 1 (by simp))

end IntegerMultBounds.MathlibTM2.M6.BitNode
