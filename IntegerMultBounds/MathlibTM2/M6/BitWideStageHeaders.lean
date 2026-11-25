module

public import IntegerMultBounds.MathlibTM2.M6.BitStageChartHeaders
public import IntegerMultBounds.MathlibTM2.M6.BitWindowWorkerSeed
public import IntegerMultBounds.MathlibTM2.M6.BitFlatDispatchedHandoff

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout
open Shared50ModularControl (prime)

/-- Input words shared by the flat stage and its corrected worker. -/
structure WideStageHeaders {H T : ℕ} (p : CutoffNodeInput) (header : Fin 127 → Fin 6 → Fin H)
    (flat inner : Fin 6 ↪ Fin H) (dims : Fin 7 ↪ Fin H) (parent : Fin T ↪ Fin H)
    (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T) (cut : Fin T) (count : Fin 9 ↪ Fin T)
    (tmp buf : Fin T) (S : Stacks H prime) : Prop where
  adjacent : ∀ i j, S.R (header i j) =
    (Routines.hdr (helperAdjacentView (p.w+1) 1 (p.idleWidth*142080) i) j).map bitSymbol
  flatWords : ∀ i, S.R (flat (i.castAdd 2)) = stageChartWords (p.w+1) (p.idleWidth*142080) false i
  innerWords : ∀ i, S.R (inner (i.castAdd 2)) = stageChartWords (p.w+1) (p.idleWidth*142080) true i
  controls : StagePhaseControls p r fields cut count tmp buf parent dims S

/-- Prepare the archive and both charts and install the same compact dimensions
on the worker's phase controls. The parent supplies the cutoff from its live control tape. -/
private theorem wideStageHeadersFromArchive {P U : Type} {H Q T : ℕ} (body : P → Pr P H Q prime U)
    (archive : Fin (80+273) ↪ Fin H) (flat inner : Fin 6 ↪ Fin H) (dims : Fin 7 ↪ Fin H)
    (parent : Fin T ↪ Fin H) (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T) (cut : Fin T)
    (count : Fin 9 ↪ Fin T) (tmp buf : Fin T)
    (capacity : (fun {q : ℕ} (_ : Program 38 q prime) => q) (RecursiveRowsNodeHeaders.program 142080) ≤ Q)
    (fa : ∀ i j, flat i ≠ archive j) (ia : ∀ i j, inner i ≠ archive j)
    (fi : ∀ i j, flat i ≠ inner j) (da : ∀ i j, dims i ≠ archive j)
    (df : ∀ i j, dims i ≠ flat j) (di : ∀ i j, dims i ≠ inner j)
    (pa : ∀ i j, parent i ≠ archive j) (pf : ∀ i j, parent i ≠ flat j)
    (pi : ∀ i j, parent i ≠ inner j) (pd : ∀ i j, parent i ≠ dims j) :
    ∃ code rate, ∀ (p : CutoffNodeInput) u (S : Stacks H prime),
      ParentArchiveInput p.node p.w (embStk archive S) →
      MoveControls p r fields cut count tmp buf (embStk parent S) →
      (∀ i, S.R (flat i) = []) → (∀ i, S.R (inner i) = []) →
      (∀ i, S.R (dims i) = []) →
      ∃ z F t, Exec body code (mk u S) t (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F t (rate*p.cells+8*(S.R (parent cut)).length+6) ∧
        WideStageHeaders p (fun i j => archive (borrowedHeaders 80 i j)) flat inner dims parent r fields cut count tmp buf F ∧
        (∀ j, (∀ i, archive i ≠ j) → (∀ i : Fin 4, flat (i.castAdd 2) ≠ j) →
          (∀ i : Fin 4, inner (i.castAdd 2) ≠ j) → (∀ i : Fin 4, dims (i.castAdd 3) ≠ j) → dims 6 ≠ j →
          F.L j = S.L j ∧ F.R j = S.R j) := by
  obtain ⟨prepare,A,setup⟩ := parentStageChartCallers body archive flat inner capacity fa ia fi
  let slots : Fin 5 ↪ Fin 7 := ⟨![0,1,2,3,6],by decide⟩
  let src : Fin 5 → Fin H := Fin.lastCases (parent cut) (fun i => inner (i.castAdd 2))
  have away (i j) : src i ≠ dims j := by
    induction i using Fin.lastCases with
    | last => exact pd cut j
    | cast i => simpa [src] using (di j (i.castAdd 2)).symm
  have regs (i : Fin 5) : [src i,dims (slots i),dims 4,dims 5].Nodup := by
    have a : slots i ≠ 4 := by fin_cases i <;> decide
    have b : slots i ≠ 5 := by fin_cases i <;> decide
    simp [List.nodup_cons,away,dims.injective.eq_iff,a,b]
  let dest := slots.trans dims
  obtain ⟨copy,load⟩ := installChildSeed body dest (Function.Embedding.refl _) src (dims 4) (dims 5)
    (fun i j => (away j _).symm) regs
  refine ⟨prepare.seq copy,A+57,?_⟩
  intro p u S input controls flatFree innerFree dimsFree
  let w := p.w+1
  let W := p.idleWidth*142080
  obtain ⟨v,E,n,start,user,paid,hdr,flatWords,innerWords,_,frame⟩ :=
    setup p u S input flatFree innerFree
  rw [p.stageTail] at hdr flatWords innerWords
  rw [p.stageCells] at paid
  let words : Fin 5 → List (Fin (prime+4)) := Fin.lastCases (S.R (parent cut)) (stageChartWords w W true)
  let seed : Stacks 5 prime := ⟨[],[],fun _ => [],words⟩
  have keep j := frame (dims j) (fun i => (da j i).symm) (fun i => (df j _).symm) (fun i => (di j _).symm)
  have parentAt j := frame (parent j) (fun i => (pa j i).symm) (fun i => (pf j _).symm) (fun i => (pi j _).symm)
  obtain ⟨z,R,m,finish,last,bill,out,off⟩ := load seed v E (by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [seed,src,words,Function.Embedding.refl_apply,Fin.lastCases_last] using (parentAt cut).2
    | cast i => simpa [seed,src,words] using innerWords i)
    (fun i => (keep _).2.trans (dimsFree _)) ((keep _).2.trans (dimsFree 4)) ((keep _).2.trans (dimsFree 5))
  refine ⟨z,{E with R := R},n+m,start.seq finish,last.trans user,?_,⟨?_,?_,?_,?_⟩,?_⟩
  · have total := paid.seq bill
    intro js nd
    apply (total js nd).trans
    apply Nat.add_le_add_left
    have charge := stageChartLoadCost w W (Nat.mul_pos p.idlePositive (by decide)) true
    change seedLoadBill _ ≤ 57*p.cells at charge
    change A*p.cells+seedLoadBill words ≤ _
    unfold seedLoadBill at charge ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [words,Fin.lastCases_castSucc,Fin.lastCases_last,Nat.add_mul]
    omega
  · exact fun i j => (off _ (fun k => da _ _)).trans (hdr i j)
  · exact fun i => (off _ (fun k => df _ _)).trans (flatWords i)
  · exact fun i => (off _ (fun k => di _ _)).trans (innerWords i)
  · have stored (i : Fin 5) : R (dest i) = words i := out i (fun miss => False.elim (miss i rfl))
    have loaded (i : Fin 4) : R (dims (i.castAdd 3)) = stageChartWords w W true i := by
      have eq : slots i.castSucc = i.castAdd 3 := by fin_cases i <;> rfl
      simpa only [dest,Function.Embedding.trans_apply,eq,words,Fin.lastCases_castSucc] using stored i.castSucc
    have fixed (j : Fin 7) (h : ∀ i, slots i ≠ j) := (off (dims j) (fun i => dims.injective.ne (h i))).trans (keep j).2
    have suffix : (prime^w)^112*W = p.stageWidth := by
      dsimp only [W,w]
      rw [← p.stageTail]
      simp only [CutoffNodeInput.stageWidth,Nat.mul_assoc]
    refine ⟨controls.restore (fun j _ => ?_),loaded 0,?_,loaded 2,loaded 3,?_,?_,?_⟩
    · have before := frame (parent j) (fun i => (pa j i).symm) (fun i => (pf j _).symm) (fun i => (pi j _).symm)
      exact ⟨before.1,(off _ (fun i => (pd j _).symm)).trans before.2⟩
    · rw [← suffix]
      exact loaded 1
    · exact (fixed 4 (by intro i; fin_cases i <;> decide)).trans (dimsFree 4)
    · exact (fixed 5 (by intro i; fin_cases i <;> decide)).trans (dimsFree 5)
    · have atCut : dest (Fin.last 4) = dims 6 := congrArg dims (by decide : slots (Fin.last 4) = 6)
      exact (show R (dims 6) = S.R (parent cut) from by
        simpa only [atCut,words,Fin.lastCases_last] using stored (Fin.last 4)).trans controls.stop
  · intro j a f i d last
    have apart (k : Fin 5) : dest k ≠ j := by
      fin_cases k
      · exact d 0
      · exact d 1
      · exact d 2
      · exact d 3
      · exact last
    exact ⟨(frame j a f i).1,(off j apart).trans (frame j a f i).2⟩

/-- Prepare the archive and both charts and install the same compact dimensions
on the worker's phase controls. The parent supplies the cutoff from its live control tape. -/
theorem wideStageHeaders {P U : Type} {H Q T : ℕ} (body : P → Pr P H Q prime U)
    (archive : Fin (80+273) ↪ Fin H) (flat inner : Fin 6 ↪ Fin H) (dims : Fin 7 ↪ Fin H)
    (parent : Fin T ↪ Fin H) (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T) (cut : Fin T)
    (count : Fin 9 ↪ Fin T) (tmp buf : Fin T)
    (source : Fin 9 → Fin H) (away : ∀ i j, archive i ≠ source j)
    (capacity : (fun {q : ℕ} (_ : Program 38 q prime) => q) (RecursiveRowsNodeHeaders.program 142080) ≤ Q)
    (fa : ∀ i j, flat i ≠ archive j) (ia : ∀ i j, inner i ≠ archive j)
    (fi : ∀ i j, flat i ≠ inner j) (da : ∀ i j, dims i ≠ archive j)
    (df : ∀ i j, dims i ≠ flat j) (di : ∀ i j, dims i ≠ inner j)
    (pa : ∀ i j, parent i ≠ archive j) (pf : ∀ i j, parent i ≠ flat j)
    (pi : ∀ i j, parent i ≠ inner j) (pd : ∀ i j, parent i ≠ dims j) :
    ∃ code rate, ∀ (p : CutoffNodeInput) u (S : Stacks H prime),
      (∀ i, S.R (source i) = sweepSeedWords p i.succ) →
      (∀ i, S.L (archive i) = [] ∧ S.R (archive i) = []) →
      MoveControls p r fields cut count tmp buf (embStk parent S) →
      (∀ i, S.R (flat i) = []) → (∀ i, S.R (inner i) = []) →
      (∀ i, S.R (dims i) = []) →
      ∃ z F t, Exec body code (mk u S) t (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F t (rate*p.cells+8*(S.R (parent cut)).length+6) ∧
        WideStageHeaders p (fun i j => archive (borrowedHeaders 80 i j)) flat inner dims parent r fields cut count tmp buf F ∧
        (∀ j, (∀ i, archive i ≠ j) → (∀ i : Fin 4, flat (i.castAdd 2) ≠ j) →
          (∀ i : Fin 4, inner (i.castAdd 2) ≠ j) → (∀ i : Fin 4, dims (i.castAdd 3) ≠ j) → dims 6 ≠ j →
          F.L j = S.L j ∧ F.R j = S.R j) := by
  have regs i : [source i,archive (parentArchivePorts i),archive 0,archive 1].Nodup := by
    have zero := (by decide : ∀ i, parentArchivePorts i ≠ 0) i
    have one := (by decide : ∀ i, parentArchivePorts i ≠ 1) i
    simp [List.nodup_cons,fun j => (away j i).symm,archive.injective.eq_iff,zero,one]
  obtain ⟨load,write⟩ := loadParentArchiveSeed body archive source (archive 0) (archive 1)
    (fun i j => away _ _) regs
  obtain ⟨prepare,A,run⟩ := wideStageHeadersFromArchive body archive flat inner dims parent r fields cut
    count tmp buf capacity fa ia fi da df di pa pf pi pd
  refine ⟨load.seq prepare,(133*142080+65)+A,?_⟩
  intro p u S words vacant controls flatFree innerFree dimsFree
  obtain ⟨v,D,n,start,user,price,stored,keep⟩ := write p.node p.w u S words vacant (vacant 0).2 (vacant 1).2
  have input : ParentArchiveInput p.node p.w (embStk archive D) :=
    parentInput_congr (funext (fun i => (stored i).1.symm)) (funext (fun i => (stored i).2.symm))
      (parentArchiveSeed_ready p.node p.w)
  have saved j := keep (parent j) (fun i => (pa j i).symm)
  obtain ⟨z,F,m,finish,last,bill,ready,frame⟩ :=
    run p v D input (controls.restore (fun j _ => saved j))
      (fun i => (keep _ (fun j => (fa i j).symm)).2.trans (flatFree i))
      (fun i => (keep _ (fun j => (ia i j).symm)).2.trans (innerFree i))
      (fun i => (keep _ (fun j => (da i j).symm)).2.trans (dimsFree i))
  refine ⟨z,F,n+m,start.seq finish,last.trans user,?_,ready,?_⟩
  · intro js nd
    apply ((price.seq bill) js nd).trans
    rw [(saved cut).2,Nat.add_mul]
    have bound := archiveSeedLoadCost p
    omega
  · intro j a f i d h
    have b := frame j a f i d h
    exact ⟨b.1.trans (keep j a).1,b.2.trans (keep j a).2⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
