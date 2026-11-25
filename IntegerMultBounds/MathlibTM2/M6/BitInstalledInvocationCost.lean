module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledStageBlocks

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance installedInvocationCostNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- COPY uses its lifecycle index. Each outer phase uses its scheduled MOVE index. -/
abbrev StagePhaseIndex (part : Option Bool) := Fin (match part with
  | none => Copy.lifecycles.length
  | some b => (selectedPhaseSchedule b).1.length)

def invocationPart (j : Fin 3) : Option Bool := if j = 1 then none else some (j == 2)

/-- Local work of an installed phase, including its shared-owner compaction. -/
noncomputable def installedPhaseWork (N L : ℕ) (p : CutoffNodeInput) (part : Option Bool)
    (setup swaps rate basisRate : StagePhaseIndex part → ℕ) : ℕ :=
  let V := (prime^(p.w+1))^16*p.stageWidth
  let stock := 2*V+4
  let base := fun j => 2000001100*p.cells+4*(N+intervalSplitTapes+1)+2+
    rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells)
  match part, base, basisRate with
  | some b, base, basisRate =>
    let k := (selectedPhaseSchedule b).1.length
    178*k*p.cells+k*(8*p.root.width.size+6)+2+max 1 k*(300*p.cells)+
      ((List.ofFn (fun j => base j+3*stock+basisRate j*V+390+142081*(stock+14*V+19)+1)).sum+1)+4*L+1
  | none, base, basisRate =>
    let windows := List.ofFn (fun j : CopyIndex => base j+basisRate j*V+390+
      39*(75*V*142088+6)+13*(76*(Copy.lifecycles[j.val].targets.length+2)*V*142088+12)+22*V+35)
    (178*9*p.cells+9*(8*p.root.width.size+6)+2)+(2700*p.cells+(windows.sum+1))+4*L+1+
      142081*(stock+14*V+19)+1

private def ScaleBound (f : CutoffNodeInput → ℕ) : Prop :=
  ∃ C : ℕ, ∀ p, f p ≤ C*((1+swapVolumeRate p.w)*p.cells)

private theorem scaleCells : ScaleBound (fun p => p.cells) := by
  refine ⟨1,fun p => ?_⟩
  simp [Nat.add_mul]

private theorem scaleSwap : ScaleBound (fun p => swapVolumeRate p.w*p.cells) := by
  refine ⟨1,fun p => ?_⟩
  simp [Nat.add_mul]

private theorem scaleConst (n : ℕ) : ScaleBound (fun _ => n) := by
  refine ⟨n,fun p => Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) ?_)⟩
  have := p.remainderSetup_le 1
  omega

private theorem scaleWidth : ScaleBound (fun p => p.root.width.size) := by
  refine ⟨142,fun p => ?_⟩
  have := p.remainderSetup_le 1
  have width : p.root.width.size ≤ 142*p.cells := by omega
  exact width.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega)))


private theorem scaleAdd {f g : CutoffNodeInput → ℕ} (hf : ScaleBound f) (hg : ScaleBound g) :
    ScaleBound (fun p => f p+g p) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun p => Nat.add_mul .. ▸ Nat.add_le_add (ha p) (hb p)⟩

private theorem scaleMul (a : ℕ) {f : CutoffNodeInput → ℕ} (h : ScaleBound f) :
    ScaleBound (fun p => a*f p) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨a*b,fun p => ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left a (hb p)

private theorem scaleSum {n : ℕ} {f : Fin n → CutoffNodeInput → ℕ} (h : ∀ j, ScaleBound (f j)) :
    ScaleBound (fun p => (List.ofFn (fun j => f j p)).sum) := by
  choose C bound using h
  refine ⟨∑ j, C j,fun p => ?_⟩
  change (List.ofFn (fun j => f j p)).sum ≤ _
  rw [List.sum_ofFn,Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _ => bound j p)

private theorem scaleProgram (setup swaps : ℕ) :
    ScaleBound (fun p => (setup+swaps*swapVolumeRate p.w)*p.cells) := by
  simp only [Nat.add_mul,Nat.mul_assoc]
  exact scaleAdd (scaleMul setup scaleCells) (scaleMul swaps scaleSwap)

private theorem scaleMulRight (a : ℕ) {f : CutoffNodeInput → ℕ} (h : ScaleBound f) :
    ScaleBound (fun p => f p*a) := by simpa only [Nat.mul_comm _ a] using scaleMul a h

/-- The phase compiler chooses all constants before the recursive node is known. -/
theorem installedPhaseWork_bound (N L : ℕ) (part : Option Bool)
    (setup swaps rate basisRate : StagePhaseIndex part → ℕ) :
    ∃ C : ℕ, ∀ p, installedPhaseWork N L p part setup swaps rate basisRate ≤
      C*((1+swapVolumeRate p.w)*p.cells) := by
  change ScaleBound _
  cases part <;> unfold installedPhaseWork <;> simp only [CutoffNodeInput.stageCells]
  all_goals
    with_reducible repeat' first
      | exact scaleCells
      | exact scaleWidth
      | exact scaleConst _
      | exact scaleProgram _ _
      | apply scaleAdd
      | apply scaleMul
      | apply scaleMulRight
      | apply scaleSum
      | intro j


noncomputable def framedCopyWork (T G : ℕ) (setup swaps rate basisRate : CopyIndex → ℕ) (p : CutoffNodeInput) :=
  let V := (prime^(p.w+1))^16*p.stageWidth
  let stockLimit := 2*V+4
  let overhead := fun j : CopyIndex => (prime+9)*(600*p.cells)+2000001100*p.cells+3*(1192*p.cells+4)+4*T+2+rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells)+
      basisRate j*V+390+39*(75*V*142088+6)+13*(76*(Copy.lifecycles[j.val].targets.length+2)*V*142088+12)+22*V+35
  (((178*9*p.cells+9*(8*p.root.width.size+6)+2)+2700*p.cells)+((List.ofFn overhead).sum+1)+4*G+1+142081*(stockLimit+14*V+19)+1)

noncomputable def framedMoveWork (T G : ℕ) (b : Bool) (setup swaps rate basisRate scalarRate : Fin (selectedPhaseSchedule b).1.length → ℕ) (p : CutoffNodeInput) :=
  let V := (prime^(p.w+1))^16*p.stageWidth
  let stock := 2*V+4
  let count := (selectedPhaseSchedule b).1.length
  let overhead := fun j => (prime+9)*(600*p.cells)+2000001100*p.cells+3*(1192*p.cells+4)+4*T+2+rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells)+
      3*(stock+scalarRate j*V)+basisRate j*V+390+scalarRate j*V+142081*(stock+14*V+19)+1
  ((178*count*p.cells+count*(8*p.root.width.size+6)+2)+max 1 count*(300*p.cells)+
        ((List.ofFn overhead).sum+1)+4*G+1)

theorem framedCopyWork_bound (T G : ℕ) (setup swaps rate basisRate : CopyIndex → ℕ) :
    ∃ C : ℕ, ∀ p, framedCopyWork T G setup swaps rate basisRate p ≤ C*((1+swapVolumeRate p.w)*p.cells) := by
  change ScaleBound _
  unfold framedCopyWork
  simp only [CutoffNodeInput.stageCells]
  with_reducible repeat' first
    | exact scaleCells
    | exact scaleWidth
    | exact scaleConst _
    | exact scaleProgram _ _
    | apply scaleAdd
    | apply scaleMul
    | apply scaleMulRight
    | apply scaleSum
    | intro j

theorem framedMoveWork_bound (T G : ℕ) (b : Bool) (setup swaps rate basisRate scalarRate : Fin (selectedPhaseSchedule b).1.length → ℕ) :
    ∃ C : ℕ, ∀ p, framedMoveWork T G b setup swaps rate basisRate scalarRate p ≤ C*((1+swapVolumeRate p.w)*p.cells) := by
  change ScaleBound _
  unfold framedMoveWork
  simp only [CutoffNodeInput.stageCells]
  with_reducible repeat' first
    | exact scaleCells
    | exact scaleWidth
    | exact scaleConst _
    | exact scaleProgram _ _
    | apply scaleAdd
    | apply scaleMul
    | apply scaleMulRight
    | apply scaleSum
    | intro j

theorem invocationWorkBound (work : Fin 3 → CutoffNodeInput → ℕ)
    (bounded : ∀ j, ∃ C : ℕ, ∀ p, work j p ≤ C*((1+swapVolumeRate p.w)*p.cells)) :
    ∃ C : ℝ, ∀ p, ((work 0 p+(work 1 p+work 2 p) : ℕ) : ℝ) ≤
      C*((p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau) := by
  choose coeff bound using bounded
  let A := coeff 0+(coeff 1+coeff 2)
  let K := 3808275+LeafCore.C
  refine ⟨(A : ℝ)*(1+K),?_⟩
  intro p
  have localBound : work 0 p+(work 1 p+work 2 p) ≤ A*((1+swapVolumeRate p.w)*p.cells) := by
    simpa only [A,Nat.add_mul] using Nat.add_le_add (bound 0 p) (Nat.add_le_add (bound 1 p) (bound 2 p))
  let power := ((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau
  have one : 1 ≤ power := Real.one_le_rpow (by exact_mod_cast Nat.le_add_left 1 p.w)
    M8.Machine.BudgetBound.exponent_range.1.le
  have cost : 1+(swapVolumeRate p.w : ℝ) ≤ (1+K)*power := by
    rw [add_mul,one_mul]
    exact add_le_add one (swapVolumeRate_le p.w)
  apply (Nat.cast_le (α := ℝ).mpr localBound).trans
  push_cast
  calc
    _ ≤ (A : ℝ)*(((1+K)*power)*p.cells) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by dsimp [power]; push_cast; ring

/-- All local work in the wide invocation fits the physical row-swap exponent,
uniformly over the node data and the cutoff. -/
theorem installedInvocationWork_bound (N : ℕ) (L : Fin 3 → ℕ)
    (setup swaps rate basisRate : ∀ j, StagePhaseIndex (invocationPart j) → ℕ) :
    ∃ C : ℝ, ∀ p : CutoffNodeInput,
      let work := fun j => installedPhaseWork N (L j) p (invocationPart j) (setup j) (swaps j) (rate j) (basisRate j)
      ((work 0+(work 1+work 2) : ℕ) : ℝ) ≤
        C*((p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau) := by
  exact invocationWorkBound _ (fun j => installedPhaseWork_bound N (L j) (invocationPart j)
    (setup j) (swaps j) (rate j) (basisRate j))

end IntegerMultBounds.MathlibTM2.M6.BitNode
