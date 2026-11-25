module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledInvocationCost
public import IntegerMultBounds.MathlibTM2.M6.BitChildDirectoryBill
public import IntegerMultBounds.MathlibTM2.M6.BitNodeHandoff

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance wideIdleCostNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- Nonrecursive work for one entry in the wide idle directory. -/
noncomputable def wideIdleLocal (N B G setup swaps rate : ℕ) (p : CutoffNodeInput) :=
  let M := prime^(p.w+1)
  let W := p.idleWidth*142080
  300*p.cells+(18*M.size+8*W.size+8*(p.w+1)+11*(p.w+1).size+53)+
    2000001100*p.cells+4*(N+intervalSplitTapes+1)+2+4*(2*p.cells+4)+
    rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)+4*(B-1)+1+4*G+1+14*p.cells+19

/-- Separate the linear directory work from the cost of physical swaps. -/
theorem wideIdleLocal_split {k : ℕ} (N B G : ℕ) (setup swaps rate : Fin k → ℕ) :
    ∃ A : ℕ, ∀ p, (∑ j, wideIdleLocal N B G (setup j) (swaps j) (rate j) p) ≤
      (A + (∑ j, rate j * swaps j) * swapVolumeRate p.w) * p.cells := by
  let coeff j := 2000002000+4*(N+intervalSplitTapes+1)+4*(B-1)+4*G+rate j*(1+setup j)
  let A := ∑ j, coeff j
  refine ⟨A,?_⟩
  intro p
  let M := prime^(p.w+1)
  let W := p.idleWidth*142080
  have hm : 0 < M := pow_pos Shared50ModularControl.prime_prime.pos _
  have hw : 0 < W := Nat.mul_pos p.idlePositive (by decide)
  have mass : M ≤ p.cells := (Nat.le_self_pow (by decide : 128 ≠ 0) M).trans (Nat.le_mul_of_pos_right _ hw)
  have width : W ≤ p.cells := Nat.le_mul_of_pos_left _ (pow_pos hm 128)
  have digits (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have msize := (digits M).trans mass
  have wsize := (digits W).trans width
  have atom : p.w+1 ≤ p.cells := (Nat.lt_pow_self Shared50ModularControl.prime_prime.one_lt).le.trans mass
  have atomSize := (digits _).trans atom
  have one : 1 ≤ p.cells := hm.trans_le mass
  have entry j : wideIdleLocal N B G (setup j) (swaps j) (rate j) p ≤
      (coeff j + rate j * swaps j * swapVolumeRate p.w) * p.cells := by
    have fixed := Nat.mul_le_mul_left (4*(N+intervalSplitTapes+1)+4*(B-1)+4*G) one
    have paid := Nat.mul_le_mul_left (rate j) one
    dsimp only [wideIdleLocal,coeff]
    dsimp only [M,W] at msize wsize
    simp only [Nat.add_mul,Nat.mul_one,Nat.mul_add,← Nat.mul_assoc] at fixed paid ⊢
    omega
  simpa only [Nat.add_mul,Finset.sum_add_distrib,← Finset.sum_mul,A] using Finset.sum_le_sum (fun j _ => entry j)

theorem wideIdleLocal_bound {k : ℕ} (N B G : ℕ) (setup swaps rate : Fin k → ℕ) :
    ∃ C : ℝ, ∀ p, ((∑ j, wideIdleLocal N B G (setup j) (swaps j) (rate j) p : ℕ) : ℝ) ≤
      C*((p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau) := by
  obtain ⟨A, bound⟩ := wideIdleLocal_split N B G setup swaps rate
  let B' := ∑ j, rate j * swaps j
  let K := 3808275+LeafCore.C
  refine ⟨A+B'*K,fun p => ?_⟩
  let power := ((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau
  have powOne : 1 ≤ power := Real.one_le_rpow (by exact_mod_cast Nat.le_add_left 1 p.w)
    M8.Machine.BudgetBound.exponent_range.1.le
  have cost := Nat.cast_le (α := ℝ).mpr (bound p)
  change _ ≤ (((A+B'*swapVolumeRate p.w)*p.cells : ℕ) : ℝ) at cost
  simp only [Nat.cast_mul,Nat.cast_add] at cost
  have fixed := mul_le_mul_of_nonneg_left powOne (Nat.cast_nonneg A)
  have swap := mul_le_mul_of_nonneg_left (swapVolumeRate_le p.w) (Nat.cast_nonneg B')
  apply cost.trans
  calc
    _ ≤ ((A:ℝ)*power+B'*(K*power))*p.cells :=
      mul_le_mul_of_nonneg_right (add_le_add (by simpa using fixed) swap) (Nat.cast_nonneg _)
    _ = _ := by dsimp [power]; ring


/-- Adjacent exchanges in the forward and reverse passes of the first idle window. -/
theorem firstIdlePack_roundTrip :
    (idleCopies.map (fun k =>
      let e := idleInterval 0 k.2
      let lo := e.1+1
      let hi := e.2+1
      2*(intervalPackSchedule lo (hi-lo) (64-hi+lo)).length)).sum = 32394240 := by
  have counts : BitHosting.copyCounts 0 = List.replicate 222 1 := by decide +kernel
  have interval (c : Fin 222) : idleInterval 0 c = (8,14) := by
    have count : BitHosting.copyCount 0 c = 1 := by
      change (BitHosting.copyCounts 0).getD c.val 0 = 1
      rw [counts,List.getD_eq_getElem?_getD,List.getElem?_replicate_of_lt c.isLt]
      rfl
    change (7*BitHosting.idleSource 0+8*BitHosting.copyCount 0 c,7*BitHosting.idleTarget 0) = _
    rw [count]
    rfl
  simp only [interval,intervalPackSchedule,List.length_append,List.length_map,middleTailSchedule_length]
  rw [List.map_const',List.sum_replicate_nat,idleCopies_length]

def pieceChildCost (stage idle : Fin 9 → ℕ) : Piece → ℕ
  | .stage i => stage i
  | .remainder i => if h : i < 9 then idle ⟨i,h⟩ else 0
  | .bridge .. | .exchangeSides => 0

theorem pieceChildCost_firstFour (stage idle : Fin 9 → ℕ) :
    ((nodeProgram.take 4).map (pieceChildCost stage idle)).sum = stage 0+stage 1+idle 0 := by
  change stage 0+(stage 1+(idle 0+(0+0))) = _
  omega

/-- Recursive child time charged by one scheduled piece. -/
noncomputable def wideChildBill (time : ℕ → ℕ) := pieceChildCost
  (fun i => ((List.range' (stageChildStart i) (stageRuns.flatMap (fun _ => Geometry.Moves.localPaid)).length).map time).sum)
  (fun i => ∑ j : Fin idleCopies.length, time (idleDirectoryIndex (i,j)).val)

theorem wideChildBill_sum (time : ℕ → ℕ) :
    (nodeProgram.map (wideChildBill time)).sum = ∑ j : Fin nodeChildren5.length, time j.val := by
  let stage := fun i => wideChildBill time (.stage i)
  let idle (i : Fin 9) := ∑ j : Fin idleCopies.length, time (idleDirectoryIndex (i,j)).val
  let base := nodeHandoffCost 0 (fun _ => 0) (fun _ => 0)
  have split (p : Piece) : nodeHandoffCost 0 stage idle p = wideChildBill time p + base p := by
    cases p with
    | remainder i => by_cases h : i < 9 <;> simp [nodeHandoffCost,wideChildBill,pieceChildCost,base,idle,h]
    | _ => simp [nodeHandoffCost,wideChildBill,pieceChildCost,base,stage]
  have charge (ps : List Piece) : (ps.map (nodeHandoffCost 0 stage idle)).sum =
      (ps.map (wideChildBill time)).sum + (ps.map base).sum := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons,List.sum_cons,ih,split p]; omega
  have total := charge nodeProgram
  rw [nodeHandoffCost_sum,show (nodeProgram.map base).sum = _ from nodeHandoffCost_sum 0 (fun _ => 0) (fun _ => 0)] at total
  simp only [Finset.sum_const_zero] at total
  have directory : (∑ i,stage i)+(∑ i,idle i) = _ := nodeChildDirectoryBill time
  omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
