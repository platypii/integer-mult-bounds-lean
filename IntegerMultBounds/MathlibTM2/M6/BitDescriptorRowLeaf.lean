module

public import IntegerMultBounds.MathlibTM2.M6.BitDescriptorIntervalEntry
public import IntegerMultBounds.MathlibTM2.M6.BitRoleCutoff
public import IntegerMultBounds.MathlibTM2.M6.BitStoppedRoleHandoff

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

/-- The stopped row program on the same seven input words as an active row. -/
theorem descriptorRowLeaf [M8.Machine.Net] {U : Type} {Q : ℕ} (capacity : columnCapacity ≤ Q) :
    ∃ (C : ℝ) (N : ℕ) (body : Empty → Pr Empty N Q prime U) (code : Pr Empty N Q prime U)
      (src dst : Fin (142081+2) ↪ Fin N) (slots : Fin 7 ↪ Fin N), 0 ≤ C ∧
      (∀ i j, slots i ≠ src j) ∧
      (∀ j : Fin 2, dst (j.natAdd 142081) = src (j.natAdd 142081)) ∧
    ∀ (lane : Descriptor), 0 < volume prime lane → 0 < lane.width → ∀ (cut : List (Fin (prime+4))),
      ∃ seed : Stacks N prime, (∀ i, seed.L i = []) ∧ seed.R (slots 0) = cut ∧
        (∀ i : Fin 6, seed.R (slots i.succ) = (Routines.hdr lane i).map bitSymbol) ∧
        (∀ j, (∀ i, slots i ≠ j) → seed.R j = []) ∧
        PackedPieceHandoffWithCharge cleanupWeight (volume prime lane)
          (fun x y => ∀ r : Fin 142080, y r.castSucc =
            Shared50RecursiveNodeRows.transpose (one_dvd lane.rows) (x r.castSucc))
          body code src dst seed ⌊(C*(lane.width : ℝ)^M8.Machine.BudgetBound.tau)*(volume prime lane*142080 : ℕ)⌋₊ := by
  classical
  obtain ⟨C,N,body,code,src,dst,headers,pos,apart,controls,leaf⟩ :=
    stoppedRoleSeedCleanupCost (U := U) capacity
  let bank := Fin.succEmb N
  let slots : Fin 7 ↪ Fin (N+1) :=
    ⟨Fin.cases 0 (fun i => (headers i).succ),by
      intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [headers.injective.eq_iff]
      exact fun h => False.elim (Fin.succ_ne_zero _ h.symm)⟩
  let host := fun f => embProg bank id (body f)
  refine ⟨C,N+1,host,embProg bank id code,src.trans bank,dst.trans bank,slots,pos,?_,
    fun j => congrArg bank (controls j),?_⟩
  · intro i j
    cases i using Fin.cases with
    | zero => exact (Fin.succ_ne_zero _).symm
    | succ i => exact bank.injective.ne (apart i j)
  intro lane positive width cut
  obtain ⟨seed,words,fresh,run⟩ := leaf lane lane (Equiv.refl _) positive width rfl (fun _ => rfl)
  let field (i : Fin 6) := (Routines.hdr lane i).map (bitSymbol (a := prime))
  let data := Function.extend headers field (fun _ => [])
  let prepared : Stacks (N+1) prime := ⟨[],[],fun _ => [],Fin.cases cut data⟩
  have reads i : data (headers i) = field i := headers.injective.extend_apply ..
  have clear j (away : ∀ i, headers i ≠ j) : data j = [] :=
    Function.extend_apply' _ _ _ (fun ⟨i,eq⟩ => away i eq)
  refine ⟨prepared,fun _ => rfl,rfl,reads,?_,?_⟩
  · intro j away
    cases j using Fin.cases with
    | zero => exact False.elim (away 0 rfl)
    | succ j => exact clear j (fun i eq => away i.succ (congrArg Fin.succ eq))
  apply placeHandoffWithCharge bank id body host (fun _ => rfl) src dst _ (fun _ => rfl) seed prepared
  · intro j privatePort
    obtain ⟨l,r⟩ := fresh j privatePort
    refine ⟨l.symm,?_⟩
    change data j = seed.R j
    by_cases hit : ∃ i, headers i = j
    · obtain ⟨i,rfl⟩ := hit
      exact (reads i).trans (words i).symm
    · have away i eq := hit ⟨i,eq⟩
      exact (clear j away).trans (r away).symm
  intro x u S input stock
  obtain ⟨z,F,n,y,ran,paid,user,out,act⟩ := run x u S input stock
  exact ⟨z,F,n,y,ran,paid,user,out,fun r => funext (act r)⟩

/-- The inherited dispatcher has an executable leaf branch at every positive lane
width. Its constants are fixed before the lane descriptor and the cutoff. -/
theorem descriptorIntervalLeaf [M8.Machine.Net] {U : Type} {Q : ℕ} (capacity : columnCapacity ≤ Q)
    (mergeCap : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) :
    ∃ (C : ℝ) (localRate N : ℕ) (table : Option (Empty ⊕ Empty) → Pr (Option (Empty ⊕ Empty)) (72+N) Q prime U),
      0 ≤ C ∧ ∀ (lane : Descriptor), 0 < volume prime lane → 0 < lane.width →
      ∀ a W cut, let V := volume prime lane
        let price := ⌊(C*(lane.width : ℝ)^M8.Machine.BudgetBound.tau)*(V*142080 : ℕ)⌋₊
        IntervalWorkerExec table none lane a W (price+localRate*V+16*cut.length) cut := by
  obtain ⟨C,N,body,code,src,dst,slots,pos,_,_,leaf⟩ := descriptorRowLeaf (U := U) capacity
  obtain ⟨rate,table,dispatch⟩ := descriptorIntervalEntry (body := body) (code := code)
    (src := src) (dst := dst) slots mergeCap
  refine ⟨C,rate,_,table,pos,?_⟩
  intro lane live width a W cut V price
  obtain ⟨seed,left,stop,headers,blank,run⟩ := leaf lane live width cut
  exact dispatch lane seed cut left stop headers blank live run a W

end IntegerMultBounds.MathlibTM2.M6.BitNode
