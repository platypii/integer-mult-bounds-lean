module

public import IntegerMultBounds.MathlibTM2.M6.BitDescriptorCutoff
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

/-- A single stopped worker meets the linear-in-width leaf premise of the
directory recurrence, including the caller's cutoff word. -/
theorem descriptorLeafBound [M8.Machine.Net] {U : Type} {Q : ℕ} (capacity : columnCapacity ≤ Q)
    (mergeCap : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) (L : ℕ) :
    ∃ (C N : ℕ) (table : Option (Empty ⊕ Empty) → Pr (Option (Empty ⊕ Empty)) (72+N) Q prime U),
      ∀ (lane : Descriptor), 0 < volume prime lane → 0 < lane.width →
      ∀ a W cut, let V := volume prime lane*142080
        cut.length ≤ L*V → IntervalWorkerExec table none lane a W (C*lane.width*V) cut := by
  obtain ⟨K,rate,N,table,pos,leaf⟩ := descriptorIntervalLeaf (U := U) capacity mergeCap
  refine ⟨⌈K⌉₊+rate+16*L,N,table,?_⟩
  intro lane live width a W cut V length word u S radix suffix unit clock cutoff payload fields left spare blank
  obtain ⟨z,F,t,exec,paid,user,out,frame⟩ := leaf lane live width a W cut word u S radix suffix unit
    clock cutoff payload fields left spare blank
  refine ⟨z,F,t,exec,?_,user,out,frame⟩
  intro js distinct
  apply (paid js distinct).trans
  apply Nat.add_le_add_left
  have power := Real.rpow_le_self_of_one_le (by exact_mod_cast width : (1 : ℝ) ≤ lane.width)
    M8.Machine.BudgetBound.exponent_range.2.le
  have bill : ⌊K*(lane.width : ℝ)^M8.Machine.BudgetBound.tau*V⌋₊ ≤ ⌈K⌉₊*lane.width*V := by
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.le_ceil K) power (Real.rpow_nonneg (by positivity) _) (by positivity)) (by positivity)
  have span : volume prime lane ≤ V := by dsimp [V]; omega
  have scale : V ≤ lane.width*V := Nat.le_mul_of_pos_left _ width
  have setup := Nat.mul_le_mul_left rate (span.trans scale)
  have header := Nat.mul_le_mul_left 16 (length.trans (Nat.mul_le_mul_left L scale))
  change ⌊K*(lane.width : ℝ)^M8.Machine.BudgetBound.tau*V⌋₊ + rate*volume prime lane + 16*cut.length ≤ _
  simp only [Nat.add_mul,Nat.mul_assoc] at bill setup header ⊢
  omega

/-- Install the checked stopped worker beside an active worker. Only one branch
runs, so both may use the same private tapes. -/
theorem stoppedIntervalDispatch [M8.Machine.Net] {U P : Type} {Q N : ℕ}
    (capacity : columnCapacity ≤ Q) (mergeCap : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (L : ℕ) (active : P → Pr P (72+N) Q prime U) (entry : P) :
    ∃ (C M : ℕ) (R : Type) (host : R → Pr R (72+M) Q prime U) (root : R),
      ∀ lane a W digits cutoff price, 0 < volume prime lane → 0 < lane.width →
      lane.width.size ≤ digits → cutoff < 2^digits →
      let V := volume prime lane*142080
      digits ≤ L*V →
      (cutoff < lane.width → IntervalWorkerExec active entry lane a W price (binSyms digits cutoff)) →
      IntervalWorkerExec host root lane a W
        ((28*digits+35)+(if cutoff < lane.width then price else C*lane.width*V)) (binSyms digits cutoff) := by
  obtain ⟨C,B,leaf,stop⟩ := descriptorLeafBound (U := U) capacity mergeCap L
  let M := max N B
  let place {t : ℕ} (h : t ≤ M) : Fin (72+t) ↪ Fin (72+M) :=
    Fin.castLEEmb (Nat.add_le_add_left h 72)
  let left := place (le_max_left N B)
  let right := place (le_max_right N B)
  let R := Option (P ⊕ Option (Empty ⊕ Empty))
  let act : P → R := fun f => some (.inl f)
  let doneLeaf : Option (Empty ⊕ Empty) → R := fun f => some (.inr f)
  let l := fun f => embProg left act (active f)
  let r := fun f => embProg right doneLeaf (leaf f)
  let host : R → Pr R (72+M) Q prime U := Option.elim' (cutoffProgram (l entry) (r none)) (Sum.elim l r)
  refine ⟨C,M,R,host,none,?_⟩
  intro lane a W digits cutoff price live width fits limit V enough large
  apply cutoffProgram_exec host (act entry) (doneLeaf none) none rfl lane a W digits cutoff _ _ fits limit
  · intro h
    exact (large h).place left act active host (fun _ => rfl) (fun _ => rfl)
  · intro _
    exact (stop lane live width a W (binSyms digits cutoff) (by simpa only [length_binSyms] using enough)).place
      right doneLeaf leaf host (fun _ => rfl) (fun _ => rfl)

end IntegerMultBounds.MathlibTM2.M6.BitNode
