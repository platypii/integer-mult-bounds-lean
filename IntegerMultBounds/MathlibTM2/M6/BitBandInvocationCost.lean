module

public import IntegerMultBounds.MathlibTM2.M6.BitBandInvocation

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine RecursiveInterchangeLayout
open Certificates.PR589 Certificates.PR589.Nine
open Shared50ModularControl (prime)

private theorem phaseCharge {n : ℕ} (price budget rate base swaps : Fin n → ℕ)
    (fixed V scale : ℕ) (positive : 0 < V) (bound : ∀ i, price i ≤ budget i) :
    (List.ofFn (fun i => price i+rate i*V+(base i+swaps i*scale)*V+fixed)).sum+1 ≤
      (List.ofFn budget).sum+((∑ i, (rate i+base i+fixed))+1+(∑ i, swaps i)*scale)*V := by
  have each (i) : price i+rate i*V+(base i+swaps i*scale)*V+fixed ≤
      budget i+(rate i+base i+fixed)*V+swaps i*scale*V := by
    have h := Nat.mul_le_mul_left fixed positive
    rw [Nat.mul_one] at h
    simp only [Nat.add_mul]
    have := bound i
    omega
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [List.sum_ofFn,Finset.sum_add_distrib,← Finset.sum_mul,Nat.add_mul,Nat.one_mul] at sum ⊢
  omega

/-- The invocation charges each child in its contiguous directory range once.
The two local coefficients cover the volume scans and the width-dependent swaps. -/
theorem pricedBandInvocation {U : Type} (stage : Fin 9) (run : StageRun) :
    let count := invocationCounts (selectedPhaseSchedule false).1.length (selectedPhaseSchedule true).1.length
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ (minimum : ℝ) (leaf : ℝ), ∀ D, minimum ≤ D →
      ∃ (T : ℕ) (fan : Fin (142081+2) ↪ Fin T) (P : Type) (host : P → Pr P T Q prime U)
        (code : Pr P T Q prime U) (setup : Pr Empty (T+7) Q prime U)
        (base swaps : ℕ),
      ∀ (p : CutoffNodeInput) blocks, p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
        p.root.beforeH = blocks*prime^(64*p.root.width) → 49*(p.w+1) ≤ 64*p.cutoff →
      ∀ shared : Stacks (142081+2) prime, ∃ prepared : Stacks T prime, embStk fan prepared = shared ∧
      PhaseSeedExec setup fan (count 0+count 1+count 2) p prepared 6 ∧
      let V := (prime^(p.w+1))^16*p.stageWidth
      ∀ R : ℝ, leaf ≤ R →
      let price := fun i : ℕ => if h : i < nodeChildren5.length then
        cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ⟨i,h⟩) else 0
      let children := ((List.range' (stageChildStart stage+runChildStart run) Geometry.Moves.localPaid.length).map price).sum
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan fan x S →
        (∀ l, (∀ i, fan i ≠ l) → S.L l = prepared.L l ∧ S.R l = prepared.R l) →
        ∃ z F t out, Exec host code (mk u S) t (mk z F) ∧ z.user = u.user ∧
          CleanupBound S F (t+tapeCharge cleanupWeight (frameSlots fan) F)
            (children+(base+swaps*swapVolumeRate p.w)*V+tapeCharge cleanupWeight (frameSlots fan) S) ∧
          HelperFan fan out F ∧ BorrowedStep stage (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor run x out := by
  intro count
  let _ := BinaryRadixEqualShared.supplierNet
  classical
  obtain ⟨states,compile⟩ := selectedBandInvocation (U := U) stage run
  refine ⟨states,?_⟩
  intro Q room
  obtain ⟨minimum,leaf,build⟩ := compile room
  refine ⟨minimum,∑ j, |leaf j|,?_⟩
  intro D large
  obtain ⟨T,fan,P,host,code,setup,rate,base,swaps,execute⟩ := build D large
  let slot := invocationChildren stage run (selectedPhaseIndex false) (selectedPhaseIndex true)
  let fixed := invocationSlots (α := fun _ => ℕ) 341 653 341
  let A := fun j => (∑ i, (rate j i+base j i+fixed j))+1
  let B := fun j => ∑ i, swaps j i
  refine ⟨T,fan,P,host,code,setup,A 0+(A 1+A 2),B 0+(B 1+B 2),?_⟩
  intro p blocks root rows label band shared
  obtain ⟨prepared,view,init,go⟩ := execute p blocks root rows label band shared
  refine ⟨prepared,view,init,?_⟩
  intro V R enough price children x u S live fresh
  obtain ⟨z,F,t,out,exec,user,paid,done,effect⟩ := go x u S live fresh
  refine ⟨z,F,t,out,exec,user,workerCost.weaken (charged := true) paid (Nat.add_le_add_right ?_ _),done,effect⟩
  have pos : 0 < V := by
    rw [show V = p.cells from p.stageCells]
    exact Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _) (Nat.mul_pos p.idlePositive (by decide))
  let localPrice := fun j i => cutoffTreeBudget D (leaf j) p.cutoff (p.depth-(p.path.length+1))
    (scheduledChild prime p.node (slot j i))
  let subtotal := fun j => (List.ofFn (fun i => price (slot j i).val)).sum
  have sub (j) := phaseCharge (localPrice j) (fun i => price (slot j i).val) (rate j) (base j) (swaps j)
    (fixed j) V (swapVolumeRate p.w) pos (fun i => by
      simp only [price,dite_eq_left (slot j i).isLt,Fin.eta,localPrice]
      apply cutoffTreeBudget_leaf_mono
      exact ((le_abs_self _).trans (Finset.single_le_sum (fun k _ => abs_nonneg (leaf k)) (Finset.mem_univ j))).trans enough)
  apply (Nat.add_le_add (sub 0) (Nat.add_le_add (sub 1) (sub 2))).trans
  have index : subtotal 0+(subtotal 1+subtotal 2) = children := compactInvocation_bill stage run price
  change subtotal 0+(A 0+B 0*_)*V+(subtotal 1+(A 1+B 1*_)*V+(subtotal 2+(A 2+B 2*_)*V)) ≤ _
  rw [← index]
  exact le_of_eq (by ring)

end IntegerMultBounds.MathlibTM2.M6.BitNode
