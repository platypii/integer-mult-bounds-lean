module

public import IntegerMultBounds.MathlibTM2.M6.BitDescriptorRowLeaf
public import IntegerMultBounds.MathlibTM2.M6.BitInheritedWorkerWindow

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout Certificates.PR589.Nine
open Shared50ModularControl (prime)

/-- At an active parent the root comparison word fits even a stopped child's
payload: selecting the interval changes the width but preserves the volume. -/
theorem inheritedIdleDispatch [M8.Machine.Net] {U P : Type} {Q N : ℕ}
    (capacity : columnCapacity ≤ Q) (mergeCap : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (body : P → Pr P (72+N) Q prime U) (entry : P) :
    ∃ (C M : ℕ) (R : Type) (host : R → Pr R (72+M) Q prime U) (root : R),
      ∀ (v : Descriptor) (w rootWidth cutoff : ℕ), v.Positive → v.width = 64*w →
      v.width ≤ rootWidth → rootWidth.size ≤ cutoff → cutoff < v.width →
      ∀ i k price, let child := idleLane v w i k
        let V := volume prime child*142080
        (cutoff < child.width → IntervalWorkerExec body entry child 0 0 price (binSyms rootWidth.size cutoff)) →
        IntervalWorkerExec host root child 0 0
          (63*volume prime v + if cutoff < child.width then price else C*child.width*V)
          (binSyms rootWidth.size cutoff) := by
  obtain ⟨C,M,R,host,root,dispatch⟩ := stoppedIntervalDispatch (U := U) capacity mergeCap 1 body entry
  refine ⟨C,M,R,host,root,?_⟩
  intro v w rootWidth cutoff positive width below digits active i k price child V large
  obtain ⟨order,bound,_⟩ := BitHosting.remainder_counts_strict _ (idleInterval_mem i k)
  let e := idleInterval i k
  change e.1 < e.2 at order
  change e.2 ≤ 63 at bound
  have atom : 0 < w := by omega
  have span : volume prime child = volume prime v := by
    apply inheritedInterval_volume
    rw [← Nat.add_mul,← Nat.add_mul,width]
    exact congrArg (·*w) (by change 64 = (e.1+1+(e.2+1-(e.1+1))+(64-(e.2+1))); omega)
  have live := RecursiveAffinePrepare.volume_positive Shared50ModularControl.prime_prime.two_le v positive
  have childWidth : child.width = (e.2-e.1)*w := by simp [child,idleLane,e,inheritedInterval]
  have fits : child.width ≤ v.width := by
    rw [childWidth,width]
    exact Nat.mul_le_mul_right _ (by omega)
  have positiveWidth := childWidth ▸ Nat.mul_pos (Nat.sub_pos_of_lt order) atom
  have size := digits.trans (active.le.trans (NodeCall.width_le_volume v positive))
  have run := dispatch child 0 0 rootWidth.size cutoff price (span ▸ live) positiveWidth
    (Nat.size_le_size (fits.trans below)) ((active.trans_le below).trans (Nat.lt_size_self _))
    (by rw [span,one_mul]; omega) large
  intro word u S radix suffix unit clock cut payload fields left spare blank
  obtain ⟨z,F,n,exec,paid,user,out,frame⟩ := run word u S radix suffix unit clock cut payload fields left spare blank
  refine ⟨z,F,n,exec,?_,user,out,frame⟩
  intro js distinct
  apply (paid js distinct).trans
  apply Nat.add_le_add_left
  exact Nat.add_le_add_right (by omega) _

end IntegerMultBounds.MathlibTM2.M6.BitNode
