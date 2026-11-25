module

public import IntegerMultBounds.MathlibTM2.M6.BitInheritedDimensionHeaders
public import IntegerMultBounds.MathlibTM2.Cover.FallbackGoodChildLayout

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout IntervalDescriptor
open Shared50ModularControl (prime)

def changedPorts : Fin 4 ↪ Fin 16 := ⟨![5,6,7,8],by decide⟩
def parentDimPort : Fin 3 → Fin 16 := ![2,3,4]
def childWidthPorts : Fin 9 ↪ Fin 16 := ⟨![0,5,9,10,11,12,13,14,15],by decide⟩
def childPowerPorts (j : Fin 3) : Fin 10 ↪ Fin 16 :=
  ⟨![1,parentDimPort j,changedPorts j.succ,9,10,11,12,13,14,15],by decide +revert⟩

noncomputable def viewFieldPrograms {T Q : ℕ} {P U : Type} (r : Fin 16 ↪ Fin T)
    (count : ℕ) (degree : Fin 3 → ℕ) : Fin 4 → Pr P T Q prime U :=
  Fin.cases (intervalWidth (childWidthPorts.trans r) count)
    (fun j => swapPrefix ((childPowerPorts j).trans r) (degree j))

noncomputable def inheritedFieldPrograms {T Q : ℕ} {P U : Type} (r : Fin 16 ↪ Fin T)
    (lo hi : ℕ) : Fin 4 → Pr P T Q prime U :=
  viewFieldPrograms r (hi-lo) (dimensionDegree lo hi)

private theorem viewFieldBank_exec {T Q : ℕ} {P U : Type} (body : P → Pr P T Q prime U)
    (r : Fin 16 ↪ Fin T) (v child : Descriptor) (count w : ℕ) (degree : Fin 3 → ℕ) (width : v.width = 64*w)
    (smallCount : count ≤ 64) (span : child.width = count*w) (positive : 0 < volume prime v)
    (power : ∀ (j : Fin 3) (a : HS T Q prime U) (B : Stacks T prime),
      let bank := (childPowerPorts j).trans r
      B.R (bank 0) = binSyms (prime^w).size (prime^w) →
      B.R (bank 1) = (Routines.hdr v (dimensionField j)).map bitSymbol →
      (∀ k : Fin 10, 2 ≤ k → k < 9 → B.R (bank k) = []) →
      ∃ z n, z.user = a.user ∧ n ≤ 1000000*volume prime v ∧ Exec body (swapPrefix bank (degree j)) (mk a B) n
        (mk z {B with R := Function.update B.R (bank 2) ((Routines.hdr child (dimensionField j)).map bitSymbol)}))
    (u : HS T Q prime U) (S : Stacks T prime)
    (clock : (S.R (r 0)).length = w) (radix : S.R (r 1) = binSyms (prime^w).size (prime^w))
    (parent : ∀ j, S.R (r (parentDimPort j)) = (Routines.hdr v (dimensionField j)).map bitSymbol)
    (scratch : ∀ k : Fin 16, 9 ≤ k.val → S.R (r k) = [])
    (fresh : ∀ j, S.R (r (changedPorts j)) = []) :
    ∃ z D n, z.user = u.user ∧ n ≤ 4000001*volume prime v ∧
      Exec body (LabelTraversal.sequence (viewFieldPrograms r count degree) (List.finRange 4)) (mk u S) n (mk z D) ∧
      D.L = S.L ∧ (∀ j, D.R (r (changedPorts j)) =
        (Routines.hdr child (Fin.cases 3 dimensionField j)).map bitSymbol) ∧
      ∀ k, (∀ j, k ≠ r (changedPorts j)) → D.R k = S.R k := by
  let dst := changedPorts.trans r
  let ok (R : Fin T → List (Fin (prime+4))) := ∀ k, (∀ j, k ≠ dst j) → R k = S.R k
  let V := volume prime v
  have step (j : Fin 4) (a : HS T Q prime U) (B : Stacks T prime) (keep : ok B.R) (empty : B.R (dst j) = []) :
      ∃ z n, z.user = a.user ∧ n ≤ 1000000*V ∧ Exec body (viewFieldPrograms r count degree j) (mk a B) n
        (mk z {B with R := Function.update B.R (dst j) ((Routines.hdr child (Fin.cases 3 dimensionField j)).map bitSymbol)}) := by
    have same (k : Fin 16) (away : ∀ i, k ≠ changedPorts i) := keep (r k) (fun i => r.injective.ne (away i))
    have clean (k : Fin 16) (large : 9 ≤ k.val) : B.R (r k) = [] :=
      (same k ((by decide : ∀ k : Fin 16, 9 ≤ k.val → ∀ i, k ≠ changedPorts i) k large)).trans (scratch k large)
    induction j using Fin.cases with
    | zero =>
      obtain ⟨z,n,user,paid,run⟩ := intervalWidth_exec body (childWidthPorts.trans r) count w a B
        ((congrArg List.length (same 0 (by decide))).trans clock) (fun k ne => by
          by_cases out : k = 1
          · exact out ▸ empty
          · exact clean _ ((by decide : ∀ k : Fin 9, k ≠ 0 → k ≠ 1 → 9 ≤ (childWidthPorts k).val) k ne out))
      have full : v.width ≤ V := RecursiveHeaderBounds.values_le_volume Shared50ModularControl.prime_prime.two_le v
        (LeafCore.positive_of_volume positive) 3
      have small : count*w ≤ 64*w := Nat.mul_le_mul_right w (by omega)
      have word : Routines.hdr child 3 = FlatCoordinateSchedule.bits (count*w) :=
        congrArg FlatCoordinateSchedule.bits span
      exact ⟨z,n,user,by dsimp only [V] at *; omega,by simp only [Fin.cases_zero,word]; exact run⟩
    | succ j =>
      obtain ⟨z,n,user,paid,run⟩ := power j a B ((same 1 (by decide)).trans radix)
        ((same _ ((by decide : ∀ j i, parentDimPort j ≠ changedPorts i) j)).trans (parent j))
        (fun k low high => by
          by_cases out : k = 2
          · exact out ▸ empty
          · exact clean _ ((by decide : ∀ j (k : Fin 10), 2 ≤ k → k < 9 → k ≠ 2 →
              9 ≤ (childPowerPorts j k).val) j k low high out))
      exact ⟨z,n,user,paid,run⟩
  obtain ⟨z,D,n,user,paid,run,left,done,frame⟩ := sequenceHeaders_exec body _ dst _
    (fun _ => 1000000*V) ok (fun R F valid off k h => (off k h).trans (valid k h)) step
    (List.finRange 4) (List.nodup_finRange _) u S (fun _ _ => rfl) (fun j _ => fresh j)
  refine ⟨z,D,n,user,?_,run,left,fun j => done j (List.mem_finRange j),fun k h => frame k (fun j _ => h j)⟩
  simp only [List.map_const',List.length_finRange,List.sum_replicate_nat] at paid
  dsimp only [V] at paid
  omega

theorem inheritedFieldBank_exec {T Q : ℕ} {P U : Type} (body : P → Pr P T Q prime U)
    (r : Fin 16 ↪ Fin T) (v : Descriptor) (lo hi w : ℕ) (width : v.width = 64*w)
    (ordered : lo ≤ hi) (fits : hi ≤ 64) (positive : 0 < volume prime v)
    (u : HS T Q prime U) (S : Stacks T prime)
    (clock : (S.R (r 0)).length = w) (radix : S.R (r 1) = binSyms (prime^w).size (prime^w))
    (parent : ∀ j, S.R (r (parentDimPort j)) = (Routines.hdr v (dimensionField j)).map bitSymbol)
    (scratch : ∀ k : Fin 16, 9 ≤ k.val → S.R (r k) = [])
    (fresh : ∀ j, S.R (r (changedPorts j)) = []) :
    let child := inheritedInterval v (lo*w) ((hi-lo)*w) ((64-hi)*w)
    ∃ z D n, z.user = u.user ∧ n ≤ 4000001*volume prime v ∧
      Exec body (LabelTraversal.sequence (inheritedFieldPrograms r lo hi) (List.finRange 4)) (mk u S) n (mk z D) ∧
      D.L = S.L ∧ (∀ j, D.R (r (changedPorts j)) =
        (Routines.hdr child (Fin.cases 3 dimensionField j)).map bitSymbol) ∧
      ∀ k, (∀ j, k ≠ r (changedPorts j)) → D.R k = S.R k := by
  intro child
  apply viewFieldBank_exec body r v child (hi-lo) w (dimensionDegree lo hi) width (by omega) rfl positive
    _ u S clock radix parent scratch fresh
  intro j a B bank base header empty
  obtain ⟨z,n,user,paid,run⟩ := inheritedDimensionHeader_exec body bank v lo hi w j a B base header empty
  exact ⟨z,n,user,paid.trans (inheritedDimensionCost v w lo hi width ordered fits positive j),run⟩

theorem digitPairFieldBank_exec {T Q : ℕ} {P U : Type} (body : P → Pr P T Q prime U)
    (r : Fin 16 ↪ Fin T) (v : Descriptor) (i j : Fin 64) (w : ℕ) (width : v.width = 64*w)
    (positive : 0 < volume prime v)
    (u : HS T Q prime U) (S : Stacks T prime)
    (clock : (S.R (r 0)).length = w) (radix : S.R (r 1) = binSyms (prime^w).size (prime^w))
    (parent : ∀ j, S.R (r (parentDimPort j)) = (Routines.hdr v (dimensionField j)).map bitSymbol)
    (scratch : ∀ k : Fin 16, 9 ≤ k.val → S.R (r k) = [])
    (fresh : ∀ j, S.R (r (changedPorts j)) = []) :
    let child := {(RecursiveInterchangeLayout.child (prime^w) 1 1 v i j) with width := w}
    ∃ z D n, z.user = u.user ∧ n ≤ 4000001*volume prime v ∧
      Exec body (LabelTraversal.sequence (viewFieldPrograms r 1 ![i.val,63-i.val+j.val,63-j.val]) (List.finRange 4)) (mk u S) n (mk z D) ∧
      D.L = S.L ∧ (∀ j, D.R (r (changedPorts j)) =
        (Routines.hdr child (Fin.cases 3 dimensionField j)).map bitSymbol) ∧
      ∀ k, (∀ j, k ≠ r (changedPorts j)) → D.R k = S.R k := by
  intro child
  apply viewFieldBank_exec body r v child 1 w _ width (by decide) (Nat.one_mul w).symm positive
    _ u S clock radix parent scratch fresh
  intro k a B
  apply scaledViewDimension_exec body ((childPowerPorts k).trans r) v child w width positive k
    ((![i.val,63-i.val+j.val,63-j.val] : Fin 3 → ℕ) k) _ _ a B
  · fin_cases k <;> simp <;> omega
  · fin_cases k <;> simp [child,dimensionField,RecursiveDimensionBank.values,
      RecursiveInterchangeLayout.child,pow_add,Nat.mul_comm,Nat.mul_left_comm]

/-- Install the active rank fields at their original positions. The discarded
head suffix and tail prefix enlarge the inherited middle dimension. -/
theorem rankFieldBank_exec {T Q : ℕ} {P U : Type} (body : P → Pr P T Q prime U)
    (r : Fin 16 ↪ Fin T) (v : Descriptor) (rank : Fin 65) (w : ℕ) (width : v.width = 64*w)
    (positive : 0 < volume prime v)
    (u : HS T Q prime U) (S : Stacks T prime)
    (clock : (S.R (r 0)).length = w) (radix : S.R (r 1) = binSyms (prime^w).size (prime^w))
    (parent : ∀ j, S.R (r (parentDimPort j)) = (Routines.hdr v (dimensionField j)).map bitSymbol)
    (scratch : ∀ k : Fin 16, 9 ≤ k.val → S.R (r k) = [])
    (fresh : ∀ j, S.R (r (changedPorts j)) = []) :
    let child := {(rankDescriptor (prime^w) rank (64-rank.val) v) with width := rank.val*w}
    ∃ z D n, z.user = u.user ∧ n ≤ 4000001*volume prime v ∧
      Exec body (LabelTraversal.sequence (viewFieldPrograms r rank.val ![0,(64-rank.val)+(64-rank.val),0]) (List.finRange 4)) (mk u S) n (mk z D) ∧
      D.L = S.L ∧ (∀ j, D.R (r (changedPorts j)) =
        (Routines.hdr child (Fin.cases 3 dimensionField j)).map bitSymbol) ∧
      ∀ k, (∀ j, k ≠ r (changedPorts j)) → D.R k = S.R k := by
  intro child
  apply viewFieldBank_exec body r v child rank.val w _ width (by omega) rfl positive
    _ u S clock radix parent scratch fresh
  intro k a B
  apply scaledViewDimension_exec body ((childPowerPorts k).trans r) v child w width positive k
    ((![0,(64-rank.val)+(64-rank.val),0] : Fin 3 → ℕ) k) _ _ a B
  · fin_cases k <;> simp <;> omega
  · fin_cases k <;> simp [child,rankDescriptor,dimensionField,RecursiveDimensionBank.values,
      pow_add,Nat.mul_comm,Nat.mul_left_comm]

end IntegerMultBounds.MathlibTM2.M6.BitNode
