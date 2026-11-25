module

public import IntegerMultBounds.MathlibTM2.M6.BitInheritedWorkerWindow

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Host Cover.Fallback
open RecursiveInterchangeLayout Certificates.PR589.Nine
open Shared50ModularControl (prime)

/-- Each remaining active level needs a factor of 142080 in the trailing
dimension of the descriptor read by the recursive worker. -/
def reservedLane (v : Descriptor) (n : ℕ) : Descriptor :=
  {v with afterD := v.afterD*142080^n}

/-- The recurrence counts reserved trailing factors as rows. The worker
contract itself supplies one more trailing factor for the owner bank. -/
def countedLane (v : Descriptor) (n : ℕ) : Descriptor :=
  {wideLane v with rows := v.rows*142080^n}

theorem reservedLane_succ (v : Descriptor) (n : ℕ) :
    reservedLane v (n+1) = wideLane (reservedLane v n) := by
  simp only [reservedLane,wideLane,pow_succ,Nat.mul_assoc]

theorem idleLane_reserved (v : Descriptor) (n w : ℕ) (i k) :
    idleLane (reservedLane v n) w i k = reservedLane (idleLane v w i k) n := by
  simp only [reservedLane,idleLane,inheritedInterval,Nat.mul_assoc]

theorem countedLane_volume (v : Descriptor) (n : ℕ) :
    volume prime (countedLane v n) = volume prime (wideLane (reservedLane v n)) := by
  simp only [countedLane,wideLane,reservedLane,volume]
  ring

/-- The actual inherited idle call has the rank, row count and volume of
its directory occurrence after consuming one reserved factor. -/
theorem inheritedIdleShape (v : Descriptor) (n w : ℕ) (width : v.width = 64*w)
    (i : Fin 9) (j : Fin idleCopies.length) :
    ScheduledChildShape prime (countedLane v (n+1)) (idleDirectoryIndex (i,j))
      (countedLane (idleLane v w i idleCopies[j.val].2) n) := by
  let parent := countedLane v (n+1)
  let idx := idleDirectoryIndex (i,j)
  let child := idleLane v w i idleCopies[j.val].2
  have rows : parent.rows = (v.rows*142080^n)*142080 := by
    simp only [parent,countedLane,pow_succ,Nat.mul_assoc]
  have measures := scheduledChild_measures prime parent ⟨w,width⟩
    (rows ▸ dvd_mul_left _ _) idx
  constructor
  · change ((idleInterval i idleCopies[j.val].2).2+1-((idleInterval i idleCopies[j.val].2).1+1))*w =
      nodeChildren5[idx.val]*(v.width/64)
    rw [Nat.add_sub_add_right,width,Nat.mul_div_cancel_left _ (by decide)]
    exact congrArg (·*w) (idleDirectoryIndex_rank i j).symm
  · change v.rows*142080^n = parent.rows/142080
    rw [rows,Nat.mul_div_cancel _ (by decide)]
  · apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 142080)
    rw [measures.2]
    have same := laneSize v w width i idleCopies[j.val].2
    change volume prime (wideLane child) = volume prime (wideLane v) at same
    have scaled (d : Descriptor) (k : ℕ) :
        volume prime (countedLane d k) = volume prime (wideLane d)*142080^k := by
      simp only [countedLane,volume,wideLane]
      ring
    change volume prime (countedLane child n)*142080 = volume prime (countedLane v (n+1))
    rw [scaled,scaled,same,pow_succ,Nat.mul_assoc]

/-- With any price determined by the three recurrence measures, the nine
physical window bills and the remaining directory entries partition the
whole child bill exactly. -/
theorem inheritedIdleBill (v : Descriptor) (n w : ℕ) (width : v.width = 64*w)
    (price : ℕ → ℕ → ℕ → ℕ) :
    let bill := fun d : Descriptor => price d.width d.rows (volume prime d)
    let child := scheduledChild prime (countedLane v (n+1))
    (∑ i : Fin 9, (idleCopies.map (fun k =>
      bill (countedLane (idleLane v w i k.2) n))).sum) +
      (∑ j ∈ (Finset.univ.map idleDirectoryIndex)ᶜ, bill (child j)) = ∑ j, bill (child j) := by
  intro bill child
  classical
  have listed (i : Fin 9) : (idleCopies.map (fun k =>
      bill (countedLane (idleLane v w i k.2) n))).sum =
      ∑ j : Fin idleCopies.length, bill (child (idleDirectoryIndex (i,j))) := by
    let cost := fun k : (Fin 32 × Fin 5) × Fin 222 => bill (countedLane (idleLane v w i k.2) n)
    have eq := congrArg (List.map cost) (List.ofFn_getElem (xs := idleCopies))
    change (idleCopies.map cost).sum = _
    rw [← eq,List.map_ofFn,List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro j _
    have shape := inheritedIdleShape v n w width i j
    dsimp only [cost,bill,Function.comp_apply,child]
    rw [shape.width,shape.rows,shape.volume]
  simp only [listed]
  rw [← Fintype.sum_prod_type (fun k => bill (child (idleDirectoryIndex k)))]
  simpa only [Finset.sum_map,Function.comp_apply] using
    Finset.sum_add_sum_compl (Finset.univ.map idleDirectoryIndex) (fun j => bill (child j))

/-- Substitute the directory bill into the assembled worker's execution
bound while keeping the budget for every recursive stage occurrence. -/
theorem inheritedDirectoryExec {P U : Type} {N Q : ℕ} (body : P → Pr P (72+N) Q prime U)
    (entry : P) (v : Descriptor) (n w : ℕ) (width : v.width = 64*w)
    (a W : ℕ) (cut : List (Fin (prime+4))) (price : ℕ → ℕ → ℕ → ℕ)
    (sweeps : Fin 9 → ℕ) (assembly localWork : ℕ) :
    let parent := wideLane (reservedLane v n)
    let bill := fun d : Descriptor => price d.width d.rows (volume prime d)
    let child := scheduledChild prime (countedLane v (n+1))
    (∑ i, sweeps i) ≤ localWork + ∑ j ∈ (Finset.univ.map idleDirectoryIndex)ᶜ, bill (child j) →
    IntervalWorkerExec body entry parent a W
      ((∑ i, sweeps i)+(∑ i : Fin 9, (idleCopies.map (fun k =>
        bill (countedLane (idleLane v w i k.2) n))).sum)+assembly*volume prime parent) cut →
    IntervalWorkerExec body entry (reservedLane v (n+1)) a W
      (localWork+assembly*volume prime parent+∑ j, bill (child j)) cut := by
  intro parent bill child stage run
  rw [reservedLane_succ]
  intro word u S radix suffix unit clock cutoff payload fields left spare blank
  obtain ⟨z,F,t,exec,paid,user,out,frame⟩ :=
    run word u S radix suffix unit clock cutoff payload fields left spare blank
  refine ⟨z,F,t,exec,?_,user,out,frame⟩
  intro js distinct
  have partition := inheritedIdleBill v n w width price
  change (∑ i : Fin 9, (idleCopies.map (fun k => bill (countedLane (idleLane v w i k.2) n))).sum) +
    (∑ j ∈ (Finset.univ.map idleDirectoryIndex)ᶜ, bill (child j)) = ∑ j, bill (child j) at partition
  exact (paid js distinct).trans (by omega)

end IntegerMultBounds.MathlibTM2.M6.BitNode
