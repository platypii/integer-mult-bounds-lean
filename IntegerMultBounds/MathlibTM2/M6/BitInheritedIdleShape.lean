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

/-- Descend through the concrete interval named by a physical window occurrence. -/
noncomputable def idleStep (v : Descriptor) (k : Fin 9 × Fin idleCopies.length) : Descriptor :=
  idleLane v (v.width/64) k.1 idleCopies[k.2.val].2

/-- Physical idle paths follow the scheduled widths even before using any
alignment or stopping hypothesis. -/
theorem idlePath_width (v parent : Descriptor) (same : v.width = parent.width)
    (path : List (Fin 9 × Fin idleCopies.length)) :
    (path.foldl idleStep v).width =
      ((path.map idleDirectoryIndex).foldl (scheduledChild prime) parent).width := by
  induction path generalizing v parent with
  | nil => exact same
  | cons k rest ih =>
    apply ih
    let e := idleInterval k.1 idleCopies[k.2.val].2
    change ((e.2+1)-(e.1+1))*(v.width/64) = nodeChildren5[(idleDirectoryIndex k).val]*(parent.width/64)
    rw [Nat.add_sub_add_right,same]
    exact congrArg (·*(parent.width/64)) (idleDirectoryIndex_rank k.1 k.2).symm

/-- Every active physical idle prefix still has a reserved level and an
integral atom width. At the last reserved level the cutoff selects the leaf. -/
theorem idlePath_active (v : Descriptor) (depth cutoff : ℕ) (aligned : 64^depth ∣ v.width)
    (stop : v.width*42^depth ≤ cutoff*64^depth) (path : List (Fin 9 × Fin idleCopies.length))
    (active : cutoff < (path.foldl idleStep v).width) :
    path.length < depth ∧ 64^(depth-path.length) ∣ (path.foldl idleStep v).width := by
  let parent := countedLane v depth
  let calls := path.map idleDirectoryIndex
  have same := idlePath_width v parent rfl path
  have len : calls.length = path.length := List.length_map _
  have short := scheduledPath_length_lt prime parent depth cutoff stop calls (same ▸ active)
  rw [len] at short
  have depthEq : depth-path.length+calls.length = depth := by omega
  have rows : 142080^depth ∣ parent.rows := dvd_mul_left _ _
  have stock := scheduledPath_alignment prime parent calls (depth-path.length)
    (depthEq.symm ▸ aligned) (depthEq.symm ▸ rows)
  exact ⟨short,same.symm ▸ stock.1⟩

/-- Root hypotheses supply the live-header and cutoff conditions on every
active idle path. The reserved trailing factor is still present on tape. -/
theorem idlePath_dispatch (v : Descriptor) (depth b cutoff : ℕ) (positive : v.Positive)
    (levels : 0 < depth) (base : 0 < b) (width : v.width = 64^depth*b)
    (stop : 42^depth*b ≤ cutoff) (path : List (Fin 9 × Fin idleCopies.length))
    (active : cutoff < (path.foldl idleStep v).width) :
    let child := path.foldl idleStep v
    ∃ n, depth-path.length = n+1 ∧ (reservedLane child n).Positive ∧
      child.width = 64*(child.width/64) ∧ child.width ≤ v.width ∧ v.width.size ≤ cutoff := by
  intro child
  have bound : v.width*42^depth ≤ cutoff*64^depth := by
    rw [width]
    simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using Nat.mul_le_mul_right (64^depth) stop
  obtain ⟨short,stock⟩ := idlePath_active v depth cutoff ⟨b,width⟩ bound path active
  obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : depth-path.length ≠ 0)
  rw [eq] at stock
  have one : 64 ∣ child.width := (dvd_pow_self _ (Nat.succ_ne_zero n)).trans stock
  have retain (ks : List (Fin 9 × Fin idleCopies.length)) (d : Descriptor) (hp : d.Positive) :
      (ks.foldl idleStep d).Positive := by
    induction ks generalizing d with
    | nil => exact hp
    | cons k rest ih =>
      apply ih
      exact ⟨hp.1,hp.2.1,Nat.mul_pos hp.2.2.1 (pow_pos Shared50ModularControl.prime_prime.pos _),
        Nat.mul_pos (Nat.mul_pos (pow_pos Shared50ModularControl.prime_prime.pos _) hp.2.2.2.1)
          (pow_pos Shared50ModularControl.prime_prime.pos _),
        Nat.mul_pos (pow_pos Shared50ModularControl.prime_prime.pos _) hp.2.2.2.2⟩
  have pos := retain path v positive
  have scheduled := scheduledPath_width_le prime v (path.map idleDirectoryIndex)
  rw [← idlePath_width v v rfl path,List.length_map] at scheduled
  have shrink := scheduled.trans (Nat.mul_le_mul_left v.width
    (Nat.pow_le_pow_left (by decide : 42 ≤ 64) path.length))
  have upper := Nat.le_of_mul_le_mul_right shrink (pow_pos (by decide : 0 < 64) _)
  have digits := alignedRootWidth_le v depth b cutoff levels base width stop
  have nonzero : 0 < v.width := width ▸ Nat.mul_pos (pow_pos (by decide) _) base
  exact ⟨n,eq,⟨pos.1,pos.2.1,pos.2.2.1,pos.2.2.2.1,Nat.mul_pos pos.2.2.2.2 (pow_pos (by decide) _)⟩,
    (Nat.mul_div_cancel' one).symm,upper,Nat.size_le.mpr (by omega)⟩

/-- Close the recursive idle-call hypotheses for a fixed machine by induction
on the remaining reserve. The induction gives the caller the child execution
on the very descriptor it installs. -/
theorem inheritedIdleInduction {P U : Type} {Q N : ℕ} (body : P → Pr P (72+N) Q prime U)
    (entry : P) (v : Descriptor) (depth cutoff : ℕ) (aligned : 64^depth ∣ v.width)
    (stop : v.width*42^depth ≤ cutoff*64^depth) (cut : List (Fin (prime+4)))
    (price : List (Fin 9 × Fin idleCopies.length) → ℕ) :
    let node := fun path => path.foldl idleStep v
    let run := fun path lane => IntervalWorkerExec body entry lane 0 0 (price path) cut
    (∀ path, (node path).width ≤ cutoff →
      run path (reservedLane (node path) (depth-path.length))) →
    (∀ path n, depth-path.length = n+1 → cutoff < (node path).width →
      (∀ k, run (path++[k]) (idleLane (reservedLane (node path) n)
        ((node path).width/64) k.1 idleCopies[k.2.val].2)) →
      run path (wideLane (reservedLane (node path) n))) →
    IntervalWorkerExec body entry (reservedLane v depth) 0 0 (price []) cut := by
  intro node run leaf step
  have descend (fuel : ℕ) (path : List (Fin 9 × Fin idleCopies.length))
      (remaining : depth-path.length = fuel) : run path (reservedLane (node path) fuel) := by
    induction fuel generalizing path with
    | zero =>
      apply remaining ▸ leaf path
      by_contra! active
      have short := (idlePath_active v depth cutoff aligned stop path active).1
      omega
    | succ n ih =>
      by_cases active : cutoff < (node path).width
      · rw [reservedLane_succ]
        apply step path n remaining active
        intro k
        rw [idleLane_reserved]
        have next := ih (path++[k]) (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
        simpa only [node,List.foldl_append,List.foldl_cons,List.foldl_nil,idleStep] using next
      · exact remaining ▸ leaf path (Nat.le_of_not_gt active)
  exact descend depth [] (by simp)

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
