module

public import IntegerMultBounds.MathlibTM2.M6.BitParentSeededOwner
public import IntegerMultBounds.MathlibTM2.M6.BitDescriptorRowLeaf

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

noncomputable def occurrenceRank (i : Fin nodeChildren5.length) : Fin 65 :=
  ⟨nodeChildren5[i.val],(nodeChildren5_le i).trans_lt (by decide)⟩

/-- Installing the rank header after the row split gives exactly the
descriptor used by the five-class recurrence. -/
theorem rankView_scheduledChild (parent : Descriptor) (i : Fin nodeChildren5.length) :
    headerView (role parent 142080) 0 0 (parent.width/64) (.rank (occurrenceRank i)) =
      scheduledChild prime parent i := by
  simp [headerView,scheduledChild,occurrenceRank,rankDescriptor,← pow_mul,Nat.mul_comm]

/-- Dispatch a rank child directly on the owner's tape. Its active prefix
and suffix enclose the inactive digits and the parent's middle dimension. -/
theorem parentRankCall [M8.Machine.Net] {Config U : Type} {Q : ℕ}
    (capacity : columnCapacity ≤ Q) (mergeCap : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (L : ℕ) :
    ∃ (C N : ℕ) (leaf : Option (Empty ⊕ Empty) → Pr (Option (Empty ⊕ Empty)) (72+N) Q prime U),
    ∀ {R : Type} {M : ℕ} (table : R → Pr R (72+M) Q prime U) (entry root : R)
      (place : Fin (72+N) ↪ Fin (72+M)) (label : Option (Empty ⊕ Empty) → R),
    (∀ f, table (label f) = embProg place label (leaf f)) →
    (∀ j : Fin 72, place (j.castAdd N) = j.castAdd M) →
    table root = cutoffProgram (table entry) (table (label none)) →
    ∀ (i : Fin nodeChildren5.length) (parent : Config → Descriptor) (digits cutoff budget : Config → ℕ),
    let v := fun c => role (parent c) 142080
    let lane := fun c => scheduledChild prime (parent c) i
    (∀ c, 64 ∣ (parent c).width) → (∀ c, 0 < volume prime (v c)) → (∀ c, 0 < (parent c).width) →
    (∀ c, (parent c).width.size ≤ digits c) → (∀ c, cutoff c < 2^digits c) →
    (∀ c, digits c ≤ L*volume prime (v c)) →
    let cut := fun c => binSyms (digits c) (cutoff c)
    let wide := fun c => {lane c with afterD := (lane c).afterD*142080}
    let bank := Fin.natAddEmb 29 (m := 72+M)
    let slot := bank ((24 : Fin 72).castAdd M)
    let host := fun p => embProg bank id (table p)
    ∃ rate code, ∀ c,
      (cutoff c < (lane c).width → IntervalWorkerExec table entry (lane c) 0 0 (budget c) (cut c)) →
      ∀ word u S, RecordPayload slot (fun _ => blank) 0 word S →
      (∀ j, j ≠ slot → S.L j = (parentOwnerSeed M (v c) (cut c)).L j ∧
        S.R j = (parentOwnerSeed M (v c) (cut c)).R j) →
      let cells := volume prime (v c)
      let price := if cutoff c < (lane c).width then budget c else C*(lane c).width*(cells*142080)
      ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (rate*cells + (28*digits c+35+price)) ∧
        RecordPayload slot (fun _ => blank) 0 (Shared50RecursiveNodeRows.transpose (one_dvd (wide c).rows) word) F ∧
        ∀ j, j ≠ slot → F.L j = S.L j ∧ F.R j = S.R j := by
  obtain ⟨C,N,leaf,stop⟩ := descriptorLeafBound (U := U) capacity mergeCap L
  refine ⟨C,N,leaf,?_⟩
  intro R M table entry root place label calls front installedRoot
    i parent digits cutoff budget v lane aligned live pos size limit length cut wide bank slot host
  let w := fun c => (parent c).width/64
  let r := occurrenceRank i
  have width c : (v c).width = 64*w c := (Nat.mul_div_cancel' (aligned c)).symm
  have same : lane = fun c => headerView (v c) 0 0 (w c) (.rank r) :=
    funext (fun c => (rankView_scheduledChild (parent c) i).symm)
  let price := fun c => 28*digits c+35+
    (if cutoff c < (lane c).width then budget c else C*(lane c).width*(volume prime (v c)*142080))
  have smaller c : (lane c).width < (parent c).width := by
    have h : 0 < w c := by have := width c; change (parent c).width = 64*w c at this; have := pos c; omega
    change r.val*w c < (v c).width
    rw [width]
    exact Nat.mul_lt_mul_of_pos_right ((nodeChildren5_le i).trans_lt (by decide : 42 < 64)) h
  let Verified := {c : Config // cutoff c < (lane c).width → IntervalWorkerExec table entry (lane c) 0 0 (budget c) (cut c)}
  have installed (job : Verified) : IntervalWorkerExec table root (lane job.val) 0 0 (price job.val) (cut job.val) := by
    let c := job.val
    have vol : volume prime (lane c) = volume prime (v c) := by
      rw [same]; exact rankView_volume _ _ _ _ (width c) _
    have atom : 0 < w c := Nat.div_pos (Nat.le_of_dvd (pos c) (aligned c)) (by decide)
    have childPos : 0 < (lane c).width := Nat.mul_pos (nodeChildren5_bounds i).1 atom
    have bound : digits c ≤ L*(volume prime (lane c)*142080) := by
      rw [vol,← Nat.mul_assoc]
      exact (length c).trans (Nat.le_mul_of_pos_right _ (by decide))
    apply cutoffProgram_exec table entry (label none) root installedRoot
      (lane c) 0 0 (digits c) (cutoff c) (budget c) _ ((Nat.size_le_size (smaller c).le).trans (size c)) (limit c)
    · exact job.property
    · intro _
      have run := (stop (lane c) (vol ▸ live c) childPos 0 0 (cut c)
        (by simpa only [cut,length_binSyms] using bound)).place place label leaf table calls front
      simpa only [vol] using run
  obtain ⟨rate,code,run⟩ := parentSeededOwner 0 0 le_rfl (Nat.zero_le _)
    (fun job : Verified => v job.val) (fun job => w job.val) (fun job => width job.val)
    (fun job => live job.val) (fun job => cut job.val) L
    (fun job => by simpa only [cut,length_binSyms] using length job.val) table root
    (fun job => price job.val) (.rank r) (fun job => (congrArg (fun d => IntervalWorkerExec table root d 0 0 (price job.val) (cut job.val)) (congrFun same job.val)).mp (installed job))
  refine ⟨rate,code,?_⟩
  intro c recurse
  let post (d : Descriptor) : Prop :=
    let actor := {d with afterD := d.afterD*142080}
    ∀ word u S, RecordPayload slot (fun _ => blank) 0 word S →
      (∀ j, j ≠ slot → S.L j = (parentOwnerSeed M (v c) (cut c)).L j ∧
        S.R j = (parentOwnerSeed M (v c) (cut c)).R j) →
      ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (rate*volume prime (v c)+price c) ∧
        RecordPayload slot (fun _ => blank) 0 (Shared50RecursiveNodeRows.transpose (one_dvd actor.rows) word) F ∧
        ∀ j, j ≠ slot → F.L j = S.L j ∧ F.R j = S.R j
  exact (congrArg post (congrFun same c)).mpr (run ⟨c,recurse⟩)

/-- For a fixed active procedure, the scheduled rank calls receive their
execution proofs from smaller active paths. The cutoff dispatcher handles
the other occurrences without invoking the induction hypothesis. -/
theorem scheduledRankInduction {R U : Type} {M Q : ℕ} (table : R → Pr R (72+M) Q prime U)
    (entry : R) (root : Descriptor) (depth cutoff : ℕ) (cut : List (Fin (prime+4)))
    (price : List (Fin nodeChildren5.length) → ℕ)
    (aligned : 64^depth ∣ root.width) (rows : 142080^depth ∣ root.rows)
    (stop : root.width*42^depth ≤ cutoff*64^depth) :
    let node := fun path => path.foldl (scheduledChild prime) root
    let runs := fun path => IntervalWorkerExec table entry (node path) 0 0 (price path) cut
    (∀ path, cutoff < (node path).width → 64 ∣ (node path).width → 142080 ∣ (node path).rows →
      (∀ i, cutoff < (scheduledChild prime (node path) i).width →
        IntervalWorkerExec table entry (scheduledChild prime (node path) i) 0 0 (price (path++[i])) cut) →
      runs path) →
    ∀ path, cutoff < (node path).width → runs path := by
  intro node runs step
  have descend (fuel : ℕ) : ∀ path, depth-path.length = fuel → cutoff < (node path).width → runs path := by
    induction fuel with
    | zero =>
      intro path remaining active
      have short := scheduledPath_length_lt prime root depth cutoff stop path active
      omega
    | succ n ih =>
      intro path remaining active
      have stock := scheduledPath_internal_alignment prime root depth cutoff aligned rows stop path active
      apply step path active stock.1 stock.2
      intro i live
      have next : depth-(path++[i]).length = n := by simp only [List.length_append,List.length_cons,List.length_nil]; omega
      simpa only [runs,node,List.foldl_append,List.foldl_cons,List.foldl_nil] using ih (path++[i]) next (by simpa only [node,List.foldl_append,List.foldl_cons,List.foldl_nil] using live)
  exact fun path => descend _ path rfl

end IntegerMultBounds.MathlibTM2.M6.BitNode
