module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledSiteMove

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

/-- Archive the parent words and release the header registers for the
recursive dispatcher. The remaining caller tapes keep their contents. -/
theorem archiveStageParent {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (fixed : Fin rowT ↪ Fin T) (archive : Fin 8 ↪ Fin T)
    (apart : ∀ k, fixed k ∉ frameSlots archive) :
    let headers := (⟨rowParentHeaders,by decide⟩ : Fin 8 ↪ Fin rowT).trans fixed
    ∃ code : Pr P T Q prime U, ∀ u (S : Stacks T prime),
      (∀ h, S.R (archive h) = []) → S.R (fixed rowTemp) = [] → S.R (fixed rowBuffer) = [] →
      ∃ v F n, Exec host code (mk u S) n (mk v F) ∧ v.user = u.user ∧
        CleanupBound S F n (seedLoadBill (fun h => S.R (headers h))+tapeCharge cleanupWeight (frameSlots headers) S+1) ∧
        (∀ h, F.L (archive h) = S.L (archive h) ∧ F.R (archive h) = S.R (headers h)) ∧
        (∀ h, F.L (headers h) = [] ∧ F.R (headers h) = []) ∧
        ∀ k, k ∉ frameSlots archive → k ∉ frameSlots headers → F.L k = S.L k ∧ F.R k = S.R k := by
  intro headers
  obtain ⟨save,snapshot⟩ := rowHeaderSnapshotCode host fixed archive apart
  let slots := frameSlots headers
  refine ⟨save.seq (clearWorkTapes slots),?_⟩
  intro u S free tmp buf
  obtain ⟨v,R,n,exec,user,paid,words,kept⟩ := snapshot u S free tmp buf
  let D := {S with R := R}
  have nd := frameSlots_nodup headers
  obtain ⟨z,same,clear⟩ := clearWorkTapes_exec host slots nd v D
  let F := {D with L := fun k => if k ∈ slots then [] else D.L k,
                   R := fun k => if k ∈ slots then [] else D.R k}
  have empty k (h : k ∈ slots) : F.L k = [] ∧ F.R k = [] := by simp [F,h]
  have bill := cleanupBound_clearBank slots nd paid (Nat.le_refl (tapeCharge cleanupWeight slots D+1))
    (F := F) empty (fun k => by by_cases h : k ∈ slots <;> simp [F,D,h])
  refine ⟨z,F,_,exec.seq clear,same.trans user,bill,?_,fun h => empty _ ((mem_frameSlots ..).2 ⟨h,rfl⟩),?_⟩
  · intro h
    have off : archive h ∉ slots := by
      intro hit
      obtain ⟨l,e⟩ := (mem_frameSlots ..).1 hit
      exact apart (rowParentHeaders l) ((mem_frameSlots ..).2 ⟨h,e.symm⟩)
    exact ⟨by simp [F,D,off],by simpa [F,D,off,headers] using words h⟩
  · intro k ha hh
    change k ∉ slots at hh
    simp [F,D,hh,kept k ha]

theorem archiveStageParent_cost {T : ℕ} (fixed : Fin rowT ↪ Fin T) (S : Stacks T prime)
    (p : CutoffNodeInput) (controls : MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
      rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer (embStk fixed S)) :
    let headers := (⟨rowParentHeaders,by decide⟩ : Fin 8 ↪ Fin rowT).trans fixed
    seedLoadBill (fun h => S.R (headers h))+tapeCharge cleanupWeight (frameSlots headers) S+1 ≤ 600*p.cells := by
  intro headers
  have bill := parentMoveHeaderBill p (embStk fixed S) _ _ _ controls.clock controls.radix
    controls.middle controls.stop controls.inherited
  change 2*seedLoadBill (fun h => S.R (headers h))+4*8+1 ≤ 600*p.cells at bill
  have left i : S.L (headers i) = [] := controls.left i
  have stock : tapeCharge cleanupWeight (frameSlots headers) S ≤ seedLoadBill (fun h => S.R (headers h)) := by
    simp only [tapeCharge,frameSlots,List.map_reverse,List.sum_reverse,List.finRange,List.map_ofFn,
      List.sum_ofFn,Function.comp_apply,seedLoadBill]
    apply Nat.le_trans _ (Nat.le_add_right _ 1)
    apply Finset.sum_le_sum
    intro i _
    simp only [cleanupWeight,left,List.length_nil,Nat.mul_zero,Nat.zero_add]
    omega
  omega

/-- The archive operation keeps the row loader's per-tape budget. Each
archive tape receives one old header, and each released header becomes blank. -/
theorem archiveStageParent_weight {T : ℕ} (fixed : Fin rowT ↪ Fin T) (archive : Fin 8 ↪ Fin T)
    (p : CutoffNodeInput) (S F : Stacks T prime)
    (controls : MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
      rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer (embStk fixed S)) :
    let headers := (⟨rowParentHeaders,by decide⟩ : Fin 8 ↪ Fin rowT).trans fixed
    (∀ h, S.L (archive h) = []) →
    (∀ h, F.L (archive h) = S.L (archive h) ∧ F.R (archive h) = S.R (headers h)) →
    (∀ h, F.L (headers h) = [] ∧ F.R (headers h) = []) →
    (∀ k, k ∉ frameSlots archive → k ∉ frameSlots headers → F.L k = S.L k ∧ F.R k = S.R k) →
    ∀ k, cleanupWeight (F.L k) (F.R k) ≤ max (600*p.cells) (cleanupWeight (S.L k) (S.R k)) := by
  intro headers blank words cleared frame k
  by_cases hit : k ∈ frameSlots archive
  · obtain ⟨h,rfl⟩ := (mem_frameSlots ..).1 hit
    rw [(words h).1,blank,(words h).2]
    apply le_trans _ (le_max_left _ _)
    have bill := archiveStageParent_cost fixed S p controls
    let cost i := 8*(S.R (headers i)).length+6
    change (∑ i, cost i)+1+_+1 ≤ 600*p.cells at bill
    have term := Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) (Finset.mem_univ h)
    change 8*(S.R (headers h)).length+6 ≤ _ at term
    simp only [cleanupWeight,List.length_nil,Nat.mul_zero,Nat.zero_add]
    omega
  · by_cases old : k ∈ frameSlots headers
    · obtain ⟨h,rfl⟩ := (mem_frameSlots ..).1 old
      rw [(cleared h).1,(cleared h).2]
      apply le_trans _ (le_max_right _ _)
      simp [cleanupWeight]
    · obtain ⟨l,r⟩ := frame k hit old
      rw [l,r]
      exact le_max_right _ _

/-- Prepare a MOVE row from the eight archived parent words. Only the
header destinations change, so the aliased scalar payload stays in place. -/
theorem prepareStageRow {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (source : Fin 8 → Fin T)
    (apart : ∀ k i, base k ≠ source i) :
    ∃ code : Pr P T Q prime U, ∀ p (parent : Stacks rowT prime) u (S : Stacks T prime),
      MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
        rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer parent →
      (∀ k, (∀ i, rowParentHeaders i ≠ k) → parent.L k = [] ∧ parent.R k = []) →
      (∀ i, S.R (source i) = parent.R (rowParentHeaders i)) →
      (∀ k, k ≠ rowSource → S.L (base k) = [] ∧ S.R (base k) = []) →
      ∃ v F n, Exec host code (mk u S) n (mk v F) ∧ v.user = u.user ∧
        CleanupBound S F n (600*p.cells) ∧
        (∀ k, k ≠ rowSource → F.L (base k) = parent.L k ∧ F.R (base k) = parent.R k) ∧
        ∀ k, (∀ i, base (rowParentHeaders i) ≠ k) → F.L k = S.L k ∧ F.R k = S.R k := by
  let headers : Fin 8 ↪ Fin rowT := ⟨rowParentHeaders,by decide⟩
  have regs i : [source i,base (headers i),base rowTemp,base rowBuffer].Nodup := by
    have clear : headers i ≠ rowTemp ∧ headers i ≠ rowBuffer := (by decide : ∀ i, rowParentHeaders i ≠ rowTemp ∧ rowParentHeaders i ≠ rowBuffer) i
    simp [(apart _ _).symm,base.injective.ne clear.1,base.injective.ne clear.2,
      base.injective.ne (show rowTemp ≠ rowBuffer by decide)]
  obtain ⟨code,run⟩ := installChildSeed host base headers source (base rowTemp) (base rowBuffer)
    (fun i j => apart _ _) regs
  refine ⟨code,?_⟩
  intro p parent u S controls empty words vacant
  have unused : ∀ i, rowParentHeaders i ≠ rowSource := by decide
  obtain ⟨v,R,n,exec,user,paid,loaded,frame⟩ := run parent u S words (fun i => (vacant _ (unused i)).2)
    (vacant _ (by decide : rowTemp ≠ rowSource)).2 (vacant _ (by decide : rowBuffer ≠ rowSource)).2
  have bill := parentMoveHeaderBill p parent _ _ _ controls.clock controls.radix controls.middle controls.stop controls.inherited
  change 2*seedLoadBill (fun i => parent.R (rowParentHeaders i))+4*8+1 ≤ 600*p.cells at bill
  refine ⟨v,_,n,exec,user,?_,?_,fun k hk => ⟨rfl,frame k hk⟩⟩
  · intro js nd
    exact (paid js nd).trans (Nat.add_le_add_left (by change seedLoadBill (fun i => parent.R (rowParentHeaders i)) ≤ _; omega) _)
  · intro k hk
    have left : parent.L k = [] := by
      by_cases hit : ∃ i, rowParentHeaders i = k
      · obtain ⟨i,rfl⟩ := hit
        exact controls.left i
      · exact (empty k (fun i e => hit ⟨i,e⟩)).1
    exact ⟨(vacant k hk).1.trans left.symm,loaded k (fun miss => (vacant k hk).2.trans (empty k miss).2.symm)⟩

/-- Load the same archived parent into every scheduled row. The cost is
linear in the number of rows, including the sequence's final instruction. -/
theorem prepareStageRows {P U I : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (base : I → Fin rowT ↪ Fin T) (source : Fin 8 → Fin T)
    (apart : ∀ i k j, base i k ≠ source j)
    (privateRows : ∀ i j, i ≠ j → ∀ h k, k ≠ rowSource → base i (rowParentHeaders h) ≠ base j k) :
    ∃ code : I → Pr P T Q prime U, ∀ (order : List I), order.Nodup →
    ∀ p (parent : Stacks rowT prime) u (S : Stacks T prime),
      MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
        rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer parent →
      (∀ k, (∀ h, rowParentHeaders h ≠ k) → parent.L k = [] ∧ parent.R k = []) →
      (∀ h, S.R (source h) = parent.R (rowParentHeaders h)) →
      (∀ i ∈ order, ∀ k, k ≠ rowSource → S.L (base i k) = [] ∧ S.R (base i k) = []) →
      ∃ v F n, Exec host (Prog.seqList (order.map code)) (mk u S) n (mk v F) ∧ v.user = u.user ∧
        CleanupBound S F n (order.length*(600*p.cells)+1) ∧
        (∀ i ∈ order, ∀ k, k ≠ rowSource → F.L (base i k) = parent.L k ∧ F.R (base i k) = parent.R k) ∧
        (∀ k, cleanupWeight (F.L k) (F.R k) ≤ max (600*p.cells) (cleanupWeight (S.L k) (S.R k))) ∧
        ∀ k, (∀ i ∈ order, ∀ h, base i (rowParentHeaders h) ≠ k) → F.L k = S.L k ∧ F.R k = S.R k := by
  choose code run using fun i => prepareStageRow host (base i) source (apart i)
  refine ⟨code,?_⟩
  intro order
  induction order with
  | nil =>
    intro _ p parent u S _ _ _ _
    exact ⟨u,S,1,Exec.act ..,rfl,fun _ _ => by simp; omega,by simp,fun _ => le_max_right _ _,fun _ _ => ⟨rfl,rfl⟩⟩
  | cons i tail ih =>
    intro distinct p parent u S controls empty words vacant
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    obtain ⟨v,D,n,exec,user,paid,loaded,frame⟩ := run i p parent u S controls empty words
      (vacant i List.mem_cons_self)
    obtain ⟨z,F,m,finish,same,bill,rows,weight,keep⟩ := ih nd p parent v D controls empty
      (fun h => (frame _ (fun l => apart i _ h)).2.trans (words h)) (by
        intro j hj k hk
        have old := vacant j (List.mem_cons_of_mem _ hj) k hk
        have unchanged := frame _ (fun h => privateRows i j (fun eq => fresh (eq ▸ hj)) h k hk)
        exact ⟨unchanged.1.trans old.1,unchanged.2.trans old.2⟩)
    refine ⟨z,F,_,exec.seq finish,same.trans user,?_,?_,?_,?_⟩
    · have addCost (n c : ℕ) : c+(n*c+1) = (n+1)*c+1 := by rw [Nat.succ_mul]; omega
      exact (addCost tail.length (600*p.cells)) ▸ paid.seq bill
    · intro j hj k hk
      rcases List.mem_cons.mp hj with rfl | member
      · have kept := keep _ (fun l hl h => privateRows l j (fun eq => fresh (eq ▸ hl)) h k hk)
        exact ⟨kept.1.trans (loaded k hk).1,kept.2.trans (loaded k hk).2⟩
      · exact rows j member k hk
    · intro k
      apply (weight k).trans
      apply max_le (le_max_left _ _)
      by_cases hit : ∃ h, base i (rowParentHeaders h) = k
      · obtain ⟨h,rfl⟩ := hit
        have ne : ∀ h, rowParentHeaders h ≠ rowSource := by decide
        obtain ⟨hl,hr⟩ := loaded _ (ne h)
        rw [hl,hr,controls.left]
        have total := parentMoveHeaderBill p parent _ _ _ controls.clock controls.radix controls.middle controls.stop controls.inherited
        let cost j := 8*(parent.R (rowParentHeaders j)).length+6
        change 2*((∑ j, cost j)+1)+4*8+1 ≤ 600*p.cells at total
        have term := Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) (Finset.mem_univ h)
        apply le_trans _ (le_max_left _ _)
        simp only [cleanupWeight,List.length_nil,Nat.mul_zero,Nat.zero_add]
        change 8*(parent.R (rowParentHeaders h)).length+6 ≤ _ at term
        omega
      · obtain ⟨hl,hr⟩ := frame k (fun h eq => hit ⟨h,eq⟩)
        rw [hl,hr]
        exact le_max_right _ _
    · intro k off
      have a := frame k (off i List.mem_cons_self)
      have b := keep k (fun j hj => off j (List.mem_cons_of_mem _ hj))
      exact ⟨b.1.trans a.1,b.2.trans a.2⟩

theorem prepareReadyStageRows {P U I : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (base : I → Fin rowT ↪ Fin T) (source : Fin 8 → Fin T)
    (fixed : Fin rowT ↪ Fin T) (out : I → Fin (142081+2) ↪ Fin T)
    (returned : Fin (142081+2) ↪ Fin T) (aux : Fin 2 ↪ Fin T) (slots : List (Fin T))
    (apart : ∀ i k j, base i k ≠ source j)
    (privateRows : ∀ i j, i ≠ j → ∀ h k, k ≠ rowSource → base i (rowParentHeaders h) ≠ base j k) :
    ∃ code : I → Pr P T Q prime U, ∀ (order : List I), order.Nodup →
    ∀ p rate, 600 ≤ rate → ∀ (parent : Stacks rowT prime) u (S : Stacks T prime),
      MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
        rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer parent →
      (∀ k, (∀ h, rowParentHeaders h ≠ k) → parent.L k = [] ∧ parent.R k = []) →
      (∀ h, S.R (source h) = parent.R (rowParentHeaders h)) →
      (∀ i ∈ order, ∀ k, k ≠ rowSource → S.L (base i k) = [] ∧ S.R (base i k) = []) →
      (∀ k, k ∈ slots ∨ (∃ i ∈ order, base i rowSource = k) →
        cleanupWeight (S.L k) (S.R k) ≤ rate*p.cells) →
      (∀ k, k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux ∨
        (∃ i ∈ order, k ∈ Set.range (out i)) →
        (S.L k = [] ∧ S.R k = []) ∧ ∀ i ∈ order, ∀ h, base i (rowParentHeaders h) ≠ k) →
      ∃ v F n, Exec host (Prog.seqList (order.map code)) (mk u S) n (mk v F) ∧ v.user = u.user ∧
        CleanupBound S F n (order.length*(600*p.cells)+1) ∧
        (∀ i ∈ order, SiteMoveReady (base i) fixed (out i) returned aux slots p rate F parent) ∧
        ∀ k, (∀ i ∈ order, ∀ h, base i (rowParentHeaders h) ≠ k) → F.L k = S.L k ∧ F.R k = S.R k := by
  obtain ⟨code,run⟩ := prepareStageRows host base source apart privateRows
  refine ⟨code,?_⟩
  intro order nd p rate large parent u S controls empty words vacant initial reserved
  obtain ⟨v,F,n,exec,user,paid,loaded,weight,frame⟩ := run order nd p parent u S controls empty words vacant
  refine ⟨v,F,n,exec,user,paid,?_,frame⟩
  intro i hi
  have bound k (old : cleanupWeight (S.L k) (S.R k) ≤ rate*p.cells) :=
    (weight k).trans (max_le (Nat.mul_le_mul_right p.cells large) old)
  have blank k (h : k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux ∨
      ∃ j ∈ order, k ∈ Set.range (out j)) : F.L k = [] ∧ F.R k = [] := by
    obtain ⟨free,off⟩ := reserved k h
    obtain ⟨left,right⟩ := frame k off
    exact ⟨left.trans free.1,right.trans free.2⟩
  exact ⟨controls,empty,loaded i hi,bound _ (initial _ (Or.inr ⟨i,hi,rfl⟩)),
    fun k hk _ => bound k (initial k (Or.inl hk)),fun k => blank _ (Or.inl ⟨k,rfl⟩),
    fun k => blank _ (Or.inr (Or.inl ⟨k,rfl⟩)),
    fun k => blank _ (Or.inr (Or.inr (Or.inr ⟨i,hi,k,rfl⟩))),
    (blank _ (Or.inr (Or.inr (Or.inl ⟨0,rfl⟩)))).2,(blank _ (Or.inr (Or.inr (Or.inl ⟨1,rfl⟩)))).2⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
