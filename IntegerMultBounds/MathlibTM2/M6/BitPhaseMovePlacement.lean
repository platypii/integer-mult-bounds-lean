module

public import IntegerMultBounds.MathlibTM2.M6.BitLiveMoveArchive
public import IntegerMultBounds.MathlibTM2.M6.BitPackedPhaseCall

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine RecursiveInterchangeLayout
open Certificates.PR589 Certificates.PR589.Nine
open Shared50ModularControl (prime)

/-- Registers beyond the routing bank are available to the selected MOVE. -/
noncomputable def phaseMoveSuffix (T : ℕ) : List (Fin T) :=
  (List.finRange T).filter fun j => rowSwapBlock.tapes+35 ≤ j.val

private theorem suffixClean {T : ℕ} (fits : rowSwapBlock.tapes+35 ≤ T) (S : Stacks T prime) :
    let route := Fin.castLEEmb fits
    withBlankRegisters (phaseMoveSuffix T) S (∀ k, 35 ≤ k.val → S.L (route k) = [] ∧ S.R (route k) = []) ↔
      ∀ j, 35 ≤ j.val → S.L j = [] ∧ S.R j = [] := by
  intro route
  rw [withBlankRegisters_iff]
  constructor
  · rintro ⟨bank,extra⟩ j hj
    by_cases h : j.val < rowSwapBlock.tapes+35
    · exact bank ⟨j.val,h⟩ hj
    · exact extra j (by simp [phaseMoveSuffix,Nat.le_of_not_gt h])
  · intro free
    refine ⟨fun k hk => free _ hk,?_⟩
    intro j hj
    have h : rowSwapBlock.tapes+35 ≤ j.val := by simpa [phaseMoveSuffix] using hj
    exact free j (by omega)

/-- A callable child on the shared routing bank with its scratch suffix restored. -/
abbrev ScheduledBandWorkers (U J : Type) (childIndex : J → Fin nodeChildren5.length) : Prop :=
    let _ := BinaryRadixEqualShared.supplierNet
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ minimum leafRate : ℝ, ∀ D, minimum ≤ D →
      ∃ (T : ℕ) (fits : rowSwapBlock.tapes+35 ≤ T) (P : J → Type)
        (tables : ∀ j, Option (P j) → Pr (Option (P j)) T Q prime U) (rate : ℕ),
      ∀ (p : CutoffNodeInput) (blocks : ℕ) (j : J),
        let i := childIndex j
        let child := scheduledChild prime p.node i
        let V := (prime^(p.w+1))^16*p.stageWidth
        p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
        p.root.beforeH = blocks*prime^(64*p.root.width) → 49*(p.w+1) ≤ 64*p.cutoff →
        ∃ position : Fin (volume prime child) ≃ Fin V,
          (∀ h, (position h).val = (CopyChildLayout.packActive child h).val) ∧
          ScheduledChildExec p.node child p.w p.stageWidth (Fin.castLEEmb fits)
            (binSyms p.root.width.size p.cutoff) position (tables j) none
            (cutoffTreeBudget D leafRate p.cutoff (p.depth-(p.path.length+1)) child+rate*p.cells)
            true (phaseMoveSuffix T)

private theorem scheduleBandWorkers {U J : Type} (childIndex : J → Fin nodeChildren5.length)
    (workers : LiveBandWorkers U J childIndex) : ScheduledBandWorkers U J childIndex := by
  unfold ScheduledBandWorkers
  intro inst
  classical
  obtain ⟨states,compile⟩ := workers
  refine ⟨states,?_⟩
  intro Q enough
  obtain ⟨minimum,leaf,build⟩ := compile enough
  refine ⟨minimum,leaf,?_⟩
  intro D large
  obtain ⟨N,place⟩ := build D large
  let T := max (rowSwapBlock.tapes+35) (N+35)+1
  have fits : rowSwapBlock.tapes+35 ≤ T := (le_max_left ..).trans (Nat.le_succ _)
  let ports := Fin.castLEEmb (show N+35 ≤ T from (le_max_right ..).trans (Nat.le_succ _))
  let tmp : Fin T := Fin.last _
  have apart (i : Fin (N+35)) : ports i ≠ tmp := by
    intro eq
    have h := congrArg Fin.val eq
    change i.val = max _ _ at h
    omega
  obtain ⟨P,body,code,rate,worker⟩ := place (fun _ => ports) tmp (fun _ => apart)
  let table (j : J) (f : Option (P j)) : Pr (Option (P j)) T Q prime U :=
    stateMapProg id id some (f.elim (code j) (body j))
  refine ⟨T,fits,P,table,rate,?_⟩
  intro p blocks j i child V root rows label band
  obtain ⟨position,packed,call⟩ := worker p blocks j root rows label band
  refine ⟨position,packed,?_⟩
  intro smaller u S word ready free
  have blanks := (suffixClean fits S).1 free
  have temp : 35 ≤ tmp.val := by change 35 ≤ max _ (N+35); omega
  obtain ⟨z,F,t,y,exec,paid,user,out,clear,frame,action⟩ :=
    call u S word ready (fun k hk => blanks (ports k) hk) (blanks tmp temp).2
  have final (k : Fin T) (hk : 35 ≤ k.val) : F.L k = [] ∧ F.R k = [] := by
    by_cases h : k.val < N+35
    · exact clear ⟨k.val,h⟩ hk
    · have off := frame k (fun l eq => by
        have same : l.val = k.val := congrArg Fin.val eq
        exact h (same ▸ l.isLt))
      simpa only [off.1,off.2] using blanks k hk
  have lifted := stateMap_exec id id (fun _ => rfl) some (body' := table j) (fun _ => rfl) exec
  refine ⟨z,F,t,y,lifted,paid,user,out,(suffixClean fits F).2 final,?_,action⟩
  intro k outside
  have h : rowSwapBlock.tapes+35 ≤ k.val := by
    by_contra! inside
    exact outside ⟨k.val,inside⟩ rfl
  have hk : 35 ≤ k.val := by omega
  exact ⟨(final k hk).1.trans (blanks k hk).1.symm,(final k hk).2.trans (blanks k hk).2.symm⟩


theorem selectedScheduledBandMoves {U : Type} (stage : Fin 9) (run : StageRun) (afterCopy : Bool) :
    ScheduledBandWorkers U (Fin (selectedPhaseSchedule afterCopy).1.length)
      (fun j => phaseChildPositions.choose (stage,run,selectedPhaseIndex afterCopy j)) :=
  scheduleBandWorkers _ (selectedLiveBandMoves stage run afterCopy)

theorem selectedScheduledBandCopies {U : Type} (stage : Fin 9) (run : StageRun) :
    ScheduledBandWorkers U (Fin Copy.lifecycles.length) (fun j => copyChildPosition (stage,run,j)) :=
  scheduleBandWorkers _ (selectedLiveBandCopies stage run)

noncomputable def selectedMoveEdge (afterCopy : Bool) (j : Fin (selectedPhaseSchedule afterCopy).1.length) : ℕ × ℕ :=
  (Geometry.Moves.phaseEdges.filter positiveMove)[(selectedPhaseIndex afterCopy j).val]'(selectedPhaseIndex afterCopy j).isLt

def RoutedBandChild [M8.Machine.Net] {U P : Type} {T Q : ℕ}
    (i : Fin nodeChildren5.length) (edge : ℕ × ℕ) (fits : rowSwapBlock.tapes+35 ≤ T)
    (body : P → Pr P T Q prime U) (entry : P) (D leafRate : ℝ) (rate base swaps : ℕ)
    (p : CutoffNodeInput) (blocks : ℕ) : Prop :=
  let child := scheduledChild prime p.node i
  let V := (prime^(p.w+1))^16*p.stageWidth
  let a := Geometry.Dimensions.value edge.1
  let b := Geometry.Dimensions.value edge.2
  let lane := phaseIntervalChild (min a b) (max a b) (p.w+1) p.stageWidth 8
  p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
  p.root.beforeH = blocks*prime^(64*p.root.width) → 49*(p.w+1) ≤ 64*p.cutoff →
  ∀ (position : Fin (volume prime child) ≃ Fin V) (size : volume prime lane = V),
    InheritedIntervalPositions child lane size position →
    ScheduledChildExec p.node child p.w p.stageWidth (Fin.castLEEmb fits)
      (binSyms p.root.width.size p.cutoff) position body entry
      (cutoffTreeBudget D leafRate p.cutoff (p.depth-(p.path.length+1)) child+rate*p.cells+
        4+(base+swaps*swapVolumeRate p.w)*V) true (phaseMoveSuffix T)

abbrev RoutedPhaseMove [M8.Machine.Net] {U P : Type} {T Q : ℕ}
    (stage : Fin 9) (run : StageRun) (afterCopy : Bool)
    (j : Fin (selectedPhaseSchedule afterCopy).1.length) (fits : rowSwapBlock.tapes+35 ≤ T)
    (body : P → Pr P T Q prime U) (entry : P) (D leafRate : ℝ) (rate base swaps : ℕ)
    (p : CutoffNodeInput) (blocks : ℕ) : Prop :=
  RoutedBandChild (phaseChildPositions.choose (stage,run,selectedPhaseIndex afterCopy j)) (selectedMoveEdge afterCopy j) fits body entry D leafRate rate base swaps p blocks

abbrev RoutedBandWorkers (U J : Type) (childIndex : J → Fin nodeChildren5.length) (edge : J → ℕ × ℕ) : Prop :=
    let _ := BinaryRadixEqualShared.supplierNet
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ minimum leafRate : ℝ, ∀ D, minimum ≤ D →
      ∃ (T : ℕ) (fits : rowSwapBlock.tapes+35 ≤ T) (P : J → Type)
        (tables : ∀ j, Option (P j) → Pr (Option (P j)) T Q prime U) (rate : ℕ) (base swaps : J → ℕ),
      ∀ (p : CutoffNodeInput) (blocks : ℕ) (j : J),
        RoutedBandChild (childIndex j) (edge j) fits (tables j) none D leafRate rate (base j) (swaps j) p blocks

private theorem routeBandWorkers {U J : Type} (childIndex : J → Fin nodeChildren5.length) (edge : J → ℕ × ℕ)
    (checked : ∀ j, Geometry.Moves.CheckedPair (edge j))
    (rank : ∀ j, nodeChildren5[(childIndex j).val] = Geometry.moveRank (edge j).1 (edge j).2)
    (positive : ∀ j, 0 < Geometry.moveRank (edge j).1 (edge j).2)
    (workers : ScheduledBandWorkers U J childIndex) : RoutedBandWorkers U J childIndex edge := by
  unfold RoutedBandWorkers
  intro inst
  classical
  obtain ⟨states,compile⟩ := workers
  refine ⟨max states rowSwapBlock.states,?_⟩
  intro Q enough
  have capacity := (le_max_right states rowSwapBlock.states).trans enough
  obtain ⟨minimum,leaf,build⟩ := compile ((le_max_left ..).trans enough)
  refine ⟨minimum,leaf,?_⟩
  intro D large
  obtain ⟨T,fits,P,body,rate,worker⟩ := build D large
  let ports := Fin.castLEEmb fits
  let order (j : J) := phasePackSchedule
    (min (Geometry.Dimensions.value (edge j).1) (Geometry.Dimensions.value (edge j).2))
    (max (Geometry.Dimensions.value (edge j).1) (Geometry.Dimensions.value (edge j).2))
  let pack (j : J) (js : List ℕ) : Pr (Option (Option (P j))) T Q prime U :=
    statePlacedNormalized ports capacity swapStates_pos Empty.elim (packSchedule 16 js)
  let table (j : J) : Option (Option (P j)) → Pr (Option (Option (P j))) T Q prime U
    | some f => stateMapProg id id some (body j f)
    | none => (pack j (order j)).seq ((Prog.call (some none)).seq (pack j (order j).reverse))
  have apart (k) (hk : k ∈ phaseMoveSuffix T) (i) : ports i ≠ k := by
    have h : rowSwapBlock.tapes+35 ≤ k.val := by simpa [phaseMoveSuffix] using hk
    intro eq
    exact (Nat.not_lt_of_ge h) (show k.val < _ from eq ▸ i.isLt)
  choose base swaps adapt using fun j : J => packedPhaseChild capacity ports (table j) none (some none)
    (edge j) (checked j) (positive j)
    (phaseMoveSuffix T) apart rfl
  refine ⟨T,fits,fun j => Option (P j),table,rate,base,swaps,?_⟩
  intro p blocks j
  unfold RoutedBandChild
  let i := childIndex j
  intro child V a b lane root rows label band position size coords
  obtain ⟨packed,addr,call⟩ := worker p blocks j root rows label band
  obtain ⟨canonical,offset,route⟩ := adapt j p i (rank j)
  have same : packed = canonical := Equiv.ext (fun k => Fin.ext ((addr k).trans (offset k).symm))
  subst canonical
  apply route position coords
  intro smaller u S x ready free
  obtain ⟨z,F,t,y,exec,paid,user,out,clean,frame,act⟩ := call smaller u S x ready free
  exact ⟨z,F,t,y,stateMap_exec id id (fun _ => rfl) some (body' := table j) (fun _ => rfl) exec,
    paid,user,out,clean,frame,act⟩


theorem selectedRoutedBandMoves {U : Type} (stage : Fin 9) (run : StageRun) (afterCopy : Bool) :
    RoutedBandWorkers U (Fin (selectedPhaseSchedule afterCopy).1.length)
      (fun j => phaseChildPositions.choose (stage,run,selectedPhaseIndex afterCopy j)) (selectedMoveEdge afterCopy) := by
  have member (j : Fin (selectedPhaseSchedule afterCopy).1.length) := List.mem_filter.mp
    (List.getElem_mem (l := Geometry.Moves.phaseEdges.filter positiveMove) (selectedPhaseIndex afterCopy j).isLt)
  exact routeBandWorkers _ _ (fun j => Geometry.Moves.phase_checked _ (member j).1)
    (fun j => (phaseChildPositions.choose_spec stage run (selectedPhaseIndex afterCopy j)).1)
    (fun j => Nat.pos_of_ne_zero (bne_iff_ne.mp (member j).2)) (selectedScheduledBandMoves stage run afterCopy)

/-- All COPY windows route the same two seven-atom fields across one spectator.
The recursive price is charged once and the two permutations are local work. -/
theorem selectedRoutedBandCopies {U : Type} (stage : Fin 9) (run : StageRun) :
    RoutedBandWorkers U (Fin Copy.lifecycles.length) (fun j => copyChildPosition (stage,run,j))
      (fun _ => (Copy.life0.sourceFrame,0)) := by
  let edge := (Copy.life0.sourceFrame,0)
  have checked : Geometry.Moves.CheckedPair edge :=
    retainedCopy_checked.1 _ (copySource_mem _ (by simp [Copy.lifecycles]))
  have seven : Geometry.moveRank edge.1 edge.2 = 7 := by
    rw [Geometry.Moves.rank edge checked]
    decide +kernel
  exact routeBandWorkers _ _ (fun _ => checked)
    (fun j => (copyChildPosition_rank stage run.1 run.2 j).trans seven.symm)
    (fun _ => seven ▸ (by decide : 0 < 7)) (selectedScheduledBandCopies stage run)

/-- Read the routed COPY result at the sweep's own interval positions. -/
theorem routedCopyWindow [M8.Machine.Net] {U P : Type} {T Q : ℕ} {stage : Fin 9} {run : StageRun}
    {j : Fin Copy.lifecycles.length} {fits : rowSwapBlock.tapes+35 ≤ T}
    {body : P → Pr P T Q prime U} {entry : P} {D leafRate : ℝ} {rate base swaps : ℕ}
    {p : CutoffNodeInput} {blocks : ℕ}
    (worker : RoutedBandChild (copyChildPosition (stage,run,j)) (Copy.life0.sourceFrame,0)
      fits body entry D leafRate rate base swaps p blocks)
    (root : p.root.Positive) (rows : 142080^(p.depth+1) ∣ p.root.rows)
    (label : p.root.beforeH = blocks*prime^(64*p.root.width)) (band : 49*(p.w+1) ≤ 64*p.cutoff) :
    let child := scheduledChild prime p.node (copyChildPosition (stage,run,j))
    let V := (prime^(p.w+1))^16*p.stageWidth
    ∀ position : Fin (volume prime child) ≃ Fin V, CopyIntervalPositions child (p.w+1) p.stageWidth position →
      ScheduledChildExec p.node child p.w p.stageWidth (Fin.castLEEmb fits)
        (binSyms p.root.width.size p.cutoff) position body entry
        (cutoffTreeBudget D leafRate p.cutoff (p.depth-(p.path.length+1)) child+rate*p.cells+
          4+(base+swaps*swapVolumeRate p.w)*V) true (phaseMoveSuffix T) := by
  intro child V position coords
  have seven : Geometry.Dimensions.value Copy.life0.sourceFrame = 7 := by decide +kernel
  have zero : Geometry.Dimensions.value 0 = 0 := rfl
  have call := worker root rows label band position
  simp only [seven,zero,Nat.min_zero,Nat.max_zero] at call
  exact call (phaseIntervalChild_volume (by decide : 0 ≤ 7) (by decide : 7 ≤ 8) _ _) coords

/-- A call from a scalar phase realizes the physical interval transposition
on its record. The schedule determines both the child and its address map. -/
theorem RoutedBandChild.call {U P : Type} {T Q : ℕ}
    {i : Fin nodeChildren5.length} {edge : ℕ × ℕ} {fits : rowSwapBlock.tapes+35 ≤ T}
    {body : P → Pr P T Q prime U} {entry : P} {D leafRate : ℝ} {rate base swaps : ℕ}
    {p : CutoffNodeInput} {blocks : ℕ}
    (move : RoutedBandChild i edge fits body entry D leafRate rate base swaps p blocks)
    (checked : Geometry.Moves.CheckedPair edge) (pos : 0 < Geometry.moveRank edge.1 edge.2)
    (rank : nodeChildren5[i.val] = Geometry.moveRank edge.1 edge.2)
    (root : p.root.Positive) (rows : 142080^(p.depth+1) ∣ p.root.rows)
    (label : p.root.beforeH = blocks*prime^(64*p.root.width)) (band : 49*(p.w+1) ≤ 64*p.cutoff) :
    let a := Geometry.Dimensions.value edge.1
    let b := Geometry.Dimensions.value edge.2
    let lane := phaseIntervalChild (min a b) (max a b) (p.w+1) p.stageWidth
    let V := (prime^(p.w+1))^16*p.stageWidth
    let bank := scheduledRecordPorts (Fin.castLEEmb fits)
    let stored := RecordReady (b := prime) (w := p.w) (W := p.stageWidth) (d := 16) bank
      (prime^(p.w+1)).size p.stageWidth.size (binSyms p.root.width.size p.cutoff) SparseRoleCircuit.encode
      (fun _ => blank) (fun _ => blank) 0 0
    let child := scheduledChild prime p.node i
    let price := cutoffTreeBudget D leafRate p.cutoff (p.depth-(p.path.length+1)) child
    ∃ size : volume prime lane = V, ∀ (word : Fin V → ZMod 2) u S, stored word S →
      (∀ k, 35 ≤ k.val → S.L k = [] ∧ S.R k = []) →
      let after := fun k : Fin V => Shared50RecursiveNodeRows.transpose (v := lane)
        (one_dvd _) (fun h => word (h.cast size)) (k.cast size.symm)
      ∃ z F t, Exec body ((Prog.call entry).seq (compactOwner (bank 24) (bank 0) (bank 1))) (mk u S) t (mk z F) ∧
        CleanupBound S F t (price+rate*p.cells+6+(base+swaps*swapVolumeRate p.w)*V+
          cleanupWeight (S.L (bank 24)) (S.R (bank 24))+14*V+19) ∧
        z.user = u.user ∧ stored after F ∧ F.L (bank 24) = [] ∧
        F.R (bank 24) = List.ofFn (fun i => SparseRoleCircuit.encode (after i)) ∧
        ∀ k, 35 ≤ k.val → F.L k = [] ∧ F.R k = [] := by
  intro a b lane V bank stored child price
  have smaller : child.width < p.node.width := by
    have h := Nat.mul_lt_mul_of_pos_right ((nodeChildren5_le i).trans_lt (by decide : 42 < 64)) (Nat.succ_pos p.w)
    simpa only [child,scheduledChild,rankDescriptor,p.width,Nat.mul_div_cancel_left _ (by decide : 0 < 64)] using h
  have align : p.B*prime^(64*((p.w+1)*64))*((prime^(p.w+1))^112*
      (p.node.beforeRows*p.rowsPerStage*p.node.between*p.node.afterD)) = p.stageWidth := by
    unfold CutoffNodeInput.stageWidth CutoffNodeInput.stageFactor
    ring
  have coords := scheduledPhaseCoordinates p.node i edge checked (p.w+1) p.B p.rowsPerStage rank p.width p.rows p.label
  dsimp only at coords
  rw [align] at coords
  obtain ⟨e,address,_⟩ := coords
  have size : volume prime lane = V := phaseIntervalChild_volume (phaseInterval_bounds checked pos).1.le
    (phaseInterval_bounds checked pos).2 _ _
  let position := e.symm.trans (finCongr size)
  have inherited : InheritedIntervalPositions child lane size position := by
    intro k
    simpa [position] using address (e.symm k)
  have width : lane.width = child.width := by
    change lane.width = nodeChildren5[i.val]*(p.node.width/64)
    rw [rank,p.width,Nat.mul_div_cancel_left _ (by decide : 0 < 64)]
    exact phaseIntervalChild_width checked (p.w+1) p.stageWidth
  refine ⟨size,?_⟩
  intro word u S ready free after
  obtain ⟨z,F,t,y,exec,paid,user,out,fresh,_,action⟩ :=
    move root rows label band position size inherited smaller u S word ready ((suffixClean fits S).2 free)
  have eq : y = after := (inherited.transpose_iff width word y).1 action
  subst y
  have wordAt : WordAtZero after (F.L (bank 24)) (F.R (bank 24)) := by
    intro k
    rw [← encodedOwnerCell]
    simpa only [sub_zero,List.map_ofFn] using out.src k
  obtain ⟨v,same,finish⟩ := compactOwner_exec body (bank 24) (bank 0) (bank 1)
    (by simp [List.nodup_cons,bank.injective.eq_iff]) after z F wordAt
    (out.scratch 0 (by decide)).1 (out.scratch 0 (by decide)).2 (out.scratch 1 (by decide)).2
  let xs := List.ofFn fun i => SparseRoleCircuit.encode (a := prime) (after i)
  let G := {F with L := Function.update F.L (bank 24) [], R := Function.update F.R (bank 24) xs}
  have kept k (ne : k ≠ bank 24) : G.L k = F.L k ∧ G.R k = F.R k := by simp [G,ne]
  have zl : G.L (bank 24) = [] := by simp [G]
  have zr : G.R (bank 24) = xs := by simp [G]
  have bill : CleanupBound S F (t+2) (price+rate*p.cells+6+(base+swaps*swapVolumeRate p.w)*V) := by
    intro js nd
    have h := paid js nd
    change t+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js S+
      (price+rate*p.cells+4+(base+swaps*swapVolumeRate p.w)*V) at h
    change _+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js S+_
    omega
  refine ⟨v,G,_,(Exec.call exec).seq finish,?_,same.trans user,?_,zl,zr,?_⟩
  · simpa only [xs,List.length_ofFn] using compactCharge (bank 24) S F xs bill
  · apply out.returnPayload (outBank := bank) (fun i hi => kept _ (bank.injective.ne hi))
    intro k
    rw [zl,zr,sub_zero]
    rw [← List.map_ofFn,encodedOwnerCell,readAt_nil_left,putWord_blank_zero]
  · intro k hk
    have ne : k ≠ bank 24 := fun eq => by
      have h := congrArg Fin.val eq
      change k.val = 24 at h
      omega
    obtain ⟨l,r⟩ := (suffixClean fits F).1 fresh k hk
    exact ⟨(kept k ne).1.trans l,(kept k ne).2.trans r⟩


/-- Share only the routed payload with the selected owner. The returned bank
represents the updated family, including its two volume counters. -/
theorem RoutedBandChild.ownerCall {U P : Type} {T H Q k : ℕ}
    {i : Fin nodeChildren5.length} {edge : ℕ × ℕ} {fits : rowSwapBlock.tapes+35 ≤ T}
    {body : P → Pr P T Q prime U} {entry : P} {D leafRate : ℝ} {rate base swaps : ℕ}
    {p : CutoffNodeInput} {blocks : ℕ}
    (move : RoutedBandChild i edge fits body entry D leafRate rate base swaps p blocks)
    (checked : Geometry.Moves.CheckedPair edge) (pos : 0 < Geometry.moveRank edge.1 edge.2)
    (rank : nodeChildren5[i.val] = Geometry.moveRank edge.1 edge.2)
    (root : p.root.Positive) (rows : 142080^(p.depth+1) ∣ p.root.rows)
    (label : p.root.beforeH = blocks*prime^(64*p.root.width)) (band : 49*(p.w+1) ≤ 64*p.cutoff)
    (owner : Fin k) (place : Fin T ↪ Fin H) (fan : Fin (k+2) ↪ Fin H)
    (shared : place (scheduledRecordPorts (Fin.castLEEmb fits) 24) = fan (owner.castAdd 2))
    (apart : ∀ i, i ≠ owner.castAdd 2 → ∀ l, place l ≠ fan i) :
    let a := Geometry.Dimensions.value edge.1
    let b := Geometry.Dimensions.value edge.2
    let lane := phaseIntervalChild (min a b) (max a b) (p.w+1) p.stageWidth
    let V := (prime^(p.w+1))^16*p.stageWidth
    let bank := scheduledRecordPorts (Fin.castLEEmb fits)
    let stored := RecordReady (b := prime) (w := p.w) (W := p.stageWidth) (d := 16) bank
      (prime^(p.w+1)).size p.stageWidth.size (binSyms p.root.width.size p.cutoff) SparseRoleCircuit.encode
      (fun _ => blank) (fun _ => blank) 0 0
    let child := scheduledChild prime p.node i
    let price := cutoffTreeBudget D leafRate p.cutoff (p.depth-(p.path.length+1)) child
    let code := (Prog.call entry).seq (compactOwner (bank 24) (bank 0) (bank 1))
    ∃ size : volume prime lane = V, ∀ (data : Fin k → Fin V → ZMod 2) u S,
      HelperFan fan data S → (∃ old, stored old (embStk place S)) →
      (∀ i, 35 ≤ i.val → S.L (place i) = [] ∧ S.R (place i) = []) →
      let after := fun i : Fin V => Shared50RecursiveNodeRows.transpose (v := lane)
        (one_dvd _) (fun h => data owner (h.cast size)) (i.cast size.symm)
      ∃ z F t, Exec (embTab place body) (embProg place id code) (mk u S) t (mk z F) ∧
        CleanupBound S F (t+tapeCharge cleanupWeight (frameSlots fan) F)
          (price+rate*p.cells+6+(base+swaps*swapVolumeRate p.w)*V+16*V+23+
            tapeCharge cleanupWeight (frameSlots fan) S) ∧
        z.user = u.user ∧ HelperFan fan (Function.update data owner after) F ∧
        stored after (embStk place F) ∧ (∀ i, 35 ≤ i.val → F.L (place i) = [] ∧ F.R (place i) = []) ∧
        ∀ i, (∀ l, place l ≠ i) → F.L i = S.L i ∧ F.R i = S.R i := by
  intro a b lane V bank stored child price code
  obtain ⟨size,call⟩ := move.call checked pos rank root rows label band
  refine ⟨size,?_⟩
  intro data u S live previous free after
  obtain ⟨old,prepared⟩ := previous
  change place (bank 24) = _ at shared
  have ready : stored (data owner) (embStk place S) := by
    apply prepared.returnPayload (outBank := bank) (fun _ _ => ⟨rfl,rfl⟩)
    intro h
    have cell := fanPayload live owner h
    change _ = readAt blank (S.L (place (bank 24))) (S.R (place (bank 24))) _
    rw [shared]
    simpa only [List.map_ofFn] using cell.symm
  obtain ⟨v,B,t,exec,bill,user,out,zl,zr,fresh⟩ := call (data owner) (embDn place u) (embStk place S) ready free
  have payload : RecordPayload (bank 24) (fun _ => blank) 0 after B := fun h => by simpa only [List.map_ofFn] using out.src h
  obtain ⟨z,F,run,same,result,view,frame⟩ := placeIdleOwner_exec place (bank 24) fan owner shared apart
    body (embTab place body) id (fun _ => rfl) code u S data live v B t after exec payload
  rw [← view] at bill out fresh zl zr
  have paid := CleanupBound.place place frame bill
  refine ⟨z,F,t,run,?_,same.trans user,result,out,fresh,frame⟩
  let target := fan (owner.castAdd 2)
  have left : F.L target = [] := by
    change F.L (fan (owner.castAdd 2)) = []
    rw [← shared]
    exact zl
  have right : (F.R target).length = V := by
    change (F.R (fan (owner.castAdd 2))).length = V
    rw [← shared]
    change ((embStk place F).R (bank 24)).length = V
    rw [zr,List.length_ofFn]
  let weight := cleanupWeight (S.L target) (S.R target)
  have balance (js : List (Fin H)) (nd : js.Nodup) (inside : ∀ l ∈ js, ∃ i, fan i = l) :
      tapeCharge cleanupWeight js F+(if target ∈ js then weight else 0) =
      tapeCharge cleanupWeight js S+(if target ∈ js then 2*V+4 else 0) := by
    induction js with
    | nil => simp [tapeCharge]
    | cons l js ih =>
      have tail := ih nd.of_cons (fun a ha => inside a (List.mem_cons_of_mem _ ha))
      by_cases eq : l = target
      · subst l
        simp [tapeCharge,cleanupWeight,nd.notMem,left,right,weight] at tail ⊢
        omega
      · obtain ⟨i,rfl⟩ := inside l List.mem_cons_self
        have ne : i ≠ owner.castAdd 2 := fun h => eq (congrArg fan h)
        obtain ⟨l,r⟩ := frame _ (apart i ne)
        simp [tapeCharge,l,r,Ne.symm eq] at tail ⊢
        omega
  have total := balance (frameSlots fan) (frameSlots_nodup fan) (fun l => (mem_frameSlots fan l).mp)
  have member : target ∈ frameSlots fan := (mem_frameSlots fan _).mpr ⟨_,rfl⟩
  simp only [member,ite_true] at total
  intro js nd
  have h := paid js nd
  change t+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js S+
    (price+rate*p.cells+6+(base+swaps*swapVolumeRate p.w)*V+
      cleanupWeight (S.L (place (bank 24))) (S.R (place (bank 24)))+14*V+19) at h
  rw [shared] at h
  change _+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js S+_
  dsimp only [weight,target] at total
  omega


private def phaseBasisSlot {n : ℕ} (src : Fin n) : Fin n ↪ Fin (1+n) :=
  (Fin.natAddEmb 1).trans (Equiv.swap (src.natAdd 1) ((0 : Fin 1).castAdd n)).toEmbedding

private theorem phaseBasisSlot_source {n : ℕ} (src : Fin n) :
    phaseBasisSlot src src = (0 : Fin 1).castAdd n := Equiv.swap_apply_left ..

private theorem phaseBasisSlot_private {n : ℕ} (src i : Fin n) (ne : i ≠ src) :
    phaseBasisSlot src i = i.natAdd 1 := by
  apply Equiv.swap_apply_of_ne_of_ne
  · exact (Fin.natAddEmb 1).injective.ne ne
  · intro eq
    have h := congrArg Fin.val eq
    change 1+i.val = 0 at h
    omega

/-- Place both clean basis programs and the routed worker on one owner.
The disjointness facts follow the execution order so that later programs
retain their prepared private tapes. -/
theorem phaseMoveBanks {T k : ℕ} (src : Fin T) (owner : Fin k)
    (A B : List (FlatCoordinateSchedule.Op 16)) :
    ∃ (H : ℕ) (place : Fin T ↪ Fin H) (fan : Fin (k+2) ↪ Fin H)
      (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin H)
      (b : Fin (FlatCoordinateCleanSchedule.tapeCount B) ↪ Fin H),
      place src = fan (owner.castAdd 2) ∧ a (segmentSource A) = fan (owner.castAdd 2) ∧
      b (segmentSource B) = fan (owner.castAdd 2) ∧
      (∀ i, i ≠ owner.castAdd 2 → (∀ l, place l ≠ fan i) ∧ (∀ l, a l ≠ fan i) ∧ (∀ l, b l ≠ fan i)) ∧
      (∀ i, i ≠ src → ∀ l, a l ≠ place i) ∧
      (∀ i, i ≠ segmentSource B → (∀ l, a l ≠ b i) ∧ (∀ l, place l ≠ b i)) ∧
      ∃ (ra : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin H)
        (rb : Fin (FlatCoordinateCleanSchedule.tapeCount B) ↪ Fin H),
        (∀ i l, place i ≠ ra l) ∧ (∀ i l, place i ≠ rb l) ∧ (∀ i l, ra i ≠ rb l) ∧
        (∀ l i, fan i ≠ ra l) ∧ (∀ l i, fan i ≠ rb l) ∧
        (∀ l, l ≠ segmentSource A → a l = ra l) ∧ (∀ l, l ≠ segmentSource B → b l = rb l) := by
  let m := FlatCoordinateCleanSchedule.tapeCount A
  let n := FlatCoordinateCleanSchedule.tapeCount B
  obtain ⟨place,fan,a,b,shared,enter,leave,off,later,owners,controls⟩ :=
    copyWorkspacePlacement src owner m n
  let am := phaseBasisSlot (segmentSource A)
  let bn := phaseBasisSlot (segmentSource B)
  have left := (congrArg a (phaseBasisSlot_source (segmentSource A))).trans (enter.trans shared.symm)
  have right := (congrArg b (phaseBasisSlot_source (segmentSource B))).trans (leave.trans shared.symm)
  refine ⟨_,place,fan,am.trans a,bn.trans b,shared.symm,left,right,?_,?_,?_,?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i =>
      intro ne
      obtain ⟨ha,hp,hb⟩ := owners i (fun eq => ne (congrArg (Fin.castAdd 2) eq))
      exact ⟨hp,fun l => ha (am l),fun l => hb (bn l)⟩
    | right i =>
      intro _
      obtain ⟨ha,hp,hb⟩ := controls i
      exact ⟨hp,fun l => ha (am l),fun l => hb (bn l)⟩
  · exact fun i ne l => off i (place.injective.ne ne) (am l)
  · intro i ne
    have eq := phaseBasisSlot_private _ _ ne
    obtain ⟨ha,hp⟩ := later i
    exact ⟨fun l => (congrArg b eq).symm ▸ ha (am l),(congrArg b eq).symm ▸ hp⟩
  · let ra := (Fin.natAddEmb 1).trans a
    let rb := (Fin.natAddEmb 1).trans b
    have privateA l : ra l ≠ place src := by
      rw [← enter]
      exact a.injective.ne (fun eq => by have h := congrArg Fin.val eq; change 1+l.val = 0 at h; omega)
    have privateB l := (later l).2 src
    refine ⟨ra,rb,?_,fun i l => (later l).2 i,fun i l => (later l).1 _,?_,?_,
      fun l ne => congrArg a (phaseBasisSlot_private _ _ ne),fun l ne => congrArg b (phaseBasisSlot_private _ _ ne)⟩
    · intro i l
      by_cases eq : i = src
      · exact eq ▸ (privateA l).symm
      · exact (off i (place.injective.ne eq) _).symm
    · intro l i
      induction i using Fin.addCases with
      | left i =>
        by_cases eq : i = owner
        · subst i; exact shared ▸ (privateA l).symm
        · exact ((owners i eq).1 _).symm
      | right i => exact ((controls i).1 _).symm
    · intro l i
      induction i using Fin.addCases with
      | left i =>
        by_cases eq : i = owner
        · subst i; exact shared ▸ privateB l
        · exact ((owners i eq).2.2 _).symm
      | right i => exact ((controls i).2.2 _).symm

noncomputable def phaseBasisTapes {w W : ℕ} (stages : List (FlatCoordinateSchedule.Op 16))
    (word : Fin ((prime^w)^16*W) → ZMod 2) :=
  SharedBankStageInput.raw (FlatCoordinateShiftSharedBank.common (d := 16) (b := w) (W := W)
    (fun i => SparseRoleCircuit.encode (word i))) (FlatCoordinateCleanSchedule.tapeCount stages)

/-- Away from its source, a basis pass has the same initial tapes for every
owner word. Thus both workspaces can be prepared before the MOVE. -/
theorem phaseBasisTapes_off {w W : ℕ} (stages : List (FlatCoordinateSchedule.Op 16))
    (x y : Fin ((prime^w)^16*W) → ZMod 2) (i : Fin (FlatCoordinateCleanSchedule.tapeCount stages))
    (other : i ≠ segmentSource stages) :
    (phaseBasisTapes stages x).head i = (phaseBasisTapes stages y).head i ∧
      (phaseBasisTapes stages x).tape i = (phaseBasisTapes stages y).tape i := by
  have same := basisWorkspace_eq stages x y
  refine ⟨rfl,?_⟩
  simpa only [basisWorkspace,SharedPlacementAlphabet.setTape,Function.update_of_ne other,phaseBasisTapes]
    using congrArg (fun (bank : Tapes _ prime) => bank.tape i) same

/-- Execute a certified COPY or MOVE basis pass on a single payload tape. -/
theorem phaseBasisPayloadPass {P U : Type} {T Q w W : ℕ} (stages : List (FlatCoordinateSchedule.Op 16))
    (ports : Fin (FlatCoordinateCleanSchedule.tapeCount stages) ↪ Fin T)
    (body : P → Pr P T Q prime U) (capacity : _ ≤ Q)
    (x : Fin ((prime^w)^16*W) → ZMod 2) (y : Fin ((prime^w)^16*W) → ZMod 2)
    (pass : HoareTime (FlatCoordinateCleanSchedule.program stages) (fun z => z = phaseBasisTapes stages x)
      (fun z => z = phaseBasisTapes stages y) (FlatCoordinateCleanSchedule.constant stages*((prime^w)^16*W))) :
    let code := embProg ports (Empty.elim : Empty → P) (foreign (U := U) (liftQ (FlatCoordinateCleanSchedule.program stages) capacity))
    let rate := 13*(FlatCoordinateCleanSchedule.constant stages*(FlatCoordinateCleanSchedule.tapeCount stages+5))
    ∀ u S, RecordPayload (ports (segmentSource stages)) (fun _ => blank) 0 x S →
      (∀ i, i ≠ segmentSource stages → ∀ h, (phaseBasisTapes stages (fun _ => 0 : Fin ((prime^w)^16*W) → ZMod 2)).tape i h =
        readAt blank (S.L (ports i)) (S.R (ports i)) (h-(phaseBasisTapes stages (fun _ => 0 : Fin ((prime^w)^16*W) → ZMod 2)).head i)) →
      ∃ z F t, Exec body code (mk u S) t (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F t (rate*((prime^w)^16*W)+78) ∧
        RecordPayload (ports (segmentSource stages)) (fun _ => blank) 0 y F ∧
        RepT (phaseBasisTapes stages y) (embStk ports F).L (embStk ports F).R ∧
        ∀ j, (∀ i, ports i ≠ j) → F.L j = S.L j ∧ F.R j = S.R j := by
  intro code rate u S word work
  have source (x : Fin ((prime^w)^16*W) → ZMod 2) (h : ℤ) :
      (phaseBasisTapes stages x).tape (segmentSource stages) h =
        RadixToBinary.binaryEncoding.encode (putWord (fun _ => blank) 0
          ((List.ofFn x).map SparseRoleCircuit.encode) h) := by
    rw [List.map_ofFn]
    rfl
  have input : RepT (phaseBasisTapes stages x) (embStk ports S).L (embStk ports S).R := by
    intro i h
    by_cases eq : i = segmentSource stages
    · subst i
      rw [source]
      change _ = readAt blank (S.L (ports _)) (S.R (ports _)) (h-0)
      exact (word h).symm
    · obtain ⟨head,tape⟩ := phaseBasisTapes_off stages x (fun _ => 0) i eq
      rw [head,tape]
      exact work i eq h
  obtain ⟨z,F,t,exec,time,user,out,frame⟩ := placedHoare_exec _ ports capacity body pass u S input
  have payload : RecordPayload (ports (segmentSource stages)) (fun _ => blank) 0 y F := by
    intro h
    rw [← source]
    exact (out (segmentSource stages) h).symm
  refine ⟨z,F,t,exec,user,?_,payload,out,frame⟩
  intro js nd
  apply (foreignCleanupBound exec js nd).trans
  apply Nat.add_le_add_left
  exact (Nat.mul_le_mul_left 13 time).trans (by dsimp only [rate]; exact le_of_eq (by ring))

/-- Execute a certified basis pass on one represented owner. Only the
private registers need an entry representation distinct from the owner bank. -/
theorem phaseBasisOwnerPass {P U : Type} {T Q k w W : ℕ} (stages : List (FlatCoordinateSchedule.Op 16))
    (ports : Fin (FlatCoordinateCleanSchedule.tapeCount stages) ↪ Fin T)
    (fan : Fin (k+2) ↪ Fin T) (owner : Fin k)
    (shared : ports (segmentSource stages) = fan (owner.castAdd 2))
    (apart : ∀ i, i ≠ owner.castAdd 2 → ∀ l, ports l ≠ fan i)
    (body : P → Pr P T Q prime U) (capacity : _ ≤ Q)
    (data : Fin k → Fin ((prime^w)^16*W) → ZMod 2) (y : Fin ((prime^w)^16*W) → ZMod 2)
    (pass : HoareTime (FlatCoordinateCleanSchedule.program stages) (fun z => z = phaseBasisTapes stages (data owner))
      (fun z => z = phaseBasisTapes stages y) (FlatCoordinateCleanSchedule.constant stages*((prime^w)^16*W))) :
    let code := embProg ports (Empty.elim : Empty → P) (foreign (U := U) (liftQ (FlatCoordinateCleanSchedule.program stages) capacity))
    let rate := 26*(FlatCoordinateCleanSchedule.constant stages*(FlatCoordinateCleanSchedule.tapeCount stages+5))
    ∀ u S, HelperFan fan data S →
      (∀ i, i ≠ segmentSource stages → ∀ h, (phaseBasisTapes stages (fun _ => 0 : Fin ((prime^w)^16*W) → ZMod 2)).tape i h =
        readAt blank (S.L (ports i)) (S.R (ports i)) (h-(phaseBasisTapes stages (fun _ => 0 : Fin ((prime^w)^16*W) → ZMod 2)).head i)) →
      ∃ z F t, Exec body code (mk u S) t (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F (t+tapeCharge cleanupWeight (frameSlots fan) F)
          (rate*((prime^w)^16*W)+156+tapeCharge cleanupWeight (frameSlots fan) S) ∧
        HelperFan fan (Function.update data owner y) F ∧
        RepT (phaseBasisTapes stages y) (embStk ports F).L (embStk ports F).R ∧
        ∀ j, (∀ i, ports i ≠ j) → F.L j = S.L j ∧ F.R j = S.R j := by
  intro code rate u S live work
  have word : RecordPayload (ports (segmentSource stages)) (fun _ => blank) 0 (data owner) S := by
    rw [shared]
    intro h
    exact fanPayload live owner h
  obtain ⟨z,F,t,exec,user,paid,out,rep,frame⟩ :=
    phaseBasisPayloadPass stages ports body capacity (data owner) y pass u S word work
  have payload := shared ▸ out
  refine ⟨z,F,t,exec,user,?_,fanUpdate owner y live payload (fun i ne => frame _ (apart i ne)),rep,frame⟩
  intro js nd
  have h := paid js nd
  have stock := paid (frameSlots fan) (frameSlots_nodup fan)
  let R := FlatCoordinateCleanSchedule.constant stages*(FlatCoordinateCleanSchedule.tapeCount stages+5)
  change t+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js S+(13*R)*_+78 at h
  change t+tapeCharge cleanupWeight (frameSlots fan) F ≤ tapeCharge cleanupWeight (frameSlots fan) S+(13*R)*_+78 at stock
  change _+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js S+_
  dsimp only [rate]
  change _ ≤ _+((26*R)*_+156+_)
  simp only [Nat.mul_assoc] at h stock ⊢
  omega

open M8.Machine.Segments in
/-- The certified basis programs turn the interval transpose returned by
the owner call into the selected scalar MOVE, with linear cost on each side. -/
theorem selectedOwnerBasis (afterCopy : Bool) (j : Fin (selectedPhaseSchedule afterCopy).1.length) :
    let edge := selectedMoveEdge afterCopy j
    let a := Geometry.Dimensions.value edge.1
    let b := Geometry.Dimensions.value edge.2
    ∃ (C : Matrix (Fin 8) (Fin 8) ℚ) (rev : CopyBasisPass C.adjugate) (fwd : CopyBasisPass C),
    let A := description _ rev.good
    let B := description _ fwd.good
    ∀ (p : CutoffNodeInput) (k : ℕ) (owners : Fin 661 ↪ Fin k),
    let w := p.w+1
    let W := p.stageWidth
    let V := (prime^w)^16*W
    let lane := phaseIntervalChild (min a b) (max a b) w W
    let bank := fun stages (word : Fin V → ZMod 2) => phaseBasisTapes stages word
    let i := selectedPhaseIndex afterCopy j
    let owner := owners (paidRegister i.val)
    ∀ (data : Fin k → Fin V → ZMod 2) (size : volume prime lane = V),
      ∃ loaded y : Fin V → ZMod 2,
        HoareTime (FlatCoordinateCleanSchedule.program A) (fun z => z = bank A (data owner))
          (fun z => z = bank A loaded) (FlatCoordinateCleanSchedule.constant A*V) ∧
        let moved := fun h : Fin V => Shared50RecursiveNodeRows.transpose (v := lane) (one_dvd _)
          (fun l => loaded (l.cast size)) (h.cast size.symm)
        HoareTime (FlatCoordinateCleanSchedule.program B) (fun z => z = bank B moved)
          (fun z => z = bank B y) (FlatCoordinateCleanSchedule.constant B*V) ∧
        Function.update data owner y = moveOwnerEffect owners data i.val edge := by
  intro edge a b
  have mem := List.mem_filter.mp (List.getElem_mem (l := Geometry.Moves.phaseEdges.filter positiveMove)
    (selectedPhaseIndex afterCopy j).isLt)
  have checked := Geometry.Moves.phase_checked edge mem.1
  have pos : 0 < Geometry.moveRank edge.1 edge.2 := Nat.pos_of_ne_zero (bne_iff_ne.mp mem.2)
  obtain ⟨C,shape,rev,fwd⟩ := modular_move_profile.choose_spec.1 edge checked
  refine ⟨C,rev,fwd,?_⟩
  intro A B p k owners w W V lane bank i owner data size
  have cells : 0 < p.cells := Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _)
    (Nat.mul_pos p.idlePositive (by decide))
  have positive : 0 < W := Nat.pos_of_mul_pos_left (p.stageCells ▸ cells)
  obtain ⟨loaded,y,first,last,read⟩ := phaseBasis_runs (w := w) (phaseInterval_bounds checked pos).1.le
    (phaseInterval_bounds checked pos).2 positive C rev fwd (data owner)
  refine ⟨loaded,y,first,last,moveOwnerEffect_of_exec owners data i.val edge checked y ?_⟩
  intro s h
  simp only [copyAddress_index,selectedWord,selectedRaw,shape]
  exact read s h

open M8.Machine.Segments in
def IntervalBasisAction (edge : ℕ × ℕ) (lo hi : ℕ) : Prop :=
    ∃ (C : Matrix (Fin 8) (Fin 8) ℚ) (rev : CopyBasisPass C.adjugate) (fwd : CopyBasisPass C),
    let A := description _ rev.good
    let B := description _ fwd.good
    ∀ (w W : ℕ) [NeZero (prime^w)], 0 < W →
    let V := (prime^w)^16*W
    let lane := phaseIntervalChild lo hi w W
    ∀ (x : Fin V → ZMod 2) (size : volume prime lane = V),
      ∃ loaded y : Fin V → ZMod 2,
        HoareTime (FlatCoordinateCleanSchedule.program A) (fun z => z = phaseBasisTapes A x)
          (fun z => z = phaseBasisTapes A loaded) (FlatCoordinateCleanSchedule.constant A*V) ∧
        let moved := fun h : Fin V => Shared50RecursiveNodeRows.transpose (v := lane) (one_dvd _)
          (fun l => loaded (l.cast size)) (h.cast size.symm)
        HoareTime (FlatCoordinateCleanSchedule.program B) (fun z => z = phaseBasisTapes B moved)
          (fun z => z = phaseBasisTapes B y) (FlatCoordinateCleanSchedule.constant B*V) ∧
        ∀ s h, y (copyAddress.symm (AffineFieldProgram.run (selectedWord w edge) s,h)) =
          x (copyAddress.symm (s,h))

open M8.Machine.Segments in
theorem intervalBasisAction (edge : ℕ × ℕ) (checked : Geometry.Moves.CheckedPair edge)
    (lo hi : ℕ) (ordered : lo ≤ hi) (fits : hi ≤ 8)
    (low : min (Geometry.Dimensions.value edge.1) (Geometry.Dimensions.value edge.2) = lo)
    (high : max (Geometry.Dimensions.value edge.1) (Geometry.Dimensions.value edge.2) = hi) :
    IntervalBasisAction edge lo hi := by
  obtain ⟨C,shape,rev,fwd⟩ := modular_move_profile.choose_spec.1 edge checked
  refine ⟨C,rev,fwd,?_⟩
  intro A B w W inst pos V lane x size
  obtain ⟨loaded,y,enter,leave,action⟩ := phaseBasis_runs (w := w) ordered fits pos C rev fwd x
  refine ⟨loaded,y,enter,leave,?_⟩
  intro s h
  simp only [copyAddress_index,selectedWord,selectedRaw,shape,low,high]
  exact action s h

theorem selectedCopyOwnerBasis (life : Copy.Lifecycle) (scheduled : life ∈ Copy.lifecycles) :
    IntervalBasisAction (life.sourceFrame,0) 0 7 := by
  have dims : Geometry.Dimensions.value life.sourceFrame = 7 := by
    have all : ∀ l ∈ Copy.lifecycles, Geometry.Dimensions.value l.sourceFrame = 7 := by decide +kernel
    exact all _ scheduled
  apply intervalBasisAction _ (retainedCopy_checked.1 _ (copySource_mem life scheduled)) _ _ (by decide) (by decide)
  · exact Nat.min_zero _
  · exact (Nat.max_zero _).trans dims

def ScalarMoveSeed {T H : ℕ} (p : CutoffNodeInput) (fits : rowSwapBlock.tapes+35 ≤ T)
    (A B : List (FlatCoordinateSchedule.Op 16)) (place : Fin T ↪ Fin H)
    (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin H)
    (b : Fin (FlatCoordinateCleanSchedule.tapeCount B) ↪ Fin H) (S : Stacks H prime) : Prop :=
    let bank := scheduledRecordPorts (Fin.castLEEmb fits)
    let stored := RecordReady (b := prime) (w := p.w) (W := p.stageWidth) (d := 16) bank
      (prime^(p.w+1)).size p.stageWidth.size (binSyms p.root.width.size p.cutoff) SparseRoleCircuit.encode
      (fun _ => blank) (fun _ => blank) 0 0
    let work := fun stages (ports : Fin (FlatCoordinateCleanSchedule.tapeCount stages) ↪ Fin H) (S : Stacks H prime) =>
      let seed := phaseBasisTapes (w := p.w+1) (W := p.stageWidth) stages (fun _ => 0)
      ∀ i, i ≠ segmentSource stages → ∀ h, seed.tape i h = readAt blank (S.L (ports i)) (S.R (ports i)) (h-seed.head i)
    (∃ old, stored old (embStk place S)) ∧ (∀ i, 35 ≤ i.val → S.L (place i) = [] ∧ S.R (place i) = []) ∧
      work A a S ∧ work B b S

private theorem scalarMoveSeed_layout {T H : ℕ} (fits : rowSwapBlock.tapes+35 ≤ T)
    (A B : List (FlatCoordinateSchedule.Op 16)) (place : Fin T ↪ Fin H)
    (a ra : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin H)
    (b rb : Fin (FlatCoordinateCleanSchedule.tapeCount B) ↪ Fin H)
    (pa : ∀ i l, place i ≠ ra l) (pb : ∀ i l, place i ≠ rb l) (ab : ∀ i l, ra i ≠ rb l)
    (sameA : ∀ i, i ≠ segmentSource A → a i = ra i) (sameB : ∀ i, i ≠ segmentSource B → b i = rb i) :
    let regs := (Fin.castLEEmb fits).trans place
    let layout : WorkerBasisLayout regs := ⟨A,B,ra,rb,fun i => pa ((Fin.castLEEmb fits) i),fun i => pb ((Fin.castLEEmb fits) i),ab⟩
    ∀ p : CutoffNodeInput, ScalarMoveSeed p fits A B place a b
      (layout.seed p.w p.stageWidth (binSyms p.root.width.size p.cutoff)) := by
  intro regs layout p
  let record := binSyms (A := prime) p.root.width.size p.cutoff
  let X := moveRecordSeed p.w p.stageWidth record [] []
  let S := layout.seed p.w p.stageWidth record
  obtain ⟨hx,clear⟩ := moveRecordStacks (w := p.w) (W := p.stageWidth) record (fun _ => blank) 0 [] []
    (fun z => by simp [readAt_nil_left,wordTape_nil]; rfl)
  obtain ⟨rx,ay,bz⟩ := recordBasisStacks_banks regs ra rb (fun i => pa _) (fun i => pb _) ab X
    (basisHeaderStacks A (p.w+1) p.stageWidth) (basisHeaderStacks B (p.w+1) p.stageWidth)
  unfold ScalarMoveSeed
  intro bank stored work
  have keep (i : Fin 35) : (embStk place S).L (bank i) = X.L (scheduledRecordPorts (Function.Embedding.refl _) i) ∧
      (embStk place S).R (bank i) = X.R (scheduledRecordPorts (Function.Embedding.refl _) i) := rx _
  refine ⟨⟨0,hx.returnPayload (fun i _ => keep i) (fun z => by rw [(keep 24).1,(keep 24).2]; exact (hx.src z).symm)⟩,?_,?_,?_⟩
  · intro i hi
    by_cases h : i.val < rowSwapBlock.tapes+35
    · obtain ⟨l,r⟩ := rx ⟨i.val,h⟩
      exact ⟨l.trans (clear ⟨i.val,h⟩ hi).1,r.trans (clear ⟨i.val,h⟩ hi).2⟩
    · have off (j) : regs j ≠ place i := place.injective.ne (fun eq => h (by
        have val := congrArg Fin.val eq
        change j.val = i.val at val
        exact val ▸ j.isLt))
      simp only [WorkerBasisLayout.seed,layout,recordBasisStacks,and_self,embExt_off _ _ off,
        embExt_off _ _ (fun j => (pa i j).symm),embExt_off _ _ (fun j => (pb i j).symm)]
  · intro i ne z
    have l : S.L (ra i) = (basisHeaderStacks A (p.w+1) p.stageWidth).L i := (ay i).1
    have r : S.R (ra i) = (basisHeaderStacks A (p.w+1) p.stageWidth).R i := (ay i).2
    change _ = readAt blank (S.L (a i)) (S.R (a i)) _
    rw [sameA i ne,l,r]
    simpa only [basisWorkspace,SharedPlacementAlphabet.setTape,Function.update_of_ne ne,phaseBasisTapes] using
      basisHeaderStacks_rep (w := p.w+1) (W := p.stageWidth) A (fun _ => 0) i z
  · intro i ne z
    have l : S.L (rb i) = (basisHeaderStacks B (p.w+1) p.stageWidth).L i := (bz i).1
    have r : S.R (rb i) = (basisHeaderStacks B (p.w+1) p.stageWidth).R i := (bz i).2
    change _ = readAt blank (S.L (b i)) (S.R (b i)) _
    rw [sameB i ne,l,r]
    simpa only [basisWorkspace,SharedPlacementAlphabet.setTape,Function.update_of_ne ne,phaseBasisTapes] using
      basisHeaderStacks_rep (w := p.w+1) (W := p.stageWidth) B (fun _ => 0) i z

def ScalarMoveBlock {T H Q : ℕ} {P U : Type} (stage : Fin 9) (run : StageRun) (afterCopy : Bool)
    (j : Fin (selectedPhaseSchedule afterCopy).1.length) (fits : rowSwapBlock.tapes+35 ≤ T)
    (A B : List (FlatCoordinateSchedule.Op 16)) (place : Fin T ↪ Fin H) (fan : Fin (142081+2) ↪ Fin H)
    (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin H) (b : Fin (FlatCoordinateCleanSchedule.tapeCount B) ↪ Fin H)
    (host : P → Pr P H Q prime U) (code : Pr P H Q prime U)
    (p : CutoffNodeInput) (D leafRate : ℝ) (rate base swaps : ℕ) : Prop :=
    let _ := BinaryRadixEqualShared.supplierNet
    let V := (prime^(p.w+1))^16*p.stageWidth
    let child := scheduledChild prime p.node (phaseChildPositions.choose (stage,run,selectedPhaseIndex afterCopy j))
    let price := cutoffTreeBudget D leafRate p.cutoff (p.depth-(p.path.length+1)) child
    ∀ (data : Fin 142081 → Fin V → ZMod 2) u S, HelperFan fan data S →
      ∀ seed, ScalarMoveSeed p fits A B place a b seed →
      (∀ l, (∀ i, fan i ≠ l) → S.L l = seed.L l ∧ S.R l = seed.R l) →
      ∃ z F t, Exec host code (mk u S) t (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F (t+tapeCharge cleanupWeight (frameSlots fan) F)
          (price+rate*V+(base+swaps*swapVolumeRate p.w)*V+341+tapeCharge cleanupWeight (frameSlots fan) S) ∧
        HelperFan fan (selectedMoveOutput (w := p.w+1) (W := p.stageWidth) stage run afterCopy j data) F

/-- Execute the scalar gates, both basis passes and the routed worker on
one host. The middle call pays the recursive price once. -/
theorem scalarRoutedMove (stage : Fin 9) (run : StageRun) (afterCopy : Bool)
    (j : Fin (selectedPhaseSchedule afterCopy).1.length) :
    ∃ states : ℕ, ∀ {T : ℕ} (fits : rowSwapBlock.tapes+35 ≤ T),
    ∃ (A B : List (FlatCoordinateSchedule.Op 16)) (H : ℕ) (place : Fin T ↪ Fin H)
      (fan : Fin (142081+2) ↪ Fin H) (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin H)
      (b : Fin (FlatCoordinateCleanSchedule.tapeCount B) ↪ Fin H)
      (layout : WorkerBasisLayout ((Fin.castLEEmb fits).trans place)),
    layout.OwnerTapes fan ∧ (∀ p : CutoffNodeInput, ScalarMoveSeed p fits A B place a b
      (layout.seed p.w p.stageWidth (binSyms p.root.width.size p.cutoff))) ∧
    ∀ {P U : Type} {Q : ℕ} (body : P → Pr P T Q prime U) (entry : P), states ≤ Q →
    let host := embTab place body
    ∃ (code : Pr P H Q prime U) (localRate : ℕ),
    ∀ (p : CutoffNodeInput) blocks D leafRate rate base swaps,
    RoutedPhaseMove stage run afterCopy j fits body entry D leafRate rate base swaps p blocks →
    p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 49*(p.w+1) ≤ 64*p.cutoff →
    ScalarMoveBlock stage run afterCopy j fits A B place fan a b host code p D leafRate (rate+localRate) base swaps := by
  let owners : Fin 661 ↪ Fin 142081 := ⟨ownerTape stage run.1 run.2,ownerTape_injective ..⟩
  let owner := owners (paidRegister (selectedPhaseIndex afterCopy j).val)
  obtain ⟨C,rev,fwd,basis⟩ := selectedOwnerBasis afterCopy j
  let A := M8.Machine.Segments.description _ rev.good
  let B := M8.Machine.Segments.description _ fwd.good
  let coeff (stages : List (FlatCoordinateSchedule.Op 16)) := 26*(FlatCoordinateCleanSchedule.constant stages*(FlatCoordinateCleanSchedule.tapeCount stages+5))
  obtain ⟨gateStates,gates⟩ := scalarOwnerLinear owners
  let states := max gateStates (max (stateCount (FlatCoordinateCleanSchedule.program A))
    (stateCount (FlatCoordinateCleanSchedule.program B)))
  refine ⟨states,?_⟩
  intro T fits
  let bank := scheduledRecordPorts (Fin.castLEEmb fits)
  obtain ⟨H,place,fan,a,b,shared,sa,sb,off,pre,post,privateBanks⟩ := phaseMoveBanks (bank 24) owner A B
  obtain ⟨ra,rb,pa,pb,ab,privateA,privateB,sameA,sameB⟩ := privateBanks
  let regs := (Fin.castLEEmb fits).trans place
  let layout : WorkerBasisLayout regs := ⟨A,B,ra,rb,fun i => pa ((Fin.castLEEmb fits) i),fun i => pb ((Fin.castLEEmb fits) i),ab⟩
  refine ⟨A,B,H,place,fan,a,b,layout,?_,scalarMoveSeed_layout fits A B place a ra b rb pa pb ab sameA sameB,?_⟩
  · refine ⟨?_,?_,privateA,privateB⟩
    · intro i ne h
      by_cases eq : h = owner.castAdd 2
      · subst h
        rw [← shared]
        exact place.injective.ne (fun eq => ne (congrArg Fin.val eq).symm)
      · exact ((off h eq).1 _).symm
    · intro i hi
      exact ⟨owner.castAdd 2,shared.symm.trans (congrArg place (Fin.ext hi.symm))⟩
  intro P U Q body entry capacity host
  obtain ⟨enough,room⟩ := max_le_iff.mp capacity
  obtain ⟨capA,capB⟩ := max_le_iff.mp room
  let schedule := selectedPhaseSchedule afterCopy
  let prefixGates := schedule.1[j.val].1
  let suffix := if j.val+1 = schedule.1.length then schedule.2 else []
  obtain ⟨allowed,tailAllowed⟩ := selectedPhaseGates afterCopy j
  obtain ⟨g,gr,firstGates⟩ := gates (U := U) enough prefixGates allowed
  obtain ⟨h,hr,lastGates⟩ := gates (U := U) enough suffix tailAllowed
  let enter := embProg a (Empty.elim : Empty → P) (foreign (U := U) (liftQ (FlatCoordinateCleanSchedule.program A) capA))
  let leave := embProg b (Empty.elim : Empty → P) (foreign (U := U) (liftQ (FlatCoordinateCleanSchedule.program B) capB))
  let mid : Pr P H Q prime U := embProg place id ((Prog.call entry).seq (compactOwner (bank 24) (bank 0) (bank 1)))
  refine ⟨(embProg fan Empty.elim g).seq ((enter.seq (mid.seq leave)).seq (embProg fan Empty.elim h)),
    2*gr+(coeff A+16+coeff B)+2*hr,?_⟩
  intro p blocks D leafRate rate base swaps move root rows label band
  unfold ScalarMoveBlock
  intro inst V child price data u S live seed seeded privateFrame
  unfold ScalarMoveSeed at seeded
  dsimp only at seeded
  obtain ⟨old,free,readyA,readyB⟩ := seeded
  have pos : 0 < V := by
    rw [show V = p.cells from p.stageCells]
    exact Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _) (Nat.mul_pos p.idlePositive (by decide))
  obtain ⟨v0,S0,t0,exec0,user0,bill0,live0,frame0⟩ := scalarOnFan fan host g (firstGates pos data) u S live
  have outside {l : Fin H} (ne : l ≠ fan (owner.castAdd 2))
      (rest : ∀ i, i ≠ owner.castAdd 2 → l ≠ fan i) :
      S0.L l = seed.L l ∧ S0.R l = seed.R l := by
    have apart (i) : fan i ≠ l := by
      by_cases hi : i = owner.castAdd 2
      · subst i; exact ne.symm
      · exact (rest i hi).symm
    exact ⟨(frame0 l apart).1.trans (privateFrame l apart).1,(frame0 l apart).2.trans (privateFrame l apart).2⟩
  have keepP (l : Fin T) (ne : l ≠ bank 24) := outside
    (shared ▸ place.injective.ne ne) (fun i hi => (off i hi).1 l)
  have keepA l (ne : l ≠ segmentSource A) := outside
    (sa ▸ a.injective.ne ne) (fun i hi => (off i hi).2.1 l)
  have keepB l (ne : l ≠ segmentSource B) := outside
    (sb ▸ b.injective.ne ne) (fun i hi => (off i hi).2.2 l)
  let start := prefixGates.foldl (scalarOwnerEffect owners) data
  have mem := List.mem_filter.mp (List.getElem_mem (l := Geometry.Moves.phaseEdges.filter positiveMove)
    (selectedPhaseIndex afterCopy j).isLt)
  obtain ⟨size,call⟩ := RoutedBandChild.ownerCall move (Geometry.Moves.phase_checked _ mem.1)
    (Nat.pos_of_ne_zero (bne_iff_ne.mp mem.2)) (phaseChildPositions.choose_spec stage run (selectedPhaseIndex afterCopy j)).1 root rows label band owner place fan shared (fun i ne => (off i ne).1)
  obtain ⟨loaded,y,first,last,effect⟩ := basis p 142081 owners start size
  obtain ⟨v,E,l,runA,userA,billA,liveA,_,frameA⟩ :=
    phaseBasisOwnerPass A a fan owner sa (fun i ne => (off i ne).2.1) host capA start loaded first v0 S0 live0 (by
      intro i ne z
      rw [(keepA i ne).1,(keepA i ne).2]
      exact readyA i ne z)
  have keep i (ne : i ≠ bank 24) : E.L (place i) = seed.L (place i) ∧ E.R (place i) = seed.R (place i) := by
    obtain ⟨l,r⟩ := frameA (place i) (pre i ne)
    exact ⟨l.trans (keepP i ne).1,r.trans (keepP i ne).2⟩
  have record : RecordReady (b := prime) (w := p.w) (W := p.stageWidth) (d := 16) bank
      (prime^(p.w+1)).size p.stageWidth.size (binSyms p.root.width.size p.cutoff) SparseRoleCircuit.encode
      (fun _ => blank) (fun _ => blank) 0 0 loaded (embStk place E) := by
    obtain ⟨x,hx⟩ := old
    apply hx.returnPayload (outBank := bank) (fun i ne => keep _ (bank.injective.ne ne))
    intro h
    have cell := fanPayload liveA owner h
    change _ = readAt blank (E.L (place (bank 24))) (E.R (place (bank 24))) _
    rw [shared]
    simpa only [Function.update_self,List.map_ofFn] using cell.symm
  obtain ⟨q,G,m,runM,billM,userM,liveM,_,_,frameM⟩ := call _ v E liveA ⟨_,record⟩ (by
    intro i hi
    have ne : i ≠ bank 24 := fun eq => by have h := congrArg Fin.val eq; change i.val = 24 at h; omega
    exact ⟨(keep i ne).1.trans (free i hi).1,(keep i ne).2.trans (free i hi).2⟩)
  simp only [Function.update_self,Function.update_idem] at liveM
  obtain ⟨z,F,n,runB,userB,billB,out,_⟩ :=
    phaseBasisOwnerPass B b fan owner sb (fun i ne => (off i ne).2.2) host capB _ y
      (by simpa only [Function.update_self] using last) q G liveM (by
        intro i ne h
        obtain ⟨ha,hp⟩ := post i ne
        obtain ⟨lm,rm⟩ := frameM _ hp
        obtain ⟨la,ra⟩ := frameA _ ha
        rw [lm,rm,la,ra,(keepB i ne).1,(keepB i ne).2]
        exact readyB i ne h)
  have moved : HelperFan fan (moveOwnerEffect owners start (selectedPhaseIndex afterCopy j).val (selectedMoveEdge afterCopy j)) F := by
    simpa only [Function.update_idem,← effect] using out
  obtain ⟨z1,F1,t1,exec1,user1,bill1,result,_⟩ := scalarOnFan fan host h (lastGates pos _) z F moved
  refine ⟨z1,F1,_,exec0.seq ((runA.seq (runM.seq runB)).seq exec1),
    user1.trans (userB.trans (userM.trans (userA.trans user0))),?_,?_⟩
  · intro js nd
    have hA := billA js nd
    have hM := billM js nd
    have hB := billB js nd
    let stock := fun X => tapeCharge cleanupWeight (frameSlots fan) X
    let charge := fun X => tapeCharge cleanupWeight js X
    have inCost := bill0 js nd
    have outCost := bill1 js nd
    change t0+stock S0+charge S0 ≤ charge S+(2*(gr*V)+stock S) at inCost
    change t1+stock F1+charge F1 ≤ charge F+(2*(hr*V)+stock F) at outCost
    change l+stock E+charge E ≤ charge S0+(coeff A*V+156+stock S0) at hA
    change m+stock G+charge G ≤ charge E+(price+rate*p.cells+6+(base+swaps*swapVolumeRate p.w)*V+16*V+23+stock E) at hM
    change n+stock F+charge F ≤ charge G+(coeff B*V+156+stock G) at hB
    change t0+((l+(m+n))+t1)+stock F1+charge F1 ≤ charge S+_
    rw [← p.stageCells] at hM
    change m+stock G+charge G ≤ charge E+(price+rate*V+6+(base+swaps*swapVolumeRate p.w)*V+16*V+23+stock E) at hM
    change _ ≤ charge S+(price+(rate+(2*gr+(coeff A+16+coeff B)+2*hr))*V+(base+swaps*swapVolumeRate p.w)*V+341+stock S)
    simp only [Nat.add_mul,Nat.mul_assoc] at hM inCost outCost ⊢
    omega
  · have facts := selectedPhaseIndex_spec afterCopy j
    dsimp only [selectedMoveOutput]
    rw [← facts.1,← facts.2]
    exact result


/-- Execute the basis conversion and routed transpose on the COPY helper. -/
theorem routedCopyConversion (stage : Fin 9) (run : StageRun) (j : Fin Copy.lifecycles.length) :
    let _ := BinaryRadixEqualShared.supplierNet
    ∃ states : ℕ, ∀ {T : ℕ} (fits : rowSwapBlock.tapes+35 ≤ T),
    ∃ (A B : List (FlatCoordinateSchedule.Op 16)) (H : ℕ) (place : Fin T ↪ Fin H)
      (fan : Fin (142081+2) ↪ Fin H) (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin H)
      (b : Fin (FlatCoordinateCleanSchedule.tapeCount B) ↪ Fin H)
      (layout : WorkerBasisLayout ((Fin.castLEEmb fits).trans place)),
    layout.OwnerTapes fan ∧ (∀ p : CutoffNodeInput, ScalarMoveSeed p fits A B place a b
      (layout.seed p.w p.stageWidth (binSyms p.root.width.size p.cutoff))) ∧
    ∀ {P U : Type} {Q : ℕ} (body : P → Pr P T Q prime U) (entry : P), states ≤ Q →
    let host := embTab place body
    ∃ (code : Pr P H Q prime U) (localRate : ℕ),
    ∀ (p : CutoffNodeInput) blocks D leafRate rate base swaps,
    RoutedBandChild (copyChildPosition (stage,run,j)) (Copy.life0.sourceFrame,0) fits body entry D leafRate rate base swaps p blocks →
    p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 49*(p.w+1) ≤ 64*p.cutoff →
    let V := (prime^(p.w+1))^16*p.stageWidth
    let child := scheduledChild prime p.node (copyChildPosition (stage,run,j))
    let price := cutoffTreeBudget D leafRate p.cutoff (p.depth-(p.path.length+1)) child
    let owner := Fin.last 142080
    let _ : NeZero (prime^(p.w+1)) := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
    ∀ (data : Fin 142081 → Fin V → ZMod 2) u S, HelperFan fan data S →
      ∀ seed, ScalarMoveSeed p fits A B place a b seed →
      (∀ l, (∀ i, fan i ≠ l) → S.L l = seed.L l ∧ S.R l = seed.R l) →
      ∃ z F t y, Exec host code (mk u S) t (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F (t+tapeCharge cleanupWeight (frameSlots fan) F)
          (price+(rate+localRate)*V+(base+swaps*swapVolumeRate p.w)*V+341+
            tapeCharge cleanupWeight (frameSlots fan) S) ∧
        HelperFan fan (Function.update data owner y) F ∧
        ∀ v h, y (copyAddress.symm (AffineFieldProgram.run (selectedWord (p.w+1) (Copy.lifecycles[j.val].sourceFrame,0)) v,h)) =
          data owner (copyAddress.symm (v,h)) := by
  intro inst
  let owner := Fin.last 142080
  obtain ⟨C,rev,fwd,basis⟩ := selectedCopyOwnerBasis _ (List.getElem_mem (l := Copy.lifecycles) j.isLt)
  let A := M8.Machine.Segments.description _ rev.good
  let B := M8.Machine.Segments.description _ fwd.good
  let coeff (stages : List (FlatCoordinateSchedule.Op 16)) := 26*(FlatCoordinateCleanSchedule.constant stages*(FlatCoordinateCleanSchedule.tapeCount stages+5))
  let states := max (stateCount (FlatCoordinateCleanSchedule.program A))
    (stateCount (FlatCoordinateCleanSchedule.program B))
  refine ⟨states,?_⟩
  intro T fits
  let bank := scheduledRecordPorts (Fin.castLEEmb fits)
  obtain ⟨H,place,fan,a,b,shared,sa,sb,off,pre,post,privateBanks⟩ := phaseMoveBanks (bank 24) owner A B
  obtain ⟨ra,rb,pa,pb,ab,privateA,privateB,sameA,sameB⟩ := privateBanks
  let regs := (Fin.castLEEmb fits).trans place
  let layout : WorkerBasisLayout regs := ⟨A,B,ra,rb,fun i => pa ((Fin.castLEEmb fits) i),fun i => pb ((Fin.castLEEmb fits) i),ab⟩
  refine ⟨A,B,H,place,fan,a,b,layout,?_,scalarMoveSeed_layout fits A B place a ra b rb pa pb ab sameA sameB,?_⟩
  · refine ⟨?_,?_,privateA,privateB⟩
    · intro i ne h
      by_cases eq : h = owner.castAdd 2
      · subst h
        rw [← shared]
        exact place.injective.ne (fun eq => ne (congrArg Fin.val eq).symm)
      · exact ((off h eq).1 _).symm
    · intro i hi
      exact ⟨owner.castAdd 2,shared.symm.trans (congrArg place (Fin.ext hi.symm))⟩
  intro P U Q body entry capacity host
  obtain ⟨capA,capB⟩ := max_le_iff.mp capacity
  let enter := embProg a (Empty.elim : Empty → P) (foreign (U := U) (liftQ (FlatCoordinateCleanSchedule.program A) capA))
  let leave := embProg b (Empty.elim : Empty → P) (foreign (U := U) (liftQ (FlatCoordinateCleanSchedule.program B) capB))
  let mid : Pr P H Q prime U := embProg place id ((Prog.call entry).seq (compactOwner (bank 24) (bank 0) (bank 1)))
  refine ⟨enter.seq (mid.seq leave),coeff A+16+coeff B,?_⟩
  intro p blocks D leafRate rate base swaps move root rows label band V child price tmp nz data u S live seed seeded privateFrame
  unfold ScalarMoveSeed at seeded
  dsimp only at seeded
  obtain ⟨old,free,readyA,readyB⟩ := seeded
  have pos : 0 < V := by
    rw [show V = p.cells from p.stageCells]
    exact Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _) (Nat.mul_pos p.idlePositive (by decide))
  have outside {l : Fin H} (ne : l ≠ fan (owner.castAdd 2))
      (rest : ∀ i, i ≠ owner.castAdd 2 → l ≠ fan i) :
      S.L l = seed.L l ∧ S.R l = seed.R l := by
    have apart (i) : fan i ≠ l := by
      by_cases hi : i = owner.castAdd 2
      · subst i; exact ne.symm
      · exact (rest i hi).symm
    exact privateFrame l apart
  have keepP (l : Fin T) (ne : l ≠ bank 24) := outside
    (shared ▸ place.injective.ne ne) (fun i hi => (off i hi).1 l)
  have keepA l (ne : l ≠ segmentSource A) := outside
    (sa ▸ a.injective.ne ne) (fun i hi => (off i hi).2.1 l)
  have keepB l (ne : l ≠ segmentSource B) := outside
    (sb ▸ b.injective.ne ne) (fun i hi => (off i hi).2.2 l)
  let edge := (Copy.life0.sourceFrame,0)
  have checked := retainedCopy_checked.1 edge (copySource_mem Copy.life0 (by simp [Copy.lifecycles]))
  have rank : Geometry.moveRank edge.1 edge.2 = 7 := by
    rw [Geometry.Moves.rank edge checked]
    decide +kernel
  have ownerRun := move.ownerCall checked (rank ▸ (by decide : 0 < 7))
    ((copyChildPosition_rank stage run.1 run.2 j).trans rank.symm) root rows label band owner place fan shared
    (fun i ne => (off i ne).1)
  have dim : Geometry.Dimensions.value Copy.life0.sourceFrame = 7 := by decide +kernel
  dsimp only at ownerRun
  rw [dim,show Geometry.Dimensions.value 0 = 0 from rfl,Nat.min_zero,Nat.max_zero] at ownerRun
  obtain ⟨size,call⟩ := ownerRun
  obtain ⟨loaded,y,first,last,effect⟩ := basis _ _ (Nat.pos_of_mul_pos_left pos) (data owner) size
  obtain ⟨v,E,l,runA,userA,billA,liveA,_,frameA⟩ :=
    phaseBasisOwnerPass A a fan owner sa (fun i ne => (off i ne).2.1) host capA data loaded first u S live (by
      intro i ne z
      rw [(keepA i ne).1,(keepA i ne).2]
      exact readyA i ne z)
  have keep i (ne : i ≠ bank 24) : E.L (place i) = seed.L (place i) ∧ E.R (place i) = seed.R (place i) := by
    obtain ⟨l,r⟩ := frameA (place i) (pre i ne)
    exact ⟨l.trans (keepP i ne).1,r.trans (keepP i ne).2⟩
  have record : RecordReady (b := prime) (w := p.w) (W := p.stageWidth) (d := 16) bank
      (prime^(p.w+1)).size p.stageWidth.size (binSyms p.root.width.size p.cutoff) SparseRoleCircuit.encode
      (fun _ => blank) (fun _ => blank) 0 0 loaded (embStk place E) := by
    obtain ⟨x,hx⟩ := old
    apply hx.returnPayload (outBank := bank) (fun i ne => keep _ (bank.injective.ne ne))
    intro h
    have cell := fanPayload liveA owner h
    change _ = readAt blank (E.L (place (bank 24))) (E.R (place (bank 24))) _
    rw [shared]
    simpa only [Function.update_self,List.map_ofFn] using cell.symm
  obtain ⟨q,G,m,runM,billM,userM,liveM,_,_,frameM⟩ := call _ v E liveA ⟨_,record⟩ (by
    intro i hi
    have ne : i ≠ bank 24 := fun eq => by have h := congrArg Fin.val eq; change i.val = 24 at h; omega
    exact ⟨(keep i ne).1.trans (free i hi).1,(keep i ne).2.trans (free i hi).2⟩)
  simp only [Function.update_self,Function.update_idem] at liveM
  obtain ⟨z,F,n,runB,userB,billB,out,_⟩ :=
    phaseBasisOwnerPass B b fan owner sb (fun i ne => (off i ne).2.2) host capB _ y
      (by simpa only [Function.update_self,dim,show Geometry.Dimensions.value 0 = 0 from rfl,Nat.min_zero,Nat.max_zero] using last) q G liveM (by
        intro i ne h
        obtain ⟨ha,hp⟩ := post i ne
        obtain ⟨lm,rm⟩ := frameM _ hp
        obtain ⟨la,ra⟩ := frameA _ ha
        rw [lm,rm,la,ra,(keepB i ne).1,(keepB i ne).2]
        exact readyB i ne h)
  refine ⟨z,F,_,y,runA.seq (runM.seq runB),userB.trans (userM.trans userA),?_,?_,effect⟩
  · intro js nd
    have hA := billA js nd
    have hM := billM js nd
    have hB := billB js nd
    let stock := fun X => tapeCharge cleanupWeight (frameSlots fan) X
    let charge := fun X => tapeCharge cleanupWeight js X
    change l+stock E+charge E ≤ charge S+(coeff A*V+156+stock S) at hA
    change m+stock G+charge G ≤ charge E+(price+rate*p.cells+6+(base+swaps*swapVolumeRate p.w)*V+16*V+23+stock E) at hM
    change n+stock F+charge F ≤ charge G+(coeff B*V+156+stock G) at hB
    rw [← p.stageCells] at hM
    change m+stock G+charge G ≤ charge E+(price+rate*V+6+(base+swaps*swapVolumeRate p.w)*V+16*V+23+stock E) at hM
    change l+(m+n)+stock F+charge F ≤ charge S+(price+(rate+(coeff A+16+coeff B))*V+(base+swaps*swapVolumeRate p.w)*V+341+stock S)
    simp only [Nat.add_mul] at hM ⊢
    omega
  · simpa only [Function.update_idem] using out

/-- A common state capacity compiles every scalar block of the phase together
with its actual stopped recursive worker. -/
theorem selectedScalarBandMoves {U : Type} (stage : Fin 9) (run : StageRun) (afterCopy : Bool) :
    let J := Fin (selectedPhaseSchedule afterCopy).1.length
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ minimum leafRate : ℝ, ∀ D, minimum ≤ D →
      ∃ (T : ℕ) (fits : rowSwapBlock.tapes+35 ≤ T) (A B : J → List (FlatCoordinateSchedule.Op 16))
        (H : J → ℕ) (place : ∀ j, Fin T ↪ Fin (H j)) (fan : ∀ j, Fin (142081+2) ↪ Fin (H j))
        (a : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (A j)) ↪ Fin (H j))
        (b : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (B j)) ↪ Fin (H j))
        (P : J → Type) (host : ∀ j, P j → Pr (P j) (H j) Q prime U)
        (code : ∀ j, Pr (P j) (H j) Q prime U) (rate base swaps : J → ℕ)
        (layout : ∀ j, WorkerBasisLayout ((Fin.castLEEmb fits).trans (place j))),
      (∀ j, (layout j).OwnerTapes (fan j)) ∧ (∀ (p : CutoffNodeInput) j, ScalarMoveSeed p fits (A j) (B j)
        (place j) (a j) (b j) ((layout j).seed p.w p.stageWidth (binSyms p.root.width.size p.cutoff))) ∧
      ∀ (p : CutoffNodeInput) blocks (j : J), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
        p.root.beforeH = blocks*prime^(64*p.root.width) → 49*(p.w+1) ≤ 64*p.cutoff →
        ScalarMoveBlock stage run afterCopy j fits (A j) (B j) (place j) (fan j) (a j) (b j)
          (host j) (code j) p D leafRate (rate j) (base j) (swaps j) := by
  intro J
  classical
  obtain ⟨core,compile⟩ := selectedRoutedBandMoves (U := U) stage run afterCopy
  choose need layout using fun j : J => scalarRoutedMove stage run afterCopy j
  refine ⟨max core (Finset.univ.sup need),?_⟩
  intro Q room
  obtain ⟨minimum,leaf,build⟩ := compile ((le_max_left ..).trans room)
  refine ⟨minimum,leaf,?_⟩
  intro D large
  obtain ⟨T,fits,P,table,rate,base,swaps,worker⟩ := build D large
  choose A B H place fan a b seedLayout owned initialized install using fun j => layout j fits
  have enough (j : J) : need j ≤ Q :=
    (Finset.le_sup (s := Finset.univ) (f := need) (Finset.mem_univ j)).trans ((le_max_right ..).trans room)
  choose code localRate block using fun j => install j (table j) none (enough j)
  exact ⟨T,fits,A,B,H,place,fan,a,b,fun j => Option (P j),fun j => embTab (place j) (table j),
    code,fun j => rate+localRate j,base,swaps,seedLayout,owned,(fun p j => initialized j p),fun p blocks j =>
      block j p blocks D leaf rate (base j) (swaps j) (worker p blocks j)⟩

/-- Execute the selected scalar blocks in phase order. Distinct private
windows allow every seed to be installed before the shared owners are used. -/
theorem selectedBandPhase {U : Type} (stage : Fin 9) (run : StageRun) (afterCopy : Bool) :
    let J := Fin (selectedPhaseSchedule afterCopy).1.length
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ minimum leafRate : ℝ, ∀ D, minimum ≤ D →
      ∃ (N : ℕ) (fan : Fin (142081+2) ↪ Fin N) (R : Type) (host : R → Pr R N Q prime U)
        (code : Pr R N Q prime U) (setup : Pr Empty (N+7) Q prime U) (rate base swaps : J → ℕ),
      ∀ (p : CutoffNodeInput) blocks, p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
        p.root.beforeH = blocks*prime^(64*p.root.width) → 49*(p.w+1) ≤ 64*p.cutoff →
      ∀ shared : Stacks (142081+2) prime, ∃ prepared : Stacks N prime, embStk fan prepared = shared ∧
      PhaseSeedExec setup fan (selectedPhaseSchedule afterCopy).1.length p prepared ∧
      let V := (prime^(p.w+1))^16*p.stageWidth
      let bill := fun j : J =>
        let child := scheduledChild prime p.node (phaseChildPositions.choose (stage,run,selectedPhaseIndex afterCopy j))
        cutoffTreeBudget D leafRate p.cutoff (p.depth-(p.path.length+1)) child+
          rate j*V+(base j+swaps j*swapVolumeRate p.w)*V+341
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan fan x S →
        (∀ l, (∀ i, fan i ≠ l) → S.L l = prepared.L l ∧ S.R l = prepared.R l) →
        ∃ z F t, Exec host code (mk u S) t (mk z F) ∧ z.user = u.user ∧
          CleanupBound S F (t+tapeCharge cleanupWeight (frameSlots fan) F)
            ((List.ofFn bill).sum+1+tapeCharge cleanupWeight (frameSlots fan) S) ∧
          HelperFan fan (invocationPhaseOutput (w := p.w+1) (W := p.stageWidth) stage run afterCopy x) F := by
  intro J
  classical
  obtain ⟨states,compile⟩ := selectedScalarBandMoves (U := U) stage run afterCopy
  refine ⟨states,?_⟩
  intro Q enough
  obtain ⟨minimum,leaf,build⟩ := compile enough
  refine ⟨minimum,leaf,?_⟩
  intro D large
  obtain ⟨T,fits,A,B,H,place,owners,a,b,P,body,code,rate,base,swaps,layout,owned,valid,block⟩ := build D large
  obtain ⟨N,fan,bank,atOwner,cover,prepare,apart⟩ := copyWindowBanks H owners
  let host := fun g : (j : J) × P j => embProg (bank g.1) (Sigma.mk g.1) (body g.1 g.2)
  let placed := fun j => embProg (bank j) (Sigma.mk j) (code j)
  obtain ⟨setup,load⟩ := allocatedPhaseSeed (Q := Q) (U := U) H (fun j => (Fin.castLEEmb fits).trans (place j))
    layout owners owned fan bank cover apart
  refine ⟨N,fan,_,host,(List.finRange _).foldr (fun j tail => (placed j).seq tail) (.act .done),
    setup,rate,base,swaps,?_⟩
  intro p blocks root rows label band shared
  let seed := fun j => (layout j).seed p.w p.stageWidth (binSyms p.root.width.size p.cutoff)
  obtain ⟨prepared,view,initial⟩ := prepare shared seed
  refine ⟨prepared,view,load p prepared initial,?_⟩
  intro V bill x u S ready fresh
  let saved := fun j (E : Stacks N prime) => ∀ l, (∀ h, owners j h ≠ l) →
    E.L (bank j l) = (seed j).L l ∧ E.R (bank j l) = (seed j).R l
  let stock := fun E : Stacks N prime => tapeCharge cleanupWeight (frameSlots fan) E
  let X := Fin 142081 → Fin V → ZMod 2
  let step := fun j (x : X) => selectedMoveOutput (w := p.w+1) (W := p.stageWidth) stage run afterCopy j x
  let trace := fun (ls : List J) (x y : X) =>
    ls.foldr (fun j tail a => ∃ z, z = step j a ∧ tail z) (fun a => a = y) x
  have project j (E : Stacks N prime) : embStk (owners j) (embStk (bank j) E) = embStk fan E := by
    simp only [embStk,Function.comp_def,atOwner]
  have charge j (E : Stacks N prime) : tapeCharge cleanupWeight (frameSlots (owners j)) (embStk (bank j) E) = stock E := by
    simp [stock,tapeCharge,frameSlots,List.map_reverse,Function.comp_def,embStk,atOwner]
  obtain ⟨z,F,t,y,exec,paid,user,done,effect⟩ := scheduledWindows_exec true host (fun j x y => y = step j x)
    trace (fun _ => rfl) (fun _ _ _ y _ e h => ⟨y,e,h⟩) (HelperFan fan) saved bill placed stock (fun j => by
      intro data v E live privateSeed
      obtain ⟨q,G,m,localRun,same,bound,out⟩ := block p blocks j root rows label band data
        (embDn (bank j) v) (embStk (bank j) E) (by simpa only [HelperFan,project] using live)
        (seed j) (valid p j) privateSeed
      obtain ⟨z,F,run,_,user,projection,off⟩ := exec_emb (body' := host) (ι := Sigma.mk j)
        (bank j).injective (fun _ => rfl) localRun v rfl E rfl
      rw [← projection] at bound out
      rw [charge,charge] at bound
      refine ⟨z,F,m,step j data,run,CleanupBound.place (bank j) off bound,user.trans same,?_,rfl,?_⟩
      · simpa only [HelperFan,project] using out
      · intro i ne keep l h
        obtain ⟨left,right⟩ := off (bank i l) ((apart i l h).2 j ne.symm)
        exact ⟨left.trans (keep l h).1,right.trans (keep l h).2⟩)
    (List.finRange _) (List.nodup_finRange _) x u S ready (fun j _ l h => by
      obtain ⟨left,right⟩ := fresh _ (apart j l h).1
      exact ⟨left.trans (initial j l h).1,right.trans (initial j l h).2⟩)
  have eq := (invocationPhaseOutput_fold (w := p.w+1) (W := p.stageWidth) stage run afterCopy x (fun a => a = y)).mp
    (by simpa only [InvocationPhaseTrace] using effect)
  refine ⟨z,F,t,exec,user,?_,eq ▸ done⟩
  rw [List.ofFn_eq_map]
  exact paid

end IntegerMultBounds.MathlibTM2.M6.BitNode
