module

public import IntegerMultBounds.MathlibTM2.M6.BitCopyPayloadBank
public import IntegerMultBounds.MathlibTM2.M6.BitMoveOwnerSequence
import IntegerMultBounds.MathlibTM2.M6.BitSweepChildWidth

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

/-- A live MOVE paired with the physical phase edge whose child it executes. -/
structure PhaseBandMove (p : CutoffNodeInput) (stage : Fin 9) (phase : StageRun)
    (eligible : Fin nodeChildren5.length → Prop := childInFirstBand p) where
  edge : MoveIndex
  move : BandMoveAt p eligible
  position : move.index = phaseChildPositions.choose (stage,phase,edge)

/-- An ordered selection of live phase edges determines the
physical owner sequence without supplying any child execution witnesses. -/
theorem phaseBandMoves (p : CutoffNodeInput) (blocks : ℕ) (positive : p.root.Positive)
    (rows : 142080^(p.depth+1) ∣ p.root.rows)
    (label : p.root.beforeH = blocks*prime^(64*p.root.width))
    (stage : Fin 9) (phase : StageRun) {k : ℕ} (edges : Fin k ↪ MoveIndex)
    (active : ∀ j, p.cutoff < (scheduledChild prime p.node (phaseChildPositions.choose (stage,phase,edges j))).width)
    {eligible : Fin nodeChildren5.length → Prop}
    (allowed : ∀ j, eligible (phaseChildPositions.choose (stage,phase,edges j))) :
    ∃ steps : List (PhaseBandMove p stage phase eligible), steps.map PhaseBandMove.edge = List.ofFn edges.toFun ∧
      (steps.map (fun op => op.move.index)).Nodup := by
  choose op position using fun j => BandMoveAt.atIndex (eligible := eligible) p blocks positive rows label _ (active j) (allowed j)
  let atEdge (j : Fin k) : PhaseBandMove p stage phase eligible := ⟨edges j,op j,position j⟩
  refine ⟨List.ofFn atEdge,by simp [List.map_ofFn,atEdge,Function.comp_def],?_⟩
  rw [List.map_ofFn,List.nodup_ofFn]
  intro i j eq
  change (op i).index = (op j).index at eq
  rw [position,position] at eq
  exact edges.injective (congrArg (fun v => v.2.2) (phaseChildPositions.choose.injective eq))

/-- The MOVE directory on either side of COPY is fixed before reading the parent.
Its descriptor witnesses follow the literal order and charge distinct children. -/
theorem selectedPhaseMoves (p : CutoffNodeInput) (blocks : ℕ) (positive : p.root.Positive)
    (rows : 142080^(p.depth+1) ∣ p.root.rows) (label : p.root.beforeH = blocks*prime^(64*p.root.width))
    (stage : Fin 9) (phase : StageRun) (afterCopy : Bool) (eligible : Fin nodeChildren5.length → Prop) :
    let edges := selectedPhaseIndex afterCopy
    let child := fun j => phaseChildPositions.choose (stage,phase,edges j)
    (∀ j, p.cutoff < (scheduledChild prime p.node (child j)).width) → (∀ j, eligible (child j)) →
    ∃ steps : List (PhaseBandMove p stage phase eligible), steps.map PhaseBandMove.edge = List.ofFn edges ∧
      (steps.map (fun op => op.move.index)).Nodup := by
  intro edges child active allowed
  have unique : Function.Injective edges := by
    intro i j eq
    have hi := (selectedPhaseIndex_spec afterCopy i).1
    have hj := (selectedPhaseIndex_spec afterCopy j).1
    exact Fin.ext (Nat.add_left_cancel (hi.symm.trans ((congrArg Fin.val eq).trans hj)))
  exact phaseBandMoves p blocks positive rows label stage phase ⟨edges,unique⟩ active allowed

open Certificates.PR589 in
/-- Install the forward and reverse field permutations for a selected MOVE.
The resulting worker returns the interval transpose consumed by the second basis pass. -/
theorem selectedMovePayloadBank [M8.Machine.Net] {P U : Type} {T Q : ℕ}
    (body : P → Pr P T Q prime U) (worker : Pr P T Q prime U) (slot : Fin T)
    (capacity : rowSwapBlock.states ≤ Q) (afterCopy : Bool) (j : Fin (selectedPhaseSchedule afterCopy).1.length) :
    let edge := selectedMoveEdge afterCopy j
    let a := Geometry.Dimensions.value edge.1
    let b := Geometry.Dimensions.value edge.2
    ∃ (fits : max a b ≤ 8) (code : Pr P (rowSwapBlock.tapes+35+T) Q prime U) (setup swaps rate : ℕ),
      ∀ (p : CutoffNodeInput) stage phase {eligible} (op : BandMoveAt p eligible),
      op.index = phaseChildPositions.choose (stage,phase,selectedPhaseIndex afterCopy j) →
      PackedIntervalRun body worker slot code setup swaps rate (min a b) (max a b) (min_le_max) fits p op := by
  intro edge a b
  have mem := List.mem_filter.mp (List.getElem_mem (l := Geometry.Moves.phaseEdges.filter positiveMove)
    (selectedPhaseIndex afterCopy j).isLt)
  have checked := Geometry.Moves.phase_checked edge mem.1
  have bounds := phaseInterval_bounds checked (Nat.pos_of_ne_zero (bne_iff_ne.mp mem.2))
  obtain ⟨code,setup,swaps,rate,run⟩ := intervalPayloadBank body worker slot capacity (min a b) (max a b) min_le_max bounds.2
  refine ⟨bounds.2,code,setup,swaps,rate,?_⟩
  intro p stage phase eligible op position
  apply run p op
  let lane := phaseIntervalChild (min a b) (max a b) (p.w+1) p.stageWidth
  change op.child.node.width = lane.width
  rw [op.node,position]
  change nodeChildren5[_]*(p.node.width/64) = lane.width
  rw [(phaseChildPositions.choose_spec stage phase (selectedPhaseIndex afterCopy j)).1,p.width,
    Nat.mul_div_cancel_left _ (by decide : 0 < 64)]
  exact (phaseIntervalChild_width checked _ _).symm

/-- In this parent-width range every positive phase edge is live and in
the first band. COPY has rank seven, so all nine COPY descriptors are also
available at their actual schedule positions. -/
theorem phaseBandChildren (p : CutoffNodeInput) (blocks : ℕ) (positive : p.root.Positive)
    (rows : 142080^(p.depth+1) ∣ p.root.rows)
    (label : p.root.beforeH = blocks*prime^(64*p.root.width))
    (stage : Fin 9) (phase : StageRun) (live : p.cutoff < p.w+1)
    (band : 49*(7*(p.w+1)) ≤ 4096*p.cutoff) :
    (∃ steps : List (PhaseBandMove p stage phase), steps.map PhaseBandMove.edge = List.finRange _ ∧
      (steps.map (fun op => op.move.index)).Nodup) ∧
    ∀ j : CopyIndex, ∃ op : BandMoveAt p, op.index = copyChildPosition (stage,phase,j) ∧
      op.child.node.width = 7*(p.w+1) := by
  have width (i : Fin nodeChildren5.length) : (scheduledChild prime p.node i).width =
      nodeChildren5[i.val]*(p.w+1) := by
    change nodeChildren5[i.val]*(p.node.width/64) = _
    rw [p.width,Nat.mul_div_cancel_left _ (by decide : 0 < 64)]
  have active i : p.cutoff < (scheduledChild prime p.node i).width := by
    rw [width]
    exact live.trans_le (Nat.le_mul_of_pos_left _ (nodeChildren5_bounds i).1)
  have fits (i : Fin nodeChildren5.length) (rank : nodeChildren5[i.val] ≤ 7) : 49*(nodeChildren5[i.val]*(p.w+1)) ≤ 4096*p.cutoff :=
    (Nat.mul_le_mul_left 49 (Nat.mul_le_mul_right _ rank)).trans band
  constructor
  · obtain ⟨steps,order,unique⟩ := phaseBandMoves (eligible := childInFirstBand p) p blocks positive rows label stage phase
      (Function.Embedding.refl MoveIndex) (fun _ => active _) (fun j => fits _ (phaseChildRank_le stage phase j))
    exact ⟨steps,order.trans (by rw [List.ofFn_eq_map]; exact List.map_id _),unique⟩
  · intro j
    have rank := copyChildPosition_rank stage phase.1 phase.2 j
    obtain ⟨op,position⟩ := BandMoveAt.atIndex (eligible := childInFirstBand p) p blocks positive rows label _ (active _) (fits _ rank.le)
    exact ⟨op,position,by rw [op.node,position,width,rank]⟩

theorem installedOwnerMoves {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    (unique : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer).Nodup)
    (sourceOff : source ∉ parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type) (D R : ℝ),
    let caller := Fin.castAddEmb N (n := T)
    let regs := registers.trans caller
    let fields := caller ∘ directory
    let count := counters.trans caller
    let bank := split.trans caller
    let payload := caller source
    let tmp := caller temp
    let buf := caller buffer
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    let reset := parentMoveReset r fields cut count tmp buf
    let place := Fin.castAddEmb 10 (n := T+N)
    let Label := Option (P ⊕ K)
    let Prog := Pr Label (T+N) Q prime U
    (∀ j k, fields j ≠ r k) → (∀ k, count 2 ≠ regs k) → (∀ j, fields j ≠ count 2) →
    (∀ j k, bank j ≠ regs k) → (∀ j, bank j ≠ count 2) →
    (∀ j, bank j ≠ tmp) → (∀ j, bank j ≠ buf) → tmp ≠ buf →
    (∀ k, tmp ≠ regs k ∧ buf ≠ regs k) → tmp ≠ count 2 → buf ≠ count 2 →
    (∀ j, payload ≠ bank j) → payload ≠ count 2 → (∀ k, payload ≠ regs k) →
    [payload,tmp,count 0].Nodup → [payload,tmp,bank (Fin.succ 0)].Nodup →
    (let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) →
    ∀ (wide : Prog) (workers : K → Prog), ∃ (dst : Fin (142081+2) ↪ Fin (T+N)) (host : Label → Prog) (code : Fin nodeChildren5.length → Pr Label ((T+N)+10) Q prime U),
    (∀ k, host (some (.inr k)) = workers k) ∧
    HeaderRowClosure host none wide (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
      dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))
      blocks D R ∧
    ∀ (p : CutoffNodeInput),
      p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      ∀ eligible : Fin nodeChildren5.length → Prop,
      (∀ i, eligible i → 4096*p.cutoff < 49*(nodeChildren5[i.val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
          D R p i) →
      ∀ (stage : Fin 9) (phase : StageRun) (edges : List MoveIndex) (steps : List (PhaseBandMove p stage phase eligible)) stock,
      steps.map PhaseBandMove.edge = edges → 1192*p.cells+4 ≤ stock →
      let H := (T+N)+10
      let select := fun edge : MoveIndex => ownerTape stage phase.1 phase.2 (paidRegister edge.val)
      let worker := fun j => embProg place id (host j)
      let ports := fun j : Fin 142081 => Record.payloadBank j (place payload)
      let table := fun label : Fin 142081 × Label => embProg (ports label.1) (Prod.mk label.1) (worker label.2)
      let program := fun edge => embProg (ports (select edge)) (Prod.mk (select edge))
        (code (phaseChildPositions.choose (stage,phase,edge)))
      let edgePrice := fun edge : MoveIndex => cutoffTreeBudget D R p.cutoff
            (p.depth-(p.path.length+1)) (scheduledChild prime p.node (phaseChildPositions.choose (stage,phase,edge)))+2000001100*p.cells+
            3*stock+4*(N+intervalSplitTapes+1)+2
      let ready := fun S : Stacks H prime =>
        MoveControls p r fields cut count tmp buf (embStk place S) ∧
        (∀ j, S.L (place (bank j)) = [] ∧ S.R (place (bank j)) = []) ∧
        (∀ j : Fin N, S.L (place (j.natAdd T)) = [] ∧ S.R (place (j.natAdd T)) = []) ∧
        ∀ j : Fin 10, S.L (j.natAdd (T+N)) = [] ∧ S.R (j.natAdd (T+N)) = []
      ∀ (data : Fin 142081 → Fin p.cells → ZMod 2) u S,
        (∀ j, RecordPayload (j.castAdd H) (fun _ => blank) 0 (data j) S) →
        (∀ j : Fin 142081, cleanupWeight (S.L (j.castAdd H)) (S.R (j.castAdd H)) ≤ stock) →
        ready (embStk (Fin.natAddEmb 142081) S) →
        let result := steps.foldl (fun x op => Function.update x (select op.edge) (op.move.apply (x (select op.edge)))) data
        ∃ z F n, Exec table (edges.foldr (fun edge tail => (program edge).seq tail) (.act .done)) (mk u S) n (mk z F) ∧
          z.user = u.user ∧ CleanupBound S F n ((edges.map edgePrice).sum+1) ∧
          (∀ j, RecordPayload (j.castAdd H) (fun _ => blank) 0 (result j) F) ∧
          (∀ j : Fin 142081, cleanupWeight (F.L (j.castAdd H)) (F.R (j.castAdd H)) ≤ stock) ∧
          ready (embStk (Fin.natAddEmb 142081) F) := by
  obtain ⟨q,build⟩ := installedRestoredMove (U := U) (K := K) blocks registers directory counters split source temp buffer unique sourceOff
  refine ⟨q,?_⟩
  intro Q room
  obtain ⟨N,P,D,R,install⟩ := build room
  refine ⟨N,P,D,R,?_⟩
  intro caller regs fields count bank payload tmp buf r cut reset place Label Prog fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity wide workers
  obtain ⟨dst,host,code,labels,closure,run⟩ := install fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity wide workers
  refine ⟨dst,host,code,labels,closure,?_⟩
  intro p pos rows label off eligible children stage phase edges steps stock order fits H select worker ports table program edgePrice ready
  let price := fun op : PhaseBandMove p stage phase eligible => edgePrice op.edge
  have resetMap : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory
      (registers 38) counters temp buffer).map caller = reset := by
    simp only [reset,parentMoveReset,parentMoveScratch,List.map_append,List.map_ofFn,List.map_cons,List.map_nil]
    rfl
  have miss (j) (h : j ∈ reset) : j ≠ payload := by
    rintro rfl
    rw [← resetMap] at h
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp h
    exact sourceOff (caller.injective eq ▸ hk)
  have separate {a b : ℕ} (i : Fin a) (j : Fin b) : j.natAdd a ≠ i.castAdd b := by
    intro eq
    have h := congrArg Fin.val eq
    change a+j.val = i.val at h
    omega
  have transfer {S F : Stacks H prime} (same : ∀ j, j ≠ place payload → S.L j = F.L j ∧ S.R j = F.R j)
      (h : ready S) : ready F := by
    refine ⟨h.1.restore (fun j hj => ?_),?_,?_,?_⟩
    · obtain ⟨l,r⟩ := same _ (place.injective.ne (miss _ hj))
      exact ⟨l.symm,r.symm⟩
    · intro j
      obtain ⟨l,r⟩ := same _ (place.injective.ne (payloadBank j).symm)
      exact ⟨l.symm.trans (h.2.1 j).1,r.symm.trans (h.2.1 j).2⟩
    · intro j
      obtain ⟨l,r⟩ := same _ (place.injective.ne (separate source j))
      exact ⟨l.symm.trans (h.2.2.1 j).1,r.symm.trans (h.2.2.1 j).2⟩
    · intro j
      obtain ⟨l,r⟩ := same _ (separate payload j)
      exact ⟨l.symm.trans (h.2.2.2 j).1,r.symm.trans (h.2.2.2 j).2⟩
  have routed := moveOwnerSequence worker (place payload) code stage phase PhaseBandMove.edge steps
    (fun op => op.move.apply) price stock ready transfer
  have indexEq : ∀ op : PhaseBandMove p stage phase eligible, phaseChildPositions.choose (stage,phase,op.edge) = op.move.index :=
    fun op => op.position.symm
  subst edges
  have charge (ls : List (PhaseBandMove p stage phase eligible)) :
      (ls.map PhaseBandMove.edge).map edgePrice = ls.map price := by
    induction ls with
    | nil => rfl
    | cons op tail ih => exact congrArg (List.cons (price op)) ih
  simp only [List.foldr_map,charge]
  apply routed
  intro op _ x u S data size h
  rw [indexEq op]
  let o := op.move
  obtain ⟨z,F,n,exec,user,cost,out,weight,ctrl,bankFree,suffix,archive⟩ := run o.index p o.child o.node pos rows label
    o.root o.depth o.path o.cutoff o.active (fun above => by
      simpa only [o.cutoff,o.depth,o.path,List.length_append,List.length_singleton,o.node] using
        children o.index o.band above o.child o.node o.root o.depth o.path o.cutoff o.active) x u S h.1 h.2.2.2 data (fun j => (h.2.1 j).1)
    (fun j => (h.2.1 j).2) off h.2.2.1
  refine ⟨z,F,n,exec,user,?_,o.castOutput _ _ _ out,weight.trans fits,ctrl,bankFree,suffix,archive⟩
  intro js nd
  apply (cost js nd).trans
  apply Nat.add_le_add_left
  dsimp only [price,edgePrice,o,embStk,Function.comp_apply,place,payload,caller] at size ⊢
  rw [indexEq op]
  omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
