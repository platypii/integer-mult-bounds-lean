module

public import IntegerMultBounds.MathlibTM2.M6.BitCopyPayloadBank
public import IntegerMultBounds.MathlibTM2.M6.BitCopyBasisInterval

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

local notation "B" => rowSwapBlock.tapes+35

/-- The physical interval and directory position of a COPY or MOVE occurrence. -/
structure BasisOccurrence where
  edge : ℕ × ℕ
  lo : ℕ
  hi : ℕ
  ordered : lo ≤ hi
  fits : hi ≤ 8
  profile : IntervalBasisAction edge lo hi
  child : Fin 9 → StageRun → Fin nodeChildren5.length
  owner : Fin 9 → StageRun → Fin 142081
  rank : ∀ stage phase, nodeChildren5[(child stage phase).val] = hi-lo

noncomputable def basisOccurrence : CopyIndex ⊕ MoveIndex → BasisOccurrence
  | .inl j =>
    let life := Copy.lifecycles[j.val]
    ⟨(life.sourceFrame,0),0,7,by decide,by decide,selectedCopyOwnerBasis life (List.getElem_mem ..),
      fun stage phase => copyChildPosition (stage,phase,j),fun _ _ => Fin.last 142080,
      fun stage phase => copyChildPosition_rank stage phase.1 phase.2 j⟩
  | .inr j => by
    let edge := (Geometry.Moves.phaseEdges.filter positiveMove)[j.val]
    let a := Geometry.Dimensions.value edge.1
    let b := Geometry.Dimensions.value edge.2
    have mem := List.mem_filter.mp (List.getElem_mem (l := Geometry.Moves.phaseEdges.filter positiveMove) j.isLt)
    have checked := Geometry.Moves.phase_checked edge mem.1
    have bounds := phaseInterval_bounds checked (Nat.pos_of_ne_zero (bne_iff_ne.mp mem.2))
    refine ⟨edge,min a b,max a b,min_le_max,bounds.2,intervalBasisAction edge checked _ _ min_le_max bounds.2 rfl rfl,
      fun stage phase => phaseChildPositions.choose (stage,phase,j),
      fun stage phase => ownerTape stage phase.1 phase.2 (paidRegister j.val),?_⟩
    intro stage phase
    have rank := (phaseChildPositions.choose_spec stage phase j).1
    have filterEq : (fun p : ℕ × ℕ => Geometry.moveRank p.1 p.2 != 0) = positiveMove := rfl
    simp only [filterEq] at rank
    apply rank.trans
    exact (show Geometry.moveRank edge.1 edge.2 = max a b-min a b by
      simpa only [phaseIntervalChild,Nat.mul_one] using (phaseIntervalChild_width checked 1 1).symm)

/-- Basis conversions available on a fixed recursive dispatcher at prices D and R. -/
def BasisIntervalsOn {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U) : Prop :=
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
    let place := Fin.castAddEmb 10 (n := T+N)
    let Label := Option (P ⊕ K)
    let H := (T+N)+10
    let worker := fun j => embProg place id (host j)
    let ports := Fin.castAddEmb H (n := B)
    let owner := (scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24
    let share := Record.payloadBank owner (place payload)
    let table := fun j => embProg share id (worker j)
    ∀ stage phase (j : CopyIndex ⊕ MoveIndex),
    let spec := basisOccurrence j
    let src := (scheduledRecordPorts ports) 24
    ∃ (A B' : List (FlatCoordinateSchedule.Op 16)) (L : ℕ) (embed : Fin (B+H) ↪ Fin L)
      (fan : Fin (142081+2) ↪ Fin L) (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin L)
      (b : Fin (FlatCoordinateCleanSchedule.tapeCount B') ↪ Fin L),
    let helper := spec.owner stage phase
    embed src = fan (helper.castAdd 2) ∧
    (∀ k, k ≠ src → ∀ j, fan j ≠ embed k) ∧
    (∀ k, k ≠ segmentSource A → ∀ j, fan j ≠ a k) ∧
    (∀ k, k ≠ segmentSource B' → ∀ j, fan j ≠ b k) ∧ CopyBasisSeedLayout embed fan A B' a b ∧ (
    ∃ (code : Pr Label L Q prime U) (setup swaps rate basisRate : ℕ),
    ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      let i := spec.child stage phase
      p.cutoff < (scheduledChild prime p.node i).width →
      (4096*p.cutoff < 49*((spec.hi-spec.lo)*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
          D R p i) →
      let valid := fun S : Stacks H prime =>
        MoveControls p r fields cut count tmp buf (embStk place S) ∧
        (∀ j, S.L (place (bank j)) = [] ∧ S.R (place (bank j)) = []) ∧
        (∀ j : Fin N, S.L (place (j.natAdd T)) = [] ∧ S.R (place (j.natAdd T)) = []) ∧
        ∀ j : Fin 10, S.L (j.natAdd (T+N)) = [] ∧ S.R (j.natAdd (T+N)) = []
      let W := p.stageWidth
      let M := prime^(p.w+1)
      let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
      let ready := fun record dest q => RecordReady (b := prime) (w := p.w) (W := W) (d := 16)
        (scheduledRecordPorts ports) M.size W.size record SparseRoleCircuit.encode (fun _ => blank) dest 0 q
      let clean := fun S : Stacks (B+H) prime => ∀ k : Fin B, 35 ≤ k.val → S.L (ports k) = [] ∧ S.R (ports k) = []
      let price := cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node i)+
        2000001100*p.cells+4*(N+intervalSplitTapes+1)+2
      let V := M^16*W
      let work := fun stages (ports : Fin (FlatCoordinateCleanSchedule.tapeCount stages) ↪ Fin L)
        (S : Stacks L prime) => ∀ i, i ≠ segmentSource stages → ∀ h,
          (phaseBasisTapes stages (fun _ => 0 : Fin V → ZMod 2)).tape i h =
            readAt blank (S.L (ports i)) (S.R (ports i))
              (h-(phaseBasisTapes stages (fun _ => 0 : Fin V → ZMod 2)).head i)
      ∀ record dest q initial (x : Fin 142081 → Fin V → ZMod 2) u (S : Stacks L prime) (seed : Stacks (B+H) prime),
        (∀ k, k ≠ src → S.L (embed k) = seed.L k ∧ S.R (embed k) = seed.R k) →
        ready record dest q initial seed → clean seed → valid (embStk share seed) →
        HelperFan fan x S → work A a S → work B' b S →
        ∃ z F n, ∃ y : Fin V → ZMod 2, Exec (fun j => embProg embed id (table j)) code (mk u S) n (mk z F) ∧
          z.user = u.user ∧ CleanupBound S F n (price+rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)+
            3*cleanupWeight (S.L (embed src)) (S.R (embed src))+basisRate*V+390) ∧
          HelperFan fan (Function.update x helper y) F ∧
          ∀ s h, y (copyAddress.symm (AffineFieldProgram.run (selectedWord (p.w+1) spec.edge) s,h)) =
            x helper (copyAddress.symm (s,h)))

/-- Compile all COPY and MOVE basis conversions on one dispatcher. Each occurrence selects
its owner and its recursive child from the same stage directory. -/
theorem installedBasisInterval {U K : Type} {T : ℕ} (blocks : ℕ)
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
    rowSwapBlock.states ≤ Q →
    ∀ (wide : Prog) (workers : K → Prog), ∃ (dst : Fin (142081+2) ↪ Fin (T+N)) (host : Label → Prog),
    (∀ k, host (some (.inr k)) = workers k) ∧
    HeaderRowClosure host none wide (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
      dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))
      blocks D R ∧
    BasisIntervalsOn blocks registers directory counters split source temp buffer D R dst host := by
  obtain ⟨q,build⟩ := installedRestoredMove (U := U) (K := K) blocks registers directory counters split source temp buffer unique sourceOff
  classical
  let J := CopyIndex ⊕ MoveIndex
  choose A B' basis using fun j : J => placedBasisInterval _ _ _ (basisOccurrence j).ordered
    (basisOccurrence j).fits (basisOccurrence j).profile
  let need := fun j : J => max (stateCount (FlatCoordinateCleanSchedule.program (A j)))
    (stateCount (FlatCoordinateCleanSchedule.program (B' j)))
  refine ⟨max q (Finset.univ.sup need),?_⟩
  intro Q enough
  obtain ⟨room,allFit⟩ := max_le_iff.mp enough
  obtain ⟨N,P,D,R,install⟩ := build room
  refine ⟨N,P,D,R,?_⟩
  intro caller regs fields count bank payload tmp buf r cut place Label Prog fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity swapCapacity wide workers
  obtain ⟨dst,host,code,labels,closure,run⟩ := install fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity wide workers
  refine ⟨dst,host,labels,closure,?_⟩
  unfold BasisIntervalsOn
  intro _caller _regs _fields _count _bank _payload _tmp _buf _r _cut _place _Label
  intro H worker ports owner share table stage phase j spec src
  let i := spec.child stage phase
  obtain ⟨program,setup,swaps,rate,compile⟩ := intervalPayloadBank worker (code i) (place payload) swapCapacity spec.lo spec.hi spec.ordered spec.fits
  obtain ⟨L,embed,fan,a,b,shared,privateBank,privateA,privateB,seeds,wrap⟩ := basis j src (spec.owner stage phase)
  refine ⟨A j,B' j,L,embed,fan,a,b,shared,privateBank,privateA,privateB,seeds,?_⟩
  have fits : need j ≤ Q := (Finset.le_sup (f := need) (Finset.mem_univ j)).trans allFit
  obtain ⟨qa,qb⟩ := max_le_iff.mp fits
  obtain ⟨code,basisRate,convert⟩ := wrap table program qa qb
  refine ⟨code,setup,swaps,rate,basisRate,?_⟩
  intro p pos rows label off index active recurse valid W M inst ready clean price V work record dest q initial x u S seed seedFrame stored free privateReady live pre post
  let lane := phaseIntervalChild spec.lo spec.hi (p.w+1) W
  let size := phaseIntervalChild_volume spec.ordered spec.fits (p.w+1) W
  have rank : nodeChildren5[index.val] = spec.hi-spec.lo := spec.rank stage phase
  obtain ⟨op,atIndex⟩ := BandMoveAt.atIndex (eligible := fun _ => True) p blocks pos rows label index active trivial
  let reset := parentMoveReset r fields cut count tmp buf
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
      (h : valid S) : valid F := by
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
  have width : op.record.width = lane.width := by
    change op.child.node.width = (spec.hi-spec.lo)*(p.w+1)
    rw [op.node,atIndex]
    change nodeChildren5[index.val]*(p.node.width/64) = _
    rw [rank,p.width,Nat.mul_div_cancel_left _ (by decide : 0 < 64)]
  have execute := compile p op width record dest q price valid
    (fun same => transfer (fun k h => ⟨(same k h).1.symm,(same k h).2.symm⟩))
  have runInterval := execute (by
    intro x u S data h
    obtain ⟨z,F,n,exec,user,cost,out,_,ctrl,bankFree,suffix,archive⟩ := run op.index p op.child op.node pos rows label
      op.root op.depth op.path op.cutoff op.active (fun above => by
        rw [atIndex,rank] at above
        have child := recurse above op.child (atIndex ▸ op.node) op.root op.depth (atIndex ▸ op.path) op.cutoff op.active
        simpa only [op.depth,op.path,op.cutoff,op.node,atIndex,List.length_append,List.length_singleton] using child) x u S h.1 h.2.2.2 data (fun k => (h.2.1 k).1)
      (fun k => (h.2.1 k).2) off h.2.2.1
    rw [atIndex] at exec cost
    refine ⟨z,F,n,exec,user,?_,op.castOutput _ _ _ out,ctrl,bankFree,suffix,archive⟩
    intro js nd
    apply (cost js nd).trans
    apply Nat.add_le_add_left
    have arithmetic (tree cells stock tapes : ℕ) :
        tree+2000000000*cells+3*stock+4*tapes+2+1100*cells ≤
        tree+2000001100*cells+4*tapes+2+3*stock := by omega
    dsimp only [price,embStk,Function.comp_apply,place,payload,caller]
    exact arithmetic (cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node index)) p.cells (cleanupWeight (S.L (place payload)) (S.R (place payload))) (N+intervalSplitTapes+1))
  apply convert (p.w+1) W (Nat.pos_of_mul_pos_left (show 0 < V by
    rw [show V = p.cells from p.stageCells]
    exact Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _) (Nat.mul_pos p.idlePositive (by decide)))) x u S (price+rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)) live pre post
  intro loaded v D' word basisFrame
  have frame k (ne : k ≠ src) := And.intro ((basisFrame k ne).1.trans (seedFrame k ne).1) ((basisFrame k ne).2.trans (seedFrame k ne).2)
  suffices result : ∃ z F n, Exec table program (mk v D') n (mk z F) ∧ z.user = v.user ∧
      CleanupBound D' F n (price+3*cleanupWeight (D'.L src) (D'.R src)+rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)) ∧
      ready record dest q (fun k => Shared50RecursiveNodeRows.transpose (one_dvd lane.rows)
        (fun k => loaded (k.cast size)) (k.cast size.symm)) F ∧ clean F ∧ valid (embStk share F) by
    obtain ⟨z,F,n,run,user,bill,out,_⟩ := result
    refine ⟨z,F,n,run,user,?_,fun h => ?_⟩
    · rw [Nat.add_right_comm price] at bill
      exact bill
    · simpa only [List.map_ofFn] using out.src h
  apply runInterval (fun k => loaded (k.cast size)) v D'
  · apply stored.returnPayload (outBank := scheduledRecordPorts ports)
      (fun k ne => frame _ ((scheduledRecordPorts ports).injective.ne ne))
    intro h
    simpa only [List.map_ofFn,Fin.cast_cast,Fin.cast_refl,id_eq] using (word h).symm
  · intro k hk
    have ne : ports k ≠ (scheduledRecordPorts ports) 24 := by
      intro eq
      have e := congrArg Fin.val eq
      change k.val = 24 at e
      omega
    exact ⟨(frame _ ne).1.trans (free k hk).1,(frame _ ne).2.trans (free k hk).2⟩
  · apply transfer _ privateReady
    intro k ne
    have off : share k ≠ (scheduledRecordPorts ports) 24 := by
      rw [← show share (place payload) = (scheduledRecordPorts ports) 24 from Record.payloadBank_shared ..]
      exact share.injective.ne ne
    exact ⟨(frame _ off).1.symm,(frame _ off).2.symm⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
