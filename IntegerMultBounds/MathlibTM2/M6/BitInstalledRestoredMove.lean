module

public import IntegerMultBounds.MathlibTM2.M6.BitMoveHeaderReturn

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

noncomputable def moveProcedureTable {P K U : Type} {T Q : ℕ} (cmp : Fin 10 ↪ Fin T)
    (wide band : Pr (Option (P ⊕ K)) T Q prime U)
    (procedures : P → Pr (Option (P ⊕ K)) T Q prime U)
    (workers : K → Pr (Option (P ⊕ K)) T Q prime U) :
    Option (P ⊕ K) → Pr (Option (P ⊕ K)) T Q prime U
  | none => recursiveBandDispatch cmp wide band
  | some (.inl f) => procedures f
  | some (.inr k) => workers k

/-- Parent controls shared by every MOVE occurrence at a given node. -/
structure MoveControls {T : ℕ} (p : CutoffNodeInput) (r : Fin 38 ↪ Fin T)
    (fields : Fin 6 → Fin T) (cut : Fin T) (count : Fin 9 ↪ Fin T) (tmp buf : Fin T)
    (S : Stacks T prime) : Prop where
  left : ∀ i, S.L (parentMoveHeaders r fields cut i) = []
  scratch : ∀ j ∈ parentMoveScratch r count tmp buf, S.L j = [] ∧ S.R j = []
  clock : (S.R (r 0)).length = p.w
  radix : S.R (r 1) = binSyms (prime^(p.w+1)).size (prime^(p.w+1))
  middle : S.R (r 2) = (Routines.hdr p.node 4).map bitSymbol
  inherited : ∀ j, j ≠ 3 → j ≠ 4 → S.R (fields j) = (Routines.hdr (role p.node 142080) j).map bitSymbol
  stop : S.R cut = binSyms p.root.width.size p.cutoff

theorem MoveControls.restore {T p r fields cut count tmp buf} {S F : Stacks T prime}
    (ready : MoveControls p r fields cut count tmp buf S)
    (frame : ∀ j ∈ parentMoveReset r fields cut count tmp buf, F.L j = S.L j ∧ F.R j = S.R j) :
    MoveControls p r fields cut count tmp buf F := by
  have head i := frame _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩) :
    parentMoveHeaders r fields cut i ∈ parentMoveReset r fields cut count tmp buf)
  refine ⟨fun i => (head i).1.trans (ready.left i),?_,?_,?_,?_,?_,?_⟩
  · intro j member
    obtain ⟨l,h⟩ := frame _ (List.mem_append_right _ member)
    exact ⟨l.trans (ready.scratch j member).1,h.trans (ready.scratch j member).2⟩
  · exact (congrArg List.length (head 0).2).trans ready.clock
  · exact (head 1).2.trans ready.radix
  · exact (head 2).2.trans ready.middle
  · intro j h g
    fin_cases j <;> first | contradiction | exact (head 4).2.trans (ready.inherited _ h g) |
      exact (head 5).2.trans (ready.inherited _ h g) | exact (head 6).2.trans (ready.inherited _ h g) |
      exact (head 7).2.trans (ready.inherited _ h g)
  · exact (head 3).2.trans ready.stop

/-- Packed recursive child programs on a fixed dispatcher, with the parent controls restored. -/
def RestoredChildPrograms {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (code : Fin nodeChildren5.length → Pr (Option (P ⊕ K)) ((T+N)+10) Q prime U) : Prop :=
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
    ∀ (i : Fin nodeChildren5.length) (p c : CutoffNodeInput)
      (child : c.node = scheduledChild prime p.node i),
      p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) → c.root = p.root → c.depth = p.depth →
      c.path = p.path++[i] → c.cutoff = p.cutoff → c.cutoff < c.node.width →
      (4096*p.cutoff < 49*(nodeChildren5[i.val]*(p.w+1)) →
        HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))
          c (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
      ∀ x : Fin p.cells → ZMod 2, ∀ u (initial : Stacks ((T+N)+10) prime),
      let S := embStk place initial
      MoveControls p r fields cut count tmp buf S →
      (∀ j : Fin 10, initial.L (j.natAdd (T+N)) = [] ∧ initial.R (j.natAdd (T+N)) = []) →
      RecordPayload payload (fun _ => blank) 0 x S →
      (∀ j, S.L (bank j) = []) → (∀ j, S.R (bank j) = []) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      let record := packedDescriptor c.node.width (CopyChildLayout.spectators c.node)
      let mass : volume prime record = p.cells := by
        rw [← scheduledChildVolume p i, ← child]
        simp only [record,volume,packedDescriptor,CopyChildLayout.spectators]
        ring
      (∀ j : Fin N, S.L (j.natAdd T) = [] ∧ S.R (j.natAdd T) = []) →
      ∃ z G n, Exec (fun j => embProg place id (host j)) (code i) (mk u initial) n (mk z G) ∧ z.user = u.user ∧
        CleanupBound initial G n (cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node i)+2000000000*p.cells+3*cleanupWeight (S.L payload) (S.R payload)+4*(N+intervalSplitTapes+1)+2+1100*p.cells) ∧
        RecordPayload (place payload) (fun _ => blank) 0
          (Shared50RecursiveNodeRows.transpose (one_dvd record.rows) (fun j => x (j.cast mass))) G ∧
        cleanupWeight (G.L (place payload)) (G.R (place payload)) ≤ 1192*p.cells+4 ∧
        MoveControls p r fields cut count tmp buf (embStk place G) ∧
        (∀ j, G.L (place (bank j)) = [] ∧ G.R (place (bank j)) = []) ∧
        (∀ j : Fin N, G.L (place (j.natAdd T)) = [] ∧ G.R (place (j.natAdd T)) = []) ∧
        ∀ j : Fin 10, G.L (j.natAdd (T+N)) = [] ∧ G.R (j.natAdd (T+N)) = []

theorem installedRestoredMove {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    (unique : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer).Nodup)
    (sourceOff : source ∉ parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type) (minLocal minLeaf : ℝ),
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
    ∃ (dst : Fin (142081+2) ↪ Fin (T+N)) (code : Fin nodeChildren5.length → Pr Label ((T+N)+10) Q prime U)
      (band : Prog) (procedures : P → Prog), ∀ (host : Label → Prog) (wide : Prog),
    host none = recursiveBandDispatch (moveComparePorts.trans regs) wide band →
    (∀ f, host (some (.inl f)) = procedures f) →
    ∀ D R : ℝ, minLocal ≤ D → minLeaf ≤ R →
    HeaderRowClosure host none wide (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
      dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))
      blocks D R ∧
    RestoredChildPrograms blocks registers directory counters split source temp buffer D R dst host code := by
  let localR := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers
  let slots := parentMoveReset localR directory (registers 38) counters temp buffer
  obtain ⟨q,build⟩ := installedBandMove (U := U) (K := K) blocks registers directory counters split source temp buffer slots unique sourceOff
  refine ⟨q,?_⟩
  intro Q room
  obtain ⟨N,P,minLocal,minLeaf,install⟩ := build room
  refine ⟨N,P,minLocal,minLeaf,?_⟩
  intro caller regs fields count bank payload tmp buf r cut reset place Label Prog fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity
  obtain ⟨dst,raw,band,procedures,table⟩ := install fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity
  have mapped : slots.map caller = reset := by
    simp only [slots,reset,parentMoveReset,parentMoveScratch,List.map_append,List.map_ofFn,List.map_cons,List.map_nil]
    rfl
  have nd : reset.Nodup := mapped ▸ unique.map caller.injective
  have inject : Function.Injective (parentMoveHeaders r fields cut) :=
    List.nodup_ofFn.mp (List.nodup_append.mp nd).1
  choose code run using fun i => scheduledMoveResetReturn (raw i) r fields cut count tmp buf inject
  refine ⟨dst,code,band,procedures,?_⟩
  intro host wide dispatch installed D R localRoom leafRoom
  obtain ⟨closure,execute⟩ := table host wide dispatch installed D R localRoom leafRoom
  refine ⟨closure,?_⟩
  unfold RestoredChildPrograms
  intro caller regs fields count bank payload tmp buf r cut place
  intro i p c child pos rows label root depth path cutoff active childCall x u initial S controls archive data bl br off record mass suffix
  obtain ⟨left,vacant,clock,radix,middle,inherited,parentStop⟩ := controls
  have stop : S.R cut = binSyms c.root.width.size c.cutoff := by simpa only [root,cutoff] using parentStop
  have tmpBlank := vacant tmp (by simp [parentMoveScratch])
  have bufBlank := vacant buf (by simp [parentMoveScratch])
  have counts j : S.R (count j) = [] :=
    (vacant _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩)))).2
  have fresh j (hj : 3 ≤ (j : Fin 38).val) : S.R (r j) = [] := by
    let k : Fin 35 := ⟨j.val-3,by omega⟩
    have eq : k.natAdd 3 = j := Fin.ext (by change 3+(j.val-3) = j.val; omega)
    apply (vacant _ _).2
    apply List.mem_append_right
    exact List.mem_ofFn.mpr ⟨k,congrArg r eq⟩
  let y := Shared50RecursiveNodeRows.transpose (one_dvd record.rows) (fun j => x (j.cast mass))
  let price := cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node i)+2000000000*p.cells+3*cleanupWeight (S.L payload) (S.R payload)+4*(N+intervalSplitTapes+1)+2
  let post := fun F : Stacks (T+N) prime => RecordPayload payload (fun _ => blank) 0 y F ∧
    cleanupWeight (F.L payload) (F.R payload) ≤ 1192*p.cells+4 ∧
    (∀ j, F.L (bank j) = [] ∧ F.R (bank j) = []) ∧
    ∀ j : Fin N, F.L (j.natAdd T) = [] ∧ F.R (j.natAdd T) = []
  obtain ⟨z,G,n,F,exec,user,⟨out,size,empty,free⟩,bill,kept,rest,last⟩ :=
    run i host p u initial price post clock radix middle (by simpa only [root,cutoff] using stop) inherited left vacant
      (fun a same => by
        obtain ⟨b,F,t,step,bu,cost,out,size,clean,free,cleared⟩ := execute i p c child pos rows label root depth path cutoff active childCall x a S data bl br tmpBlank.1 tmpBlank.2 bufBlank.2 counts clock radix middle fresh inherited stop off suffix
        rw [mapped] at cost cleared
        exact ⟨b,F,t,bu.trans same,step,cost,cleared,out,size,clean,free⟩) archive
  have external : payload ∉ reset := by
    rw [← mapped]
    intro h
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
    exact sourceOff (caller.injective eq ▸ hj)
  obtain ⟨l,h⟩ := rest _ external
  change G.L (place payload) = F.L payload at l
  change G.R (place payload) = F.R payload at h
  refine ⟨z,G,n,exec,user,bill,?_,?_,MoveControls.restore ⟨left,vacant,clock,radix,middle,inherited,parentStop⟩ kept,?_,?_,last⟩
  · intro j
    simpa only [l,h] using out j
  · simpa only [l,h] using size
  · intro j
    by_cases mem : bank j ∈ reset
    · obtain ⟨ll,rr⟩ := kept _ mem
      exact ⟨ll.trans (bl j),rr.trans (br j)⟩
    · obtain ⟨ll,rr⟩ := rest _ mem
      exact ⟨ll.trans (empty j).1,rr.trans (empty j).2⟩
  · intro j
    have outside : j.natAdd T ∉ reset := by
      rw [← mapped]
      intro h
      obtain ⟨k,_,eq⟩ := List.mem_map.mp h
      have v := congrArg Fin.val eq
      change k.val = T+j.val at v
      omega
    obtain ⟨ll,rr⟩ := rest _ outside
    exact ⟨ll.trans (free j).1,rr.trans (free j).2⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
