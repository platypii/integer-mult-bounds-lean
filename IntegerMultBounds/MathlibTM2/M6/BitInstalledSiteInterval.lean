module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledSiteMove
import IntegerMultBounds.MathlibTM2.Host.ClosedProgramStock

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

/-- The actual forward pass increases the stock on each saved tape by at
most its time times the fixed push bound of the coordinate program. -/
private theorem intervalPackStock (U : Type) {T Q : ℕ} (ports : Fin (rowSwapBlock.tapes+35) ↪ Fin T)
    (capacity : rowSwapBlock.states ≤ Q) (lo hi axes : ℕ) (positive : 0 < axes) :
    ∃ setup swaps : ℕ, ∀ (p : CutoffNodeInput) W, 0 < W →
      (prime^(p.w+1))^(axes+axes)*W = p.cells → ∀ S E,
      IntervalPackedFrom U ports capacity lo hi axes p.w W S E →
      ∀ j, cleanupWeight (E.L j) (E.R j) ≤ cleanupWeight (S.L j) (S.R j)+
        (setup+swaps*swapVolumeRate p.w)*p.cells := by
  let prog : Pr Empty T Q prime U := statePlacedNormalized ports capacity swapStates_pos Empty.elim
    (packSchedule (axes+axes) (intervalPackSchedule lo (hi-lo) (axes-hi+lo)))
  let factor := 1+6*Fast.Main.mnProgPush prog
  obtain ⟨a,b,time⟩ := intervalPassTime_le U lo hi axes positive
  refine ⟨factor*(1+a),factor*b,?_⟩
  intro p W pos cells S E ⟨u,v,n,elapsed,exec⟩ j
  have bill := nativeCleanupBound exec (WordCmd.empty_native prog) [j] (by simp)
  change n+(cleanupWeight (E.L j) (E.R j)+0) ≤ cleanupWeight (S.L j) (S.R j)+0+factor*n at bill
  have bound := elapsed.trans (time p.w W pos)
  rw [cells] at bound
  have nonzero : 0 < p.cells := by have := p.remainderSetup_le 1; omega
  have scaled := Nat.mul_le_mul_left factor (show n ≤ (1+a+b*swapVolumeRate p.w)*p.cells by
    exact bound.trans (by rw [show (1+a+b*swapVolumeRate p.w)*p.cells =
        p.cells+(a+b*swapVolumeRate p.w)*p.cells by ring]; omega))
  rw [show (factor*(1+a)+factor*b*swapVolumeRate p.w)*p.cells =
      factor*((1+a+b*swapVolumeRate p.w)*p.cells) by ring]
  omega

/-- Tape intersections used by the forward and reverse coordinate passes. -/
structure SiteIntervalLayout {T : ℕ} (ports : Fin (rowSwapBlock.tapes+35) ↪ Fin T)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) : Prop where
  shared : (scheduledRecordPorts ports) 24 = base rowSource
  privatePort : ∀ j : Fin (rowSwapBlock.tapes+35), j.val ≠ 24 → ports j ∉ Set.range base
  freeOut : ∀ j, out j ∉ Set.range ports

/-- The scalar worker places its local row and result banks through the
record's payload embedding. Any further placement preserves these intersections. -/
theorem placedRowIntervalLayout {T H : ℕ} (base : Fin rowT ↪ Fin T)
    (out : Fin (142081+2) ↪ Fin T) (apart : ∀ j k, base j ≠ out k)
    (place : Fin ((rowSwapBlock.tapes+35)+T) ↪ Fin H) :
    let N := rowSwapBlock.tapes+35
    let owner := (scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24
    let share := Record.payloadBank owner (base rowSource)
    SiteIntervalLayout ((Fin.castAddEmb T).trans place) ((base.trans share).trans place)
      ((out.trans share).trans place) := by
  intro N owner share
  have separate (j : Fin T) (k : Fin N) : j.natAdd N ≠ k.castAdd T := by
    intro eq
    have h := congrArg Fin.val eq
    change N+j.val = k.val at h
    omega
  have shared := Record.payloadBank_shared owner (base rowSource)
  refine ⟨congrArg place shared.symm,?_,?_⟩
  · intro j ne ⟨k,eq⟩
    have hit : share (base k) = j.castAdd T := place.injective eq
    by_cases source : k = rowSource
    · subst k
      rw [show share (base rowSource) = owner.castAdd T from shared] at hit
      exact ne (congrArg Fin.val ((Fin.castAddEmb T).injective hit).symm)
    · rw [show share (base k) = (base k).natAdd N from
        Record.payloadBank_private owner _ _ (base.injective.ne source)] at hit
      exact separate _ _ hit
  · intro k ⟨j,eq⟩
    have hit : share (out k) = j.castAdd T := (place.injective eq).symm
    rw [show share (out k) = (out k).natAdd N from
      Record.payloadBank_private owner _ _ (apart rowSource k).symm] at hit
    exact separate _ _ hit

/-- A coordinate interval executes at the selected child price on the common host. -/
def SiteIntervalRun {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U) (code : Pr P T Q prime U)
    (entry : P) (ports : Fin (rowSwapBlock.tapes+35) ↪ Fin T) (base fixed : Fin rowT ↪ Fin T)
    (out returned : Fin (142081+2) ↪ Fin T) (aux : Fin 2 ↪ Fin T) (slots : List (Fin T))
    (i : Fin nodeChildren5.length) (rate lo hi axes setup swaps : ℕ) (ordered : lo ≤ hi) (fits : hi ≤ axes) : Prop :=
    ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width → c.root.Positive →
      142080^(c.depth+1) ∣ c.root.rows → c.root.beforeH = blocks*prime^(64*c.root.width) →
      c.cutoff < c.node.width → MoveRowRun host (.call entry) fixed returned c
        (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    ∀ W, 0 < W → let M := prime^(p.w+1)
    (cells : M^(axes+axes)*W = p.cells) →
    let lane := phaseIntervalChild lo hi (p.w+1) W axes
    let size := intervalChild_volume ordered fits (p.w+1) W
    ∀ record dest q,
    let ready := RecordReady (b := prime) (w := p.w) (W := W) (d := axes+axes)
      (scheduledRecordPorts ports) M.size W.size record SparseRoleCircuit.encode (fun _ => blank) dest 0 q
    let clean := fun S : Stacks T prime => ∀ j : Fin (rowSwapBlock.tapes+35), 35 ≤ j.val → S.L (ports j) = [] ∧ S.R (ports j) = []
    ∀ (input : Fin (volume prime lane) → ZMod 2) u S,
    ready (fun j => input (j.cast size.symm)) S → clean S →
    ∀ parent, SiteMoveReady base fixed out returned aux slots p rate S parent →
    ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n (cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1))
        (scheduledChild prime p.node i)+(setup+swaps*swapVolumeRate p.w)*p.cells+
        3*cleanupWeight (S.L (base rowSource)) (S.R (base rowSource))) ∧
      ready (fun j => Shared50RecursiveNodeRows.transpose (one_dvd lane.rows) input (j.cast size.symm)) F ∧
      clean F ∧ ∀ j, j ∉ Set.range ports → j ∉ Set.range base → j ∉ Set.range out →
        F.L j = S.L j ∧ F.R j = S.R j

/-- A local coordinate pass may change the shared word. The site's other
private tapes are outside the pass, while each saved tape absorbs its growth. -/
theorem SiteMoveReady.afterPass {T m p rate base fixed out returned aux slots S parent}
    (initial : @SiteMoveReady T base fixed out returned aux slots p rate S parent)
    (ports : Fin m ↪ Fin T) (E : Stacks T prime) (extra : ℕ)
    (growth : ∀ j, cleanupWeight (E.L j) (E.R j) ≤ cleanupWeight (S.L j) (S.R j)+extra*p.cells)
    (frame : ∀ j, j ∉ Set.range ports → E.L j = S.L j ∧ E.R j = S.R j)
    (privateBase : ∀ j, j ≠ rowSource → base j ∉ Set.range ports)
    (freeFixed : ∀ j, fixed j ∉ Set.range ports) (freeReturn : ∀ j, returned j ∉ Set.range ports)
    (freeOut : ∀ j, out j ∉ Set.range ports) (freeAux : ∀ j, aux j ∉ Set.range ports) :
    SiteMoveReady base fixed out returned aux slots p (rate+extra) E parent := by
  have grow j (h : cleanupWeight (S.L j) (S.R j) ≤ rate*p.cells) :
      cleanupWeight (E.L j) (E.R j) ≤ (rate+extra)*p.cells := by
    rw [Nat.add_mul]
    exact (growth j).trans (Nat.add_le_add_right h _)
  have blankAt {j} (off : j ∉ Set.range ports) (h : S.L j = [] ∧ S.R j = []) :=
    And.intro ((frame j off).1.trans h.1) ((frame j off).2.trans h.2)
  exact ⟨initial.controls,initial.empty,fun j ne =>
    ⟨(frame _ (privateBase j ne)).1.trans (initial.loaded j ne).1,
     (frame _ (privateBase j ne)).2.trans (initial.loaded j ne).2⟩,
    grow _ initial.payload,fun j hj off => grow j (initial.exterior j hj off),
    fun j => blankAt (freeFixed j) (initial.fixedFree j),fun j => blankAt (freeReturn j) (initial.returnedFree j),
    fun j => blankAt (freeOut j) (initial.outFree j),(frame _ (freeAux 0)).2.trans initial.tmp,
    (frame _ (freeAux 1)).2.trans initial.saved⟩

/-- Both coordinate passes and the installed MOVE execute on the dispatcher's
tapes. Only the source word is shared between the record and the child site. -/
theorem installedSiteInterval {P U : Type} {T Q : ℕ} (worker : Pr P T Q prime U)
    (ports : Fin (rowSwapBlock.tapes+35) ↪ Fin T) (base fixed : Fin rowT ↪ Fin T)
    (out returned : Fin (142081+2) ↪ Fin T) (aux : Fin 2 ↪ Fin T) (slots : List (Fin T))
    (entry : P) (i : Fin nodeChildren5.length)
    (layout : SiteIntervalLayout ports base out)
    (freeFixed : ∀ j, fixed j ∉ Set.range ports) (freeReturn : ∀ j, returned j ∉ Set.range ports)
    (freeAux : ∀ j, aux j ∉ Set.range ports)
    (capacity : rowSwapBlock.states ≤ Q) (lo hi axes : ℕ) (ordered : lo ≤ hi) (fits : hi ≤ axes)
    (positive : 0 < axes) (rank : nodeChildren5[i.val] = hi-lo) :
    ∃ (code : Pr P T Q prime U) (setup : ℕ → ℕ) (swaps : ℕ), ∀ host rate, 600 ≤ rate →
    SiteMoveRun host worker entry base fixed out returned aux slots i →
    SiteIntervalRun host code entry ports base fixed out returned aux slots i rate lo hi axes (setup rate) swaps ordered fits := by
  obtain ⟨shared,privatePort,freeOut⟩ := layout
  obtain ⟨code,setup,swaps,packRate,pack⟩ := scheduledIntervalPack worker ports capacity lo hi axes ordered fits positive
  obtain ⟨a,b,growth⟩ := intervalPackStock U ports capacity lo hi axes positive
  let localSetup rate := siteMoveRate slots.length (rate+a)+packRate*(1+setup)
  let localSwaps := ((prime+9)+3)*(slots.length+1)*b+packRate*swaps
  refine ⟨code,localSetup,localSwaps,?_⟩
  intro host rate large move p blocks pos rows label wide D R smaller W width M cells lane size record dest q ready clean input u S stored empty parent initial
  let r := rate+(a+b*swapVolumeRate p.w)
  obtain ⟨op,atIndex,run⟩ := (move r (by dsimp [r]; omega)).wide p blocks pos rows label wide D R smaller
  have laneWidth : op.record.width = lane.width := by
    change op.child.node.width = (hi-lo)*(p.w+1)
    rw [op.node,atIndex]
    change nodeChildren5[i.val]*(p.node.width/64) = _
    rw [rank,p.width,Nat.mul_div_cancel_left _ (by decide)]
  let before := fun E : Stacks T prime => ∀ j, j ∉ Set.range ports → E.L j = S.L j ∧ E.R j = S.R j
  let after := fun E : Stacks T prime => ∀ j, j ∉ Set.range ports → j ∉ Set.range base → j ∉ Set.range out →
    E.L j = S.L j ∧ E.R j = S.R j
  let packed := fun E => IntervalPackedFrom U ports capacity lo hi axes p.w W S E ∧ before E
  rw [← shared]
  let price := cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node i)
  suffices packedRun : ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n (price+siteMoveRate slots.length r*p.cells+
        3*cleanupWeight (S.L ((scheduledRecordPorts ports) 24)) (S.R ((scheduledRecordPorts ports) 24))+
        packRate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)) ∧
      ready (fun j => Shared50RecursiveNodeRows.transpose (one_dvd lane.rows) input (j.cast size.symm)) F ∧
      clean F ∧ after F by
    obtain ⟨z,F,n,exec,user,bill,result,scratch,frame⟩ := packedRun
    refine ⟨z,F,n,exec,user,?_,result,scratch,frame⟩
    intro js nd
    apply (bill js nd).trans
    apply Nat.add_le_add_left
    have nonzero : 0 < p.cells := by have := p.remainderSetup_le 1; omega
    have h := Nat.mul_le_mul_left packRate nonzero
    dsimp only [r,localSetup,localSwaps,siteMoveRate,price]
    ring_nf at h ⊢
    omega
  apply pack host p op W width cells laneWidth record dest q (price+siteMoveRate slots.length r*p.cells)
    (fun E => E = S) packed after _ _ _ input u S stored empty rfl
  · intro E F frame exec eq
    subst E
    exact ⟨exec,fun j off => frame j (fun k e => off ⟨k,e⟩)⟩
  · intro E F frame post j off hb ho
    have h := frame j (fun k e => off ⟨k,e⟩)
    exact ⟨h.1.trans (post j off hb ho).1,h.2.trans (post j off hb ho).2⟩
  · intro x a E words scratch pre
    have extra := growth p W width cells S E pre.1
    have site : SiteMoveReady base fixed out returned aux slots p r E parent := by
      apply initial.afterPass ports E _ extra pre.2 _ freeFixed freeReturn freeOut freeAux
      rintro j ne ⟨k,eq⟩
      by_cases src : k.val = 24
      · have same : ports k = (scheduledRecordPorts ports) 24 := congrArg ports (Fin.ext src)
        exact ne (base.injective (eq.symm.trans (same.trans shared)))
      · exact privatePort k src ⟨j,eq.symm⟩
    have data : RecordPayload (base rowSource) (fun _ => blank) 0 x E := by
      apply castPayload cells
      intro j
      simpa only [shared,List.map_ofFn] using words.src j
    obtain ⟨z,F,n,exec,user,bill,result,_,frame⟩ := run x a E parent data site
    have keep (j : Fin (rowSwapBlock.tapes+35)) (ne : j.val ≠ 24) := frame (ports j) (privatePort j ne) (fun ⟨k,eq⟩ => freeOut k ⟨j,eq.symm⟩)
    refine ⟨z,F,n,exec,user,?_,?_,?_,?_⟩
    · intro js nd
      exact (bill js nd).trans (by omega)
    · apply words.returnPayload (fun j ne => keep _ (fun eq => ne (Fin.ext eq)))
      intro j
      simpa only [shared,List.map_ofFn] using (recordPayload_castInput cells _ _ _ result j).symm
    · intro j hj
      have h := keep j (by omega)
      exact ⟨h.1.trans (scratch j hj).1,h.2.trans (scratch j hj).2⟩
    · intro j off hb ho
      have h := frame j hb ho
      exact ⟨h.1.trans (pre.2 j off).1,h.2.trans (pre.2 j off).2⟩

/-- A basis call is indexed by its stage, phase and COPY or MOVE. Idle calls
use the physical copy's position in the idle directory. -/
abbrev NodeIntervalSite := (Fin 9 × StageRun × (CopyIndex ⊕ MoveIndex)) ⊕ (Fin 9 × Fin idleCopies.length)

structure ScheduledInterval where
  index : Fin nodeChildren5.length
  lo : ℕ
  hi : ℕ
  axes : ℕ
  ordered : lo ≤ hi
  fits : hi ≤ axes
  positive : 0 < axes
  rank : nodeChildren5[index.val] = hi-lo

noncomputable def nodeInterval : NodeIntervalSite → ScheduledInterval
  | .inl (stage,phase,j) =>
    let spec := basisOccurrence j
    ⟨spec.child stage phase,spec.lo,spec.hi,8,spec.ordered,spec.fits,by decide,spec.rank stage phase⟩
  | .inr (stage,j) =>
    let k := idleCopies[j.val].2
    let e := idleInterval stage k
    ⟨idleDirectoryIndex (stage,j),e.1+1,e.2+1,64,Nat.succ_le_succ (idleBounds stage k).1,
      Nat.succ_le_succ (idleBounds stage k).2,by decide,by
        rw [Nat.add_sub_add_right]
        exact idleDirectoryIndex_rank stage j⟩

/-- Execution and cost of every interval on one recursive procedure table. -/
def ScheduledIntervalsRun {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (intervals : NodeIntervalSite → Pr P T Q prime U) (entry : P)
    (ports : NodeIntervalSite → Fin (rowSwapBlock.tapes+35) ↪ Fin T)
    (base : NodeIntervalSite → Fin rowT ↪ Fin T) (fixed : Fin rowT ↪ Fin T)
    (out : NodeIntervalSite → Fin (142081+2) ↪ Fin T) (returned : Fin (142081+2) ↪ Fin T)
    (aux : Fin 2 ↪ Fin T) (slots : List (Fin T)) (setup : NodeIntervalSite → ℕ → ℕ)
    (swaps : NodeIntervalSite → ℕ) : Prop :=
  ∀ i rate, 600 ≤ rate → SiteIntervalRun host (intervals i) entry (ports i) (base i) fixed (out i) returned aux slots
    (nodeInterval i).index rate (nodeInterval i).lo (nodeInterval i).hi (nodeInterval i).axes
    (setup i rate) (swaps i) (nodeInterval i).ordered (nodeInterval i).fits

/-- Install all coordinate intervals in one finite caller layout. The fixed
recursive banks are allocated once outside the caller and used at every site. -/
theorem installScheduledIntervals {W U : Type} {L T Q : ℕ}
    (base : Fin rowT ↪ Fin L) (out : Fin (142081+2) ↪ Fin L) (separate : ∀ j k, base j ≠ out k)
    (place : NodeIntervalSite → Fin ((rowSwapBlock.tapes+35)+L) ↪ Fin T)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (swapRoom : rowSwapBlock.states ≤ Q) :
    let N := rowSwapBlock.tapes+35
    let owner := (scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24
    let share := Record.payloadBank owner (base rowSource)
    let ports := fun i => (Fin.castAddEmb L (n := N)).trans (place i)
    let site := fun i => (base.trans share).trans (place i)
    let result := fun i => (out.trans share).trans (place i)
    let B := rowT+((142081+2)+2)
    let caller := Fin.castAddEmb B (n := T)
    let privateBank := Fin.natAddEmb T (m := B)
    let fixed := (Fin.castAddEmb ((142081+2)+2) (n := rowT)).trans privateBank
    let rest := (Fin.natAddEmb rowT (m := (142081+2)+2)).trans privateBank
    let returned := (Fin.castAddEmb 2 (n := 142081+2)).trans rest
    let aux := (Fin.natAddEmb (142081+2) (m := 2)).trans rest
    ∃ (k : ℕ) (framePorts : Fin k ↪ Fin (T+B)),
    (∀ j, j ∈ frameSlots framePorts ↔ j ∉ Set.range fixed ∧ j ∉ Set.range returned) ∧
    let Label := Option ((NodeIntervalSite ⊕ W) ⊕ (Fin k × Bool))
    let Prog := Pr Label (T+B) Q prime U
    let slots := frameSlots framePorts
    let frame := fun f : Fin k × Bool => some (Sum.inr f) (α := (NodeIntervalSite ⊕ W) ⊕ (Fin k × Bool))
    let child : Prog := ((.call none) : Prog).seq (clearWorkTapes slots)
    ∃ (routes intervals : NodeIntervalSite → Prog) (setup : NodeIntervalSite → ℕ → ℕ) (swaps : NodeIntervalSite → ℕ), ∀ (wide band : Prog) (workers : W → Prog),
    let host : Label → Prog := fun l => l.elim (recursiveBandDispatch (rowCompare.trans fixed) wide band)
      (Sum.elim (Sum.elim routes workers) (frameProcedure framePorts frame child))
    ScheduledIntervalsRun host intervals none (fun i => (ports i).trans caller) (fun i => (site i).trans caller)
      fixed (fun i => (result i).trans caller) returned aux slots setup swaps := by
  intro N owner share ports site result B caller privateBank fixed rest returned aux
  have apart i j k : site i j ≠ result i k := (place i).injective.ne (share.injective.ne (separate j k))
  have layout i : SiteIntervalLayout (ports i) (site i) (result i) :=
    placedRowIntervalLayout base out separate (place i)
  obtain ⟨k,framePorts,covers,routes,moves,run⟩ :=
    installScheduledMoves (U := U) (W := W) site result apart (fun i => (nodeInterval i).index) capacity
  refine ⟨k,framePorts,covers,?_⟩
  intro Label Prog slots frame child
  have off (j : Fin B) (i : NodeIntervalSite) : privateBank j ∉ Set.range ((ports i).trans caller) := by
    rintro ⟨l,eq⟩
    have h := congrArg Fin.val eq
    change (ports i l).val = T+j.val at h
    omega
  have placed i : SiteIntervalLayout ((ports i).trans caller) ((site i).trans caller)
      ((result i).trans caller) := by
    refine ⟨congrArg caller (layout i).shared,?_,?_⟩
    · rintro j ne ⟨l,eq⟩
      exact (layout i).privatePort j ne ⟨l,caller.injective eq⟩
    · rintro j ⟨l,eq⟩
      exact (layout i).freeOut j ⟨l,caller.injective eq⟩
  have compile (i : NodeIntervalSite) := installedSiteInterval (moves i)
    ((ports i).trans caller) ((site i).trans caller) fixed ((result i).trans caller) returned aux slots none
    (nodeInterval i).index (placed i) (fun _ => off _ i) (fun _ => off _ i) (fun _ => off _ i)
    swapRoom (nodeInterval i).lo (nodeInterval i).hi (nodeInterval i).axes
    (nodeInterval i).ordered (nodeInterval i).fits (nodeInterval i).positive (nodeInterval i).rank
  refine ⟨routes,fun i => (compile i).choose,fun i => (compile i).choose_spec.choose,
    fun i => (compile i).choose_spec.choose_spec.choose,?_⟩
  intro wide band workers host i rate large
  exact (compile i).choose_spec.choose_spec.choose_spec host rate large (run wide band workers i)

end IntegerMultBounds.MathlibTM2.M6.BitNode
