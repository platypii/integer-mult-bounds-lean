module

public import IntegerMultBounds.MathlibTM2.M6.BitInvocationPhaseRun

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

def InvocationExecution {T Q : ℕ} {P U : Type} (stage : Fin 9) (phase : StageRun)
    (intervals : NodeIntervalSite → Pr P T Q prime U) (entry : P)
    (regs : NodeIntervalSite → Fin (rowSwapBlock.tapes+35) ↪ Fin T)
    (rows : NodeIntervalSite → Fin rowT ↪ Fin T) (fixed : Fin rowT ↪ Fin T)
    (results : NodeIntervalSite → Fin (142081+2) ↪ Fin T) (returned full : Fin (142081+2) ↪ Fin T)
    (aux : Fin 2 ↪ Fin T) (slots : List (Fin T)) (source : Fin 6 ↪ Fin T) (cut : Fin T)
    (ctr : CopyIndex → Fin 2 ↪ Fin T) (work : List (Fin T)) (growth : ℕ)
    (headers : Fin 3 → PhaseHeaderDestinations full) (code : Pr P T Q prime U) : Prop :=
    let site := fun j => (Sum.inl (stage,phase,j) : NodeIntervalSite)
    ∀ (setup : NodeIntervalSite → ℕ → ℕ) (swaps : NodeIntervalSite → ℕ) (rate : ℕ),
    ∃ C : ℕ, ∀ host : P → Pr P T Q prime U,
    ScheduledIntervalsRun host intervals entry regs rows fixed results returned aux slots setup swaps →
    600 ≤ rate →
    ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width → c.root.Positive →
      142080^(c.depth+1) ∣ c.root.rows → c.root.beforeH = blocks*prime^(64*c.root.width) →
      c.cutoff < c.node.width → MoveRowRun host (.call entry) fixed returned c
        (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let time := fun i : ℕ => if h : i < nodeChildren5.length then
      cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ⟨i,h⟩) else 0
    ∀ x u (S : Stacks T prime) (parent : NodeIntervalSite → Stacks rowT prime),
    PhaseHeaderSource source cut p S → 0 < p.stageWidth → (∀ h, (headers h).Blank S) →
    ScalarWindowReturn full [] x 0 S S → S.L (aux 0) = [] →
    (∀ j i, S.L (ctr j i) = [] ∧ S.R (ctr j i) = []) →
    (∀ j, SiteMoveReady (rows (site j)) fixed (results (site j)) returned aux slots p rate S (parent (site j))) →
    ∃ z F t y, Exec host code (mk u S) t (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F t (((List.range' (stageChildStart stage+runChildStart phase) Geometry.Moves.localPaid.length).map time).sum+C*((1+swapVolumeRate p.w)*p.cells)) ∧
      ScalarWindowReturn full work y (growth*p.cells) S F ∧
      BorrowedStep stage (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor phase x y

def InvocationCompiler {L G : ℕ} (stage : Fin 9) (phase : StageRun) (states : ℕ)
    (row : Fin rowT ↪ Fin L) (result : Fin (142081+2) ↪ Fin L) (fan : Fin (142081+2) ↪ Fin G)
    (banks : CopyIndex ⊕ MoveIndex → Fin (rowSwapBlock.tapes+35+L) ↪ Fin G) : Prop :=
    let site := fun j => (Sum.inl (stage,phase,j) : NodeIntervalSite)
    let N := rowSwapBlock.tapes+35
    let r := Fin.castAddEmb L (n := N)
    let src := (scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24
    let share := Record.payloadBank src (row rowSource)
    ∀ {H : ℕ} (arena : Fin G ↪ Fin H),
    let n := Copy.lifecycles.length
    ∃ locals : CopyIndex → Fin (142081+2) ↪ Fin (H+n*2),
    (∀ j (i : Fin 2), locals j (i.natAdd 142081) ∉ Set.range (Fin.castAddEmb (n*2))) ∧
    ∀ {T Q : ℕ} {P U : Type} (outer : Fin (H+n*2) ↪ Fin T) (intervals : NodeIntervalSite → Pr P T Q prime U)
      (ports : NodeIntervalSite → Fin N ↪ Fin H) (base : NodeIntervalSite → Fin rowT ↪ Fin H)
      (out : NodeIntervalSite → Fin (142081+2) ↪ Fin H) (fixed : Fin rowT ↪ Fin H)
      (returned : Fin (142081+2) ↪ Fin H) (aux : Fin 2 ↪ Fin H)
      (slots : List (Fin T)) (source : Fin 6 ↪ Fin T) (cut : Fin T) (entry : P),
    let old := (Fin.castAddEmb (n*2)).trans outer
    let place := arena.trans old
    let full := fan.trans place
    let regs := fun j => (ports j).trans old
    let rows := fun j => (base j).trans old
    let results := fun j => (out j).trans old
    let ctr := fun j => ((Fin.natAddEmb 142081 (m := 2)).trans (locals j)).trans outer
    states ≤ Q →
    (∀ j, ports (site j) = (r.trans (banks j)).trans arena ∧
      base (site j) = ((row.trans share).trans (banks j)).trans arena ∧
      out (site j) = ((result.trans share).trans (banks j)).trans arena) →
    (∀ k, k ∉ Set.range (fixed.trans old) → k ∉ Set.range (returned.trans old) → k ∈ slots) →
    (∀ k, k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux → k ∉ Set.range arena) →
    (∀ k, k = cut ∨ k ∈ Set.range source → k ∉ Set.range outer) → cut ≠ source 4 → cut ≠ source 5 →
    ∃ (work : List (Fin T)) (growth : ℕ) (headers : Fin 3 → PhaseHeaderDestinations full) (code : Pr P T Q prime U),
    (∀ i, (headers i).tapes ⊆ Set.range place) ∧
    (∀ k ∈ work, k ∉ Set.range full ∧ (k ∈ Set.range place ∨ ∃ j i, ctr j i = k)) ∧
    (∀ k, k ∉ Set.range arena → old k ∉ Set.range full ∧ old k ∉ work) ∧
    InvocationExecution stage phase intervals entry regs rows (fixed.trans old) results (returned.trans old)
      full (aux.trans old) slots source cut ctr work growth headers code

/-- Construct the three programs on one invocation bank. The dispatcher may
place other sites freely. Its three port maps agree at this invocation. -/
theorem invocationPrograms (stage : Fin 9) (phase : StageRun) {L : ℕ}
    (row : Fin rowT ↪ Fin L) (result : Fin (142081+2) ↪ Fin L) (apart : ∀ j k, row j ≠ result k) :
    let S := CopyIndex ⊕ MoveIndex
    let N := rowSwapBlock.tapes+35
    let src := (scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24
    let share := Record.payloadBank src (row rowSource)
    ∃ (G states : ℕ) (fan : Fin (142081+2) ↪ Fin G) (banks : S → Fin (N+L) ↪ Fin G),
    (∀ j, (∀ k, k ≠ rowSource → banks j (share (row k)) ∉ Set.range fan) ∧
      ∀ k, banks j (share (result k)) ∉ Set.range fan) ∧
    InvocationCompiler stage phase states row result fan banks := by
  classical
  intro S N src share
  let I := fun b => Fin (selectedPhaseSchedule b).1.length
  let site := fun j : S => (Sum.inl (stage,phase,j) : NodeIntervalSite)
  let r := Fin.castAddEmb L (n := N)
  choose mA mB mRate mStates installM using installedScalarPhaseRun stage phase
  obtain ⟨cA,cB,cRate,cStates,installC⟩ := installedCopyPhaseRun stage phase
  let J := CopyIndex ⊕ (I false ⊕ I true)
  let A : J → _ := Sum.elim cA (Sum.elim (mA false) (mA true))
  let B : J → _ := Sum.elim cB (Sum.elim (mB false) (mB true))
  let states : J → ℕ := Sum.elim cStates (Sum.elim (mStates false) (mStates true))
  let cap j := states j+stateCount (FlatCoordinateCleanSchedule.program (A j))+stateCount (FlatCoordinateCleanSchedule.program (B j))
  obtain ⟨G,fan,banks,a,b,placed⟩ := placeInvocationTapeLayout stage phase row result apart A B
  refine ⟨G,∑ j, cap j,fan,banks,?_,?_⟩
  · obtain ⟨_,_,_,_,inside,_,rows,results⟩ := placed (Function.Embedding.refl (Fin G))
    let slot : J → S := Sum.map id (Sum.elim (selectedPhaseIndex false) (selectedPhaseIndex true))
    have privateAt (j : J) :
        (∀ k, k ≠ rowSource → banks (slot j) (share (row k)) ∉ Set.range fan) ∧
        ∀ k, banks (slot j) (share (result k)) ∉ Set.range fan :=
      ⟨fun k hk => (inside j _ (rows j k hk)).1,fun k => (inside j _ (results j k)).1⟩
    intro j
    obtain ⟨e,left,right⟩ := selectedMovePartition
    rcases j with j | j
    · exact privateAt (.inl j)
    · obtain ⟨i,rfl⟩ := e.surjective j
      rcases i with i | i
      · rw [left]; exact privateAt (.inr (.inl i))
      · rw [right]; exact privateAt (.inr (.inr i))
  intro H arena n
  obtain ⟨locals,privateCtr,compileCopy⟩ := installC (fan.trans arena)
  refine ⟨locals,privateCtr,?_⟩
  intro T Q P U outer intervals ports base out fixed returned aux slots source cut entry old place full regs rows results ctr
    room routes covers outside sources tmp saved
  obtain ⟨left,right,headers,layout,inside,disjoint,rowIn,outIn⟩ := placed place
  let slot : J → S := Sum.map id (Sum.elim (selectedPhaseIndex false) (selectedPhaseIndex true))
  let enter j := (a j).trans place
  let leave j := (b j).trans place
  have portEq j : r.trans ((banks j).trans place) = regs (site j) := by
    change _ = (ports (site j)).trans old
    rw [(routes j).1]; rfl
  have rowEq j : (row.trans share).trans ((banks j).trans place) = rows (site j) := by
    change _ = (base (site j)).trans old
    rw [(routes j).2.1]; rfl
  have outEq j : (result.trans share).trans ((banks j).trans place) = results (site j) := by
    change _ = (out (site j)).trans old
    rw [(routes j).2.2]; rfl
  let work j := scalarWindowWork (enter j) (leave j) (regs (site (slot j))) (rows (site (slot j))) (results (site (slot j))) full
  let rawPorts j := r.trans ((banks (slot j)).trans place)
  let rawRow j := (row.trans share).trans ((banks (slot j)).trans place)
  let rawOut j := (result.trans share).trans ((banks (slot j)).trans place)
  let rawWork j := scalarWindowWork (enter j) (leave j) (rawPorts j) (rawRow j) (rawOut j) full
  have workEq j : rawWork j = work j := by
    change scalarWindowWork _ _ (r.trans _) ((row.trans share).trans _) ((result.trans share).trans _) _ = _
    rw [portEq,rowEq,outEq]
  change ∀ j k, k ∈ rawWork j → k ∉ Set.range full ∧ k ∈ Set.range place at inside
  change ∀ i j, i ≠ j → (rawWork i).Disjoint (rawWork j) at disjoint
  change ∀ j k, k ≠ rowSource → rawRow j k ∈ rawWork j at rowIn
  change ∀ j k, rawOut j k ∈ rawWork j at outIn
  change ∀ j, SiteBasisLayout (A j) (B j) (enter j) (leave j) (rawPorts j) (rawRow j) (rawOut j) full _ at layout
  change ∀ {m : ℕ} (part : Fin m ↪ J), ∃ headers : PhaseHeaderLayout (A ∘ part) (B ∘ part)
    (fun i => enter (part i)) (fun i => leave (part i)) (fun i => rawPorts (part i))
    (fun i => rawRow (part i)) (fun i => rawOut (part i)) full, ∀ j k, headers.bank j k ∈ Set.range place at headers
  have pr j : rawPorts j = regs (site (slot j)) := portEq _
  have rr j : rawRow j = rows (site (slot j)) := rowEq _
  have ro j : rawOut j = results (site (slot j)) := outEq _
  simp only [workEq] at inside disjoint
  simp only [workEq,rr] at rowIn
  simp only [workEq,ro] at outIn
  simp only [pr,rr,ro] at layout
  rw [funext pr,funext rr,funext ro] at headers
  have common k (hk : k ∈ Set.range (fixed.trans old) ∨ k ∈ Set.range (returned.trans old) ∨ k ∈ Set.range (aux.trans old)) :
      k ∉ Set.range full ∧ ∀ j, k ∉ work j := by
    have miss : k ∉ Set.range place := by
      rintro ⟨l,rfl⟩
      rcases hk with ⟨i,eq⟩ | ⟨i,eq⟩ | ⟨i,eq⟩
      · exact outside _ (Or.inl ⟨i,rfl⟩) ⟨l,(old.injective eq).symm⟩
      · exact outside _ (Or.inr (Or.inl ⟨i,rfl⟩)) ⟨l,(old.injective eq).symm⟩
      · exact outside _ (Or.inr (Or.inr ⟨i,rfl⟩)) ⟨l,(old.injective eq).symm⟩
    exact ⟨fun ⟨i,eq⟩ => miss ⟨fan i,eq⟩,fun j used => miss (inside j k used).2⟩
  have capacity j : states j ≤ Q ∧ stateCount (FlatCoordinateCleanSchedule.program (A j)) ≤ Q ∧
      stateCount (FlatCoordinateCleanSchedule.program (B j)) ≤ Q := by
    have bound := (Finset.single_le_sum (f := cap) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans room
    dsimp only [cap] at bound
    omega
  let c : CopyIndex ↪ J := ⟨Sum.inl,Sum.inl_injective⟩
  obtain ⟨ch,cInside⟩ := headers c
  have miss {k} (hk : k = cut ∨ k ∈ Set.range source) {l} (hl : l ∈ Set.range place) : l ≠ k :=
    fun eq => by
      obtain ⟨q,rfl⟩ := hl
      exact sources _ hk ⟨_,eq⟩
  obtain ⟨copy,copyRun⟩ := compileCopy outer intervals (fun i => (a (c i)).trans arena) (fun i => (b (c i)).trans arena)
    ports base fixed out returned aux slots entry covers (fun i => layout (c i))
    (fun i j ne => disjoint (c i) (c j) (c.injective.ne ne)) (fun i => rowIn (c i)) (fun i => outIn (c i))
    (fun k hk => ⟨(common k hk).1,fun i => (common k hk).2 (c i)⟩) (fun i => capacity (c i))
    ch source cut (fun j l k => miss (Or.inr ⟨k,rfl⟩) (cInside j l)) (fun j l => miss (Or.inl rfl) (cInside j l)) tmp saved
  let pre : I false ↪ J := ⟨fun i => Sum.inr (Sum.inl i),fun _ _ eq => Sum.inl.inj (Sum.inr.inj eq)⟩
  let post : I true ↪ J := ⟨fun i => Sum.inr (Sum.inr i),fun _ _ eq => Sum.inr.inj (Sum.inr.inj eq)⟩
  let part : (z : Bool) → I z ↪ J := fun z => match z with | false => pre | true => post
  have build (z : Bool) : ∃ (dest : PhaseHeaderDestinations full) (code : Pr P T Q prime U) (scalar : I z → ℕ),
      dest.tapes ⊆ Set.range place ∧
      InstalledScalarPhaseExecution stage phase z intervals entry regs rows (fixed.trans old) results (returned.trans old)
        full (aux.trans old) slots source cut (fun i => work (part z i)) (mRate z) scalar dest.Blank code := by
    cases z with
    | false =>
      obtain ⟨mh,mInside⟩ := headers (part false)
      obtain ⟨code,scalar,run⟩ := installM false intervals (fun i => enter (part false i)) (fun i => leave (part false i))
        regs rows results (fixed.trans old) (returned.trans old) full (aux.trans old) slots entry covers
        (fun i => layout (part false i)) (fun i j ne => disjoint (part false i) (part false j) ((part false).injective.ne ne))
        (fun i => rowIn (part false i)) (fun i => outIn (part false i))
        (fun k hk => ⟨(common k hk).1,fun i => (common k hk).2 (part false i)⟩) (fun i => capacity (part false i))
        mh source cut (fun j l k => miss (Or.inr ⟨k,rfl⟩) (mInside j l)) (fun j l => miss (Or.inl rfl) (mInside j l)) tmp saved
      exact ⟨mh.destinations,code,scalar,fun _ ⟨j,k,_,eq⟩ => eq ▸ mInside j k,run⟩
    | true =>
      obtain ⟨mh,mInside⟩ := headers (part true)
      obtain ⟨code,scalar,run⟩ := installM true intervals (fun i => enter (part true i)) (fun i => leave (part true i))
        regs rows results (fixed.trans old) (returned.trans old) full (aux.trans old) slots entry covers
        (fun i => layout (part true i)) (fun i j ne => disjoint (part true i) (part true j) ((part true).injective.ne ne))
        (fun i => rowIn (part true i)) (fun i => outIn (part true i))
        (fun k hk => ⟨(common k hk).1,fun i => (common k hk).2 (part true i)⟩) (fun i => capacity (part true i))
        mh source cut (fun j l k => miss (Or.inr ⟨k,rfl⟩) (mInside j l)) (fun j l => miss (Or.inl rfl) (mInside j l)) tmp saved
      exact ⟨mh.destinations,code,scalar,fun _ ⟨j,k,_,eq⟩ => eq ▸ mInside j k,run⟩
  choose dest move scalar destInside moveRun using build
  let h : Fin 3 → PhaseHeaderDestinations full := ![dest false,ch.destinations,dest true]
  change ((List.finRange _).flatMap (fun i => rawWork (pre i))).Disjoint
    ((List.finRange _).flatMap (fun i => rawWork (c i))) at left
  change (((List.finRange _).flatMap (fun i => rawWork (pre i)))++((List.finRange _).flatMap (fun i => rawWork (c i)))).Disjoint
    ((List.finRange _).flatMap (fun i => rawWork (post i))) at right
  rw [funext workEq] at left right
  let sw := fun z i => work (part z i)
  let cw := fun i => work (c i)
  let copyWork := fun i => cw i++(List.finRange 2).map (ctr i)
  let before := (List.finRange _).flatMap (sw false)
  let mid := (List.finRange _).flatMap copyWork
  let after := (List.finRange _).flatMap (sw true)
  refine ⟨(before++mid)++after,(List.ofFn (scalar false)).sum+(List.ofFn (scalar true)).sum,h,
    (move false).seq (copy.seq (move true)),?_⟩
  constructor
  · intro i
    fin_cases i
    · exact destInside false
    · exact fun _ ⟨j,k,_,eq⟩ => eq ▸ cInside j k
    · exact destInside true
  have footprint : ∀ k ∈ (before++mid)++after, k ∉ Set.range full ∧
      (k ∈ Set.range place ∨ ∃ j i, ctr j i = k) := by
    intro k used
    have localWork {j} (used : k ∈ work j) :
        k ∉ Set.range full ∧ (k ∈ Set.range place ∨ ∃ j i, ctr j i = k) :=
      ⟨(inside j k used).1, Or.inl (inside j k used).2⟩
    rcases List.mem_append.mp used with earlier | later
    · rcases List.mem_append.mp earlier with firstPhase | copyPhase
      · obtain ⟨j,_,used⟩ := List.mem_flatMap.mp firstPhase
        exact localWork (j := pre j) used
      · obtain ⟨j,_,used⟩ := List.mem_flatMap.mp copyPhase
        rcases List.mem_append.mp used with used | control
        · exact localWork (j := c j) used
        · obtain ⟨i,_,eq⟩ := List.mem_map.mp control
          subst k
          exact ⟨fun ⟨v,e⟩ => privateCtr j i ⟨arena (fan v),outer.injective e⟩,
            Or.inr ⟨j,i,rfl⟩⟩
    · obtain ⟨j,_,used⟩ := List.mem_flatMap.mp later
      exact localWork (j := post j) used
  refine ⟨footprint,?_,?_⟩
  · intro k outside
    have off : old k ∉ Set.range place := fun ⟨v,eq⟩ => outside ⟨v,old.injective eq⟩
    refine ⟨fun ⟨v,eq⟩ => off ⟨fan v,eq⟩,?_⟩
    intro used
    rcases (footprint _ used).2 with inside | ⟨j,i,eq⟩
    · exact off inside
    · exact privateCtr j i ⟨k,outer.injective eq.symm⟩
  apply runInvocationPhases stage phase intervals entry regs rows (fixed.trans old) results (returned.trans old)
    full (aux.trans old) slots source cut sw cw copyWork mRate scalar cRate ctr h move copy
    (fun z => by cases z <;> exact moveRun _) copyRun place (fun _ => rfl) left right
  · intro k used
    have held {m} (f : Fin m → J) (mem : k ∈ (List.finRange m).flatMap (fun i => work (f i))) : k ∉ Set.range full ∧ k ∈ Set.range place := by
      obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp mem
      exact inside (f i) k hi
    rcases List.mem_append.mp used with earlier | later
    · exact (List.mem_append.mp earlier).elim (held pre) (held c)
    · exact held post later
  · rintro j i ⟨k,eq⟩
    exact privateCtr j i ⟨arena k,outer.injective eq⟩
  · exact fun i => ⟨fan i,rfl⟩
  · intro k hk
    have offOuter (hk : k ∉ Set.range outer) : k ∉ Set.range place ∧ ∀ j i, ctr j i ≠ k :=
      ⟨fun ⟨l,eq⟩ => hk ⟨_,eq⟩,fun j i eq => hk ⟨_,eq⟩⟩
    have offOld {l : Fin H} (hl : l ∈ Set.range fixed ∨ l ∈ Set.range returned ∨ l ∈ Set.range aux)
        (eq : old l = k) : k ∉ Set.range place ∧ ∀ j i, ctr j i ≠ k := by
      subst k
      exact ⟨fun ⟨v,e⟩ => outside _ hl ⟨v,old.injective e⟩,
        fun j i e => privateCtr j i ⟨l,outer.injective e.symm⟩⟩
    have sep : k ∉ Set.range place ∧ ∀ j i, ctr j i ≠ k := by
      rcases hk with cutAt | srcAt | ⟨l,eq⟩ | ⟨l,eq⟩ | ⟨l,eq⟩
      · exact offOuter (sources _ (Or.inl cutAt))
      · exact offOuter (sources _ (Or.inr srcAt))
      · exact offOld (Or.inl ⟨l,rfl⟩) eq
      · exact offOld (Or.inr (Or.inl ⟨l,rfl⟩)) eq
      · exact offOld (Or.inr (Or.inr ⟨l,rfl⟩)) eq
    refine ⟨?_,fun ⟨l,eq⟩ => sep.1 ⟨fan l,eq⟩,sep.2⟩
    intro used
    rcases List.mem_append.mp used with mem | mem
    · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp mem
      exact sep.1 (inside (pre j) k hj).2
    · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp mem
      exact sep.1 (inside (c j) k hj).2
  · intro j
    exact ⟨fun k hk => List.mem_flatMap.mpr ⟨j,List.mem_finRange _,rowIn (c j) k hk⟩,
      fun k => List.mem_flatMap.mpr ⟨j,List.mem_finRange _,outIn (c j) k⟩⟩
  · intro j
    exact ⟨fun k hk => List.mem_flatMap.mpr ⟨j,List.mem_finRange _,rowIn (post j) k hk⟩,
      fun k => List.mem_flatMap.mpr ⟨j,List.mem_finRange _,outIn (post j) k⟩⟩

/-- All invocations of a stage share their scalar bank. Each other
invocation lies outside the private rows and results of a given site. -/
theorem stageInvocationBanks (stage : Fin 9) {L : ℕ} (row : Fin rowT ↪ Fin L)
    (result : Fin (142081+2) ↪ Fin L) (apart : ∀ j k, row j ≠ result k) :
    let N := rowSwapBlock.tapes+35
    let src := (scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24
    let share := Record.payloadBank src (row rowSource)
    ∃ (G states : StageRun → ℕ) (fan : ∀ i, Fin (142081+2) ↪ Fin (G i))
      (banks : ∀ i, CopyIndex ⊕ MoveIndex → Fin (N+L) ↪ Fin (G i))
      (H : ℕ) (shared : Fin (142081+2) ↪ Fin H) (arena : ∀ i, Fin (G i) ↪ Fin H),
      (∀ i, InvocationCompiler stage i (states i) row result (fan i) (banks i)) ∧
      (∀ i k, arena i (fan i k) = shared k) ∧
      ∀ i m, m ≠ i → ∀ j,
        (∀ k, k ≠ rowSource → arena i (banks i j (share (row k))) ∉ Set.range (arena m)) ∧
        ∀ k, arena i (banks i j (share (result k))) ∉ Set.range (arena m) := by
  classical
  intro N src share
  choose G states fan banks privateSite compile using fun i => invocationPrograms stage i row result apart
  obtain ⟨H,shared,arena,owner,_,_,separate⟩ := copyWindowBanks G fan
  refine ⟨G,states,fan,banks,H,shared,arena,compile,owner,?_⟩
  intro i m ne j
  have off (k : Fin (G i)) (privateTape : k ∉ Set.range (fan i)) : arena i k ∉ Set.range (arena m) :=
    fun ⟨v,eq⟩ => (separate i k (fun h e => privateTape ⟨h,e⟩)).2 m ne v eq
  exact ⟨fun k hk => off _ ((privateSite i j).1 k hk),fun k => off _ ((privateSite i j).2 k)⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
