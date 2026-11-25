module

public import IntegerMultBounds.MathlibTM2.M6.BitNodeInvocationLayout
public import IntegerMultBounds.MathlibTM2.M6.BitInvocationSweep

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

theorem compileInvocationStage {L : ℕ} {G : StageRun → ℕ} (stage : Fin 9) (states : StageRun → ℕ)
    (row : Fin rowT ↪ Fin L) (result : Fin (142081+2) ↪ Fin L) (fan : ∀ i, Fin (142081+2) ↪ Fin (G i))
    (banks : ∀ i, CopyIndex ⊕ MoveIndex → Fin (rowSwapBlock.tapes+35+L) ↪ Fin (G i))
    (compile : ∀ i, InvocationCompiler stage i (states i) row result (fan i) (banks i)) :
    let site := fun i j => (Sum.inl (stage,i,j) : NodeIntervalSite)
    let N := rowSwapBlock.tapes+35
    let r := Fin.castAddEmb L (n := N)
    let src := (scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24
    let share := Record.payloadBank src (row rowSource)
    ∀ {H : ℕ} (arena : ∀ i, Fin (G i) ↪ Fin H) (shared : Fin (142081+2) ↪ Fin H), (∀ i, (fan i).trans (arena i) = shared) →
    let n := Copy.lifecycles.length
    ∀ {T Q : ℕ} {P U : Type} (outer : Fin (H+n*2) ↪ Fin T) (intervals : NodeIntervalSite → Pr P T Q prime U)
      (ports : NodeIntervalSite → Fin N ↪ Fin H) (base : NodeIntervalSite → Fin rowT ↪ Fin H)
      (out : NodeIntervalSite → Fin (142081+2) ↪ Fin H) (fixed : Fin rowT ↪ Fin H)
      (returned : Fin (142081+2) ↪ Fin H) (aux : Fin 2 ↪ Fin H)
      (slots : List (Fin T)) (source : Fin 6 ↪ Fin T) (cut : Fin T) (entry : P),
    let old := (Fin.castAddEmb (n*2)).trans outer
    let full := shared.trans old
    let regs := fun j => (ports j).trans old
    let rows := fun j => (base j).trans old
    let results := fun j => (out j).trans old
    (∀ i, states i ≤ Q) →
    (∀ i j, ports (site i j) = (r.trans (banks i j)).trans (arena i) ∧
      base (site i j) = ((row.trans share).trans (banks i j)).trans (arena i) ∧
      out (site i j) = ((result.trans share).trans (banks i j)).trans (arena i)) →
    (∀ k, k ∉ Set.range (fixed.trans old) → k ∉ Set.range (returned.trans old) → k ∈ slots) →
    (∀ k, k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux → ∀ m, k ∉ Set.range (arena m)) →
    (∀ k, k = cut ∨ k ∈ Set.range source → k ∉ Set.range outer) → cut ≠ source 4 → cut ≠ source 5 →
    (∀ i m, m ≠ i → ∀ j, (∀ k, k ≠ rowSource → base (site i j) k ∉ Set.range (arena m)) ∧
      ∀ k, out (site i j) k ∉ Set.range (arena m)) →
    ∃ (ctr : StageRun → CopyIndex → Fin 2 ↪ Fin T) (work : StageRun → List (Fin T))
      (growth : StageRun → ℕ) (headers : StageRun → Fin 3 → PhaseHeaderDestinations full)
      (code : StageRun → Pr P T Q prime U),
      (∀ i h, (headers i h).tapes ⊆ Set.range ((arena i).trans old)) ∧
      StageExecution stage intervals entry regs rows (fixed.trans old) results (returned.trans old)
        full (aux.trans old) slots source cut ctr work growth headers code := by
  intro site N r src share H arena shared owner n T Q P U outer intervals ports base out fixed returned aux
    slots source cut entry old full regs rows results room routes covers common sources tmp saved separate
  choose ctr work growth headers code headerTapes off controls ext away run using fun i =>
    InvocationCompiler.onStage stage i (states i) row result (fan i) (banks i) (compile i) (arena i) shared (owner i)
      outer intervals ports base out fixed returned aux slots source cut entry (room i) (routes i)
      covers (fun k hk => common k hk i) sources tmp saved
  refine ⟨ctr,work,growth,headers,code,headerTapes,?_⟩
  apply runInvocationStage stage intervals entry regs rows (fixed.trans old) results (returned.trans old)
    full (aux.trans old) slots source cut ctr work growth headers code run off controls
    (fun k hk => ⟨(ext (0,0) k hk).1,fun i => (ext i k hk).2⟩)
  exact stageInvocationRows old arena full work stage base out fixed returned aux away separate common

/-- Choose one node directory and state capacity for all nine stage sweeps.
The compiler accepts the outer embedding and frame slots returned by the
interval installer. -/
theorem nodeStagePrograms {L : ℕ} (row : Fin rowT ↪ Fin L) (result : Fin (142081+2) ↪ Fin L)
    (apart : ∀ j k, row j ≠ result k) :
    let N := rowSwapBlock.tapes+35
    let C := Copy.lifecycles.length*2
    let B := rowT+((142081+2)+2)
    let share := Record.payloadBank ((scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24) (row rowSource)
    ∃ (T states : ℕ) (place : NodeIntervalSite → Fin (N+L) ↪ Fin T)
      (shared : Fin 9 → Fin (142081+2) ↪ Fin T),
    let pad := Fin.castAddEmb B (n := T)
    let localSite := fun j => (place j).trans pad
    let priv := Fin.natAddEmb T (m := B)
    let fixed := (Fin.castAddEmb ((142081+2)+2) (n := rowT)).trans priv
    let rest := (Fin.natAddEmb rowT (m := (142081+2)+2)).trans priv
    let returned := (Fin.castAddEmb 2 (n := 142081+2)).trans rest
    let aux := (Fin.natAddEmb (142081+2) (m := 2)).trans rest
    ∀ {P U : Type} {Q Z : ℕ} (outer : Fin ((T+B)+C) ↪ Fin Z) (intervals : NodeIntervalSite → Pr P Z Q prime U)
      (slots : List (Fin Z)) (source : Fin 6 ↪ Fin Z) (cut : Fin Z) (entry : P),
    let old := (Fin.castAddEmb C).trans outer
    states ≤ Q → (∀ k, k ∉ Set.range (fixed.trans old) → k ∉ Set.range (returned.trans old) → k ∈ slots) →
    (∀ k, k = cut ∨ k ∈ Set.range source → k ∉ Set.range outer) → cut ≠ source 4 → cut ≠ source 5 →
    ∀ stage, let full := ((shared stage).trans pad).trans old
    ∃ (ctr : StageRun → CopyIndex → Fin 2 ↪ Fin Z) (work : StageRun → List (Fin Z))
      (growth : StageRun → ℕ) (headers : StageRun → Fin 3 → PhaseHeaderDestinations full)
      (code : StageRun → Pr P Z Q prime U),
      (∀ i h, (headers i h).tapes ⊆ Set.range (pad.trans old)) ∧
      StageExecution stage intervals entry (fun j => ((Fin.castAddEmb L).trans (localSite j)).trans old)
        (fun j => ((row.trans share).trans (localSite j)).trans old) (fixed.trans old)
        (fun j => ((result.trans share).trans (localSite j)).trans old) (returned.trans old)
        full (aux.trans old) slots source cut ctr work growth headers code := by
  classical
  intro N C B share
  obtain ⟨T,place,shared,G,states,fan,arena,banks,compile,owner,route,separate⟩ := nodeInvocationLayout row result apart
  refine ⟨T,∑ s, ∑ i, states s i,place,shared,?_⟩
  intro pad localSite priv fixed rest returned aux P U Q Z outer intervals slots source cut entry old room covers
    sources tmp saved stage full
  let localArena i := (arena stage i).trans pad
  have off (k : Fin B) (i) : priv k ∉ Set.range (localArena i) := by
    rintro ⟨v,e⟩
    have h := congrArg Fin.val e
    change ((arena stage i) v).val = T+k.val at h
    omega
  have fits i : states stage i ≤ Q :=
    (Finset.single_le_sum (f := states stage) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      ((Finset.single_le_sum (f := fun s => ∑ j, states s j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ stage)).trans room)
  obtain ⟨ctr,work,growth,headers,code,inside,run⟩ := compileInvocationStage stage (states stage) row result
    (fan stage) (banks stage) (compile stage) localArena ((shared stage).trans pad)
    (fun i => congrArg (fun e => Function.Embedding.trans e pad) (owner stage i)) outer intervals
    (fun j => (Fin.castAddEmb L).trans (localSite j)) (fun j => (row.trans share).trans (localSite j))
    (fun j => (result.trans share).trans (localSite j)) fixed returned aux slots source cut entry fits
    (fun i j => by dsimp only [localSite]; rw [route]; exact ⟨rfl,rfl,rfl⟩) covers
    (fun k hk m => by
      rcases hk with ⟨l,rfl⟩ | ⟨l,rfl⟩ | ⟨l,rfl⟩ <;> exact off _ m)
    sources tmp saved (fun i m ne j => by
      have lift {k : Fin T} (h : k ∉ Set.range (arena stage m)) : pad k ∉ Set.range (localArena m) :=
        fun ⟨v,e⟩ => h ⟨v,pad.injective e⟩
      exact ⟨fun k hk => lift ((separate stage i m ne j).1 k hk),fun k => lift ((separate stage i m ne j).2 k)⟩)
  refine ⟨ctr,work,growth,headers,code,?_,run⟩
  intro i h k used
  obtain ⟨v,rfl⟩ := inside i h used
  exact ⟨arena stage i v,rfl⟩

def DispatchedStageRun {Z Q : ℕ} {P U : Type} (stage : Fin 9)
    (host : Option P → Pr (Option P) Z Q prime U) (fixed : Fin rowT ↪ Fin Z)
    (returned full : Fin (142081+2) ↪ Fin Z) (aux : Fin 2 ↪ Fin Z) (slots : List (Fin Z))
    (rows : NodeIntervalSite → Fin rowT ↪ Fin Z) (results : NodeIntervalSite → Fin (142081+2) ↪ Fin Z)
    (source : Fin 6 ↪ Fin Z) (cut : Fin Z) (ctr : StageRun → CopyIndex → Fin 2 ↪ Fin Z)
    (work : StageRun → List (Fin Z)) (growth : StageRun → ℕ) (headers : StageRun → Fin 3 → PhaseHeaderDestinations full)
    (code : StageRun → Pr (Option P) Z Q prime U) (rate fee : ℕ) : Prop :=
    let site := fun i j => (Sum.inl (stage,i,j) : NodeIntervalSite)
    600 ≤ rate →
    ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width → c.root.Positive →
      142080^(c.depth+1) ∣ c.root.rows → c.root.beforeH = blocks*prime^(64*c.root.width) →
      c.cutoff < c.node.width → MoveRowRun host (.call none) fixed returned c
        (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let time := fun i : ℕ => if h : i < nodeChildren5.length then
      cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ⟨i,h⟩) else 0
    ∀ x u (S : Stacks Z prime) (parent : NodeIntervalSite → Stacks rowT prime),
    PhaseHeaderSource source cut p S → 0 < p.stageWidth → (∀ i h, (headers i h).Blank S) →
    ScalarWindowReturn full [] x 0 S S → S.L (aux 0) = [] →
    (∀ m j i, S.L (ctr m j i) = [] ∧ S.R (ctr m j i) = []) →
    (∀ i j, SiteMoveReady (rows (site i j)) fixed (results (site i j)) returned aux slots p rate S (parent (site i j))) →
    ∃ z F t y, Exec host (Prog.seqList (stageRuns.map code)) (mk u S) t (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F t ((((List.range' (stageChildStart stage)
        (stageRuns.flatMap (fun _ => Geometry.Moves.localPaid)).length).map time).sum+fee*((1+swapVolumeRate p.w)*p.cells))+1) ∧
      ScalarWindowReturn full (stageRuns.flatMap work) y ((stageRuns.map (fun i => growth i*p.cells)).sum) S F ∧
      stageRuns.foldr (fun i next a => ∃ b, BorrowedStep stage (p.w+1) ((prime^(p.w+1))^112*p.B)
        p.stageFactor i a b ∧ next b) (fun a => a = y) x

/-- All nine stage sweeps execute on the installed recursive interval table. -/
theorem dispatchedNodeStages {W U : Type} {L : ℕ} (row : Fin rowT ↪ Fin L)
    (result : Fin (142081+2) ↪ Fin L) (apart : ∀ j k, row j ≠ result k) :
    ∃ states : ℕ, ∀ Q, states ≤ Q →
    ∃ (Z k : ℕ) (fixed : Fin rowT ↪ Fin Z) (returned : Fin (142081+2) ↪ Fin Z)
      (aux : Fin 2 ↪ Fin Z) (source : Fin 6 ↪ Fin Z) (cut : Fin Z) (archive : Fin 8 ↪ Fin Z)
      (rows : NodeIntervalSite → Fin rowT ↪ Fin Z) (results : NodeIntervalSite → Fin (142081+2) ↪ Fin Z)
      (shared : Fin 9 → Fin (142081+2) ↪ Fin Z) (framePorts : Fin k ↪ Fin Z),
    (∀ i h, fixed i ≠ archive h) ∧ (∀ j i h, rows j i ≠ archive h) ∧
    (∀ j i h, results j i ≠ archive h) ∧ (∀ s i h, shared s i ≠ archive h) ∧
    (∀ h, archive h ≠ cut ∧ ∀ j, archive h ≠ source j) ∧
    let Label := Option ((NodeIntervalSite ⊕ W) ⊕ (Fin k × Bool))
    let ProgramType := Pr Label Z Q prime U
    let slots := frameSlots framePorts
    let frame := fun f : Fin k × Bool => some (Sum.inr f) (α := (NodeIntervalSite ⊕ W) ⊕ (Fin k × Bool))
    let child : ProgramType := ((.call none) : ProgramType).seq (clearWorkTapes slots)
    ∃ (routes : NodeIntervalSite → ProgramType) (ctr : Fin 9 → StageRun → CopyIndex → Fin 2 ↪ Fin Z)
      (work : Fin 9 → StageRun → List (Fin Z)) (growth : Fin 9 → StageRun → ℕ)
      (headers : ∀ s, StageRun → Fin 3 → PhaseHeaderDestinations (shared s)) (code : Fin 9 → StageRun → ProgramType),
    ∀ stage rate, ∃ fee : ℕ, ∀ (wide band : ProgramType) (workers : W → ProgramType),
    let host : Label → ProgramType := fun l => l.elim (recursiveBandDispatch (rowCompare.trans fixed) wide band)
      (Sum.elim (Sum.elim routes workers) (frameProcedure framePorts frame child))
    let full := shared stage
    DispatchedStageRun stage host fixed returned full aux slots rows results source cut (ctr stage)
      (work stage) (growth stage) (headers stage) (code stage) rate fee := by
  classical
  obtain ⟨T,states,place,shared,compile⟩ := nodeStagePrograms row result apart
  let q := 7+(CyclicRowCycle.states 142080+5)+4
  refine ⟨max states (max (q+q) rowSwapBlock.states),?_⟩
  intro Q room
  have cap := (le_max_right _ _).trans room
  obtain ⟨outer,off,k,framePorts,covers,routes,intervals,setup,swaps,table⟩ :=
    installInvocationDirectory (W := W) (U := U) 15 row result apart place ((le_max_left _ _).trans cap) ((le_max_right _ _).trans cap)
  let C := Copy.lifecycles.length*2
  let B := rowT+((142081+2)+2)
  let extra := (Fin.natAddEmb (T+C) (m := 15)).trans (Fin.castAddEmb B)
  let words := (Fin.castAddEmb 8 (n := 7)).trans extra
  let archive := (Fin.natAddEmb 7 (m := 8)).trans extra
  let source := (Fin.castAddEmb 1 (n := 6)).trans words
  let cut := words 6
  have outside k (hk : k = cut ∨ k ∈ Set.range source) : k ∉ Set.range outer := by
    rcases hk with rfl | ⟨i,rfl⟩
    · exact off ((6 : Fin 7).castAdd 8)
    · exact off ((i.castAdd 1).castAdd 8)
  choose ctr work growth headers code headTapes run using compile outer intervals (frameSlots framePorts)
    source cut none ((le_max_left _ _).trans room) (fun k hf hr => (covers k).2 ⟨hf,hr⟩)
    outside (words.injective.ne (by decide)) (words.injective.ne (by decide))
  let old := (Fin.castAddEmb C).trans outer
  let priv := Fin.natAddEmb T (m := B)
  let rest := (Fin.natAddEmb rowT (m := (142081+2)+2)).trans priv
  let site j := (place j).trans (Fin.castAddEmb B)
  let N := rowSwapBlock.tapes+35
  let payload := Record.payloadBank ((scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24) (row rowSource)
  refine ⟨_,k,((Fin.castAddEmb ((142081+2)+2)).trans priv).trans old,((Fin.castAddEmb 2).trans rest).trans old,
    ((Fin.natAddEmb (142081+2)).trans rest).trans old,source,cut,archive,fun j => ((row.trans payload).trans (site j)).trans old,
    fun j => ((result.trans payload).trans (site j)).trans old,fun s => ((shared s).trans (Fin.castAddEmb B)).trans old,framePorts,?_,?_,?_,?_,?_,routes,ctr,work,growth,headers,code,?_⟩
  · intro i h eq
    exact off (h.natAdd 7) ⟨_,eq⟩
  · intro j i h eq
    exact off (h.natAdd 7) ⟨_,eq⟩
  · intro j i h eq
    exact off (h.natAdd 7) ⟨_,eq⟩
  · intro s i h eq
    exact off (h.natAdd 7) ⟨_,eq⟩
  · intro h
    have disjoint (j : Fin 7) : archive h ≠ words j := by
      intro eq
      have e := congrArg Fin.val (extra.injective eq)
      change 7+h.val = j.val at e
      omega
    exact ⟨disjoint 6,fun j => disjoint (j.castAdd 1)⟩
  intro stage rate
  obtain ⟨fee,execute⟩ := run stage setup swaps rate
  exact ⟨fee,fun wide band workers => execute _ (table wide band workers)⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
