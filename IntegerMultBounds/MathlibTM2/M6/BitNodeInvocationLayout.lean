module

public import IntegerMultBounds.MathlibTM2.M6.BitInvocationPrograms

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

/-- Put all nine stage arenas and every idle site's bank in the same
interval directory. Within a stage, the dispatcher uses exactly the bank
selected by that invocation's compiler. -/
theorem nodeInvocationLayout {L : ℕ} (row : Fin rowT ↪ Fin L)
    (result : Fin (142081+2) ↪ Fin L) (apart : ∀ j k, row j ≠ result k) :
    let N := rowSwapBlock.tapes+35
    let src := (scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24
    let share := Record.payloadBank src (row rowSource)
    ∃ (T : ℕ) (place : NodeIntervalSite → Fin (N+L) ↪ Fin T)
      (shared : Fin 9 → Fin (142081+2) ↪ Fin T)
      (G states : Fin 9 → StageRun → ℕ) (fan : ∀ s i, Fin (142081+2) ↪ Fin (G s i))
      (arena : ∀ s i, Fin (G s i) ↪ Fin T)
      (banks : ∀ s i, CopyIndex ⊕ MoveIndex → Fin (N+L) ↪ Fin (G s i)),
      (∀ s i, InvocationCompiler s i (states s i) row result (fan s i) (banks s i)) ∧
      (∀ s i, (fan s i).trans (arena s i) = shared s) ∧
      (∀ s i j, place (.inl (s,i,j)) = (banks s i j).trans (arena s i)) ∧
      ∀ s i m, m ≠ i → ∀ j,
        (∀ k, k ≠ rowSource → place (.inl (s,i,j)) (share (row k)) ∉ Set.range (arena s m)) ∧
        ∀ k, place (.inl (s,i,j)) (share (result k)) ∉ Set.range (arena s m) := by
  classical
  intro N src share
  choose G states fan banks H shared arena compile owner separate using fun s => stageInvocationBanks s row result apart
  let Index := Fin 9 ⊕ (Fin 9 × Fin idleCopies.length)
  let size : Index → ℕ := Sum.elim H (fun _ => N+L)
  let Tape := (j : Index) × Fin (size j)
  let embed (j : Index) : Fin (size j) ↪ Fin (Fintype.card Tape) :=
    (⟨fun k => (⟨j,k⟩ : Tape),fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩ : Fin (size j) ↪ Tape).trans
      (Fintype.equivFin Tape).toEmbedding
  let outer s i := (arena s i).trans (embed (.inl s))
  let place : NodeIntervalSite → Fin (N+L) ↪ Fin (Fintype.card Tape)
    | .inl (s,i,j) => (banks s i j).trans (outer s i)
    | .inr j => embed (.inr j)
  refine ⟨_,place,fun s => (shared s).trans (embed (.inl s)),G,states,fan,outer,banks,compile,?_,
    fun _ _ _ => rfl,?_⟩
  · intro s i
    apply Function.Embedding.ext
    intro k
    exact congrArg (embed (.inl s)) (owner s i k)
  · intro s i m ne j
    have lift {k : Fin (H s)} (off : k ∉ Set.range (arena s m)) :
        embed (.inl s) k ∉ Set.range (outer s m) :=
      fun ⟨v,eq⟩ => off ⟨v,(embed (.inl s)).injective eq⟩
    exact ⟨fun k hk => lift ((separate s i m ne j).1 k hk),fun k => lift ((separate s i m ne j).2 k)⟩

/-- Match the invocation compiler's allocation order to the interval
dispatcher. Header sources occupy the seven tapes between counters and
recursive registers, outside every compiled invocation. -/
theorem invocationDispatcherPorts (T B C E : ℕ) :
    let caller := Fin.castAddEmb B (n := T+C+E)
    let directory := ((Fin.castAddEmb C (n := T)).trans (Fin.castAddEmb E)).trans caller
    let counters := ((Fin.natAddEmb T (m := C)).trans (Fin.castAddEmb E)).trans caller
    let source := (Fin.natAddEmb (T+C) (m := E)).trans caller
    let recursive := Fin.natAddEmb (T+C+E) (m := B)
    ∃ outer : Fin ((T+B)+C) ↪ Fin ((T+C+E)+B),
      (∀ i : Fin T, outer ((i.castAdd B).castAdd C) = directory i) ∧
      (∀ i : Fin B, outer ((i.natAdd T).castAdd C) = recursive i) ∧
      (∀ i : Fin C, outer (i.natAdd (T+B)) = counters i) ∧
      ∀ j, source j ∉ Set.range outer := by
  intro caller directory counters source recursive
  have dr (i : Fin T) (j : Fin B) : directory i ≠ recursive j := by
    intro eq
    have h := congrArg Fin.val eq
    change i.val = T+C+E+j.val at h
    omega
  let old := appendPorts directory recursive dr
  have dc (i : Fin T) (j : Fin C) : directory i ≠ counters j := by
    intro eq
    have h := congrArg Fin.val eq
    change i.val = T+j.val at h
    omega
  have rc (i : Fin B) (j : Fin C) : recursive i ≠ counters j := by
    intro eq
    have h := congrArg Fin.val eq
    change T+C+E+i.val = T+j.val at h
    omega
  have apart (i : Fin (T+B)) (j : Fin C) : old i ≠ counters j := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simpa [old,appendPorts] using dc k j
    · simpa [old,appendPorts] using rc k j
  let outer := appendPorts old counters apart
  refine ⟨outer,fun i => by simp [outer,old,appendPorts],fun i => by simp [outer,old,appendPorts],
    fun i => by simp [outer,appendPorts],?_⟩
  rintro j ⟨i,eq⟩
  revert eq
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) k
    · simp only [outer,old,appendPorts,Function.Embedding.coeFn_mk,Fin.addCases_left]
      intro e
      have h := congrArg Fin.val e
      change l.val = T+C+j.val at h
      omega
    · simp only [outer,old,appendPorts,Function.Embedding.coeFn_mk,Fin.addCases_left,Fin.addCases_right]
      intro e
      have h := congrArg Fin.val e
      change T+C+E+l.val = T+C+j.val at h
      omega
  · simp only [outer,appendPorts,Function.Embedding.coeFn_mk,Fin.addCases_right]
    intro e
    have h := congrArg Fin.val e
    change T+k.val = T+C+j.val at h
    omega

/-- Install the node's interval table on the invocation compiler's register
maps while reserving the header inputs and archive and the COPY counters. -/
theorem installInvocationDirectory {W U : Type} {L T Q : ℕ} (E : ℕ)
    (base : Fin rowT ↪ Fin L) (out : Fin (142081+2) ↪ Fin L) (apart : ∀ j k, base j ≠ out k)
    (place : NodeIntervalSite → Fin ((rowSwapBlock.tapes+35)+L) ↪ Fin T)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (swapRoom : rowSwapBlock.states ≤ Q) :
    let N := rowSwapBlock.tapes+35
    let C := Copy.lifecycles.length*2
    let B := rowT+((142081+2)+2)
    let caller := Fin.castAddEmb B (n := T+C+E)
    let source := (Fin.natAddEmb (T+C) (m := E)).trans caller
    let share := Record.payloadBank ((scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24) (base rowSource)
    let localSite := fun i => (place i).trans (Fin.castAddEmb B)
    let privateBank := Fin.natAddEmb T (m := B)
    let fixed := (Fin.castAddEmb ((142081+2)+2) (n := rowT)).trans privateBank
    let rest := (Fin.natAddEmb rowT (m := (142081+2)+2)).trans privateBank
    let returned := (Fin.castAddEmb 2 (n := 142081+2)).trans rest
    let aux := (Fin.natAddEmb (142081+2) (m := 2)).trans rest
    ∃ outer : Fin ((T+B)+C) ↪ Fin ((T+C+E)+B),
    let old := (Fin.castAddEmb C).trans outer
    (∀ j, source j ∉ Set.range outer) ∧
    ∃ (k : ℕ) (framePorts : Fin k ↪ Fin ((T+C+E)+B)),
    (∀ j, j ∈ frameSlots framePorts ↔ j ∉ Set.range (fixed.trans old) ∧ j ∉ Set.range (returned.trans old)) ∧
    let Label := Option ((NodeIntervalSite ⊕ W) ⊕ (Fin k × Bool))
    let Prog := Pr Label ((T+C+E)+B) Q prime U
    let frame := fun f : Fin k × Bool => some (Sum.inr f) (α := (NodeIntervalSite ⊕ W) ⊕ (Fin k × Bool))
    let child : Prog := ((.call none) : Prog).seq (clearWorkTapes (frameSlots framePorts))
    ∃ (routes intervals : NodeIntervalSite → Prog) (setup : NodeIntervalSite → ℕ → ℕ) (swaps : NodeIntervalSite → ℕ),
    ∀ (wide band : Prog) (workers : W → Prog),
    let host : Label → Prog := fun l => l.elim (recursiveBandDispatch (rowCompare.trans (fixed.trans old)) wide band)
      (Sum.elim (Sum.elim routes workers) (frameProcedure framePorts frame child))
    ScheduledIntervalsRun host intervals none (fun i => ((Fin.castAddEmb L).trans (localSite i)).trans old)
      (fun i => ((base.trans share).trans (localSite i)).trans old) (fixed.trans old)
      (fun i => ((out.trans share).trans (localSite i)).trans old) (returned.trans old) (aux.trans old)
      (frameSlots framePorts) setup swaps := by
  intro N C B caller source share localSite privateBank fixed rest returned aux
  let pad := (Fin.castAddEmb C (n := T)).trans (Fin.castAddEmb E)
  obtain ⟨outer,dir,recPort,_,off⟩ := invocationDispatcherPorts T B C E
  refine ⟨outer,?_⟩
  intro old
  let phys := Fin.natAddEmb (T+C+E) (m := B)
  have recEq {k} (f : Fin k ↪ Fin B) : (f.trans privateBank).trans old = f.trans phys :=
    Function.Embedding.ext (fun j => recPort (f j))
  have siteEq {k} (f : Fin k ↪ Fin (N+L)) i :
      (f.trans (localSite i)).trans old = (f.trans ((place i).trans pad)).trans caller :=
    Function.Embedding.ext (fun j => dir (place i (f j)))
  have fixEq := recEq (Fin.castAddEmb ((142081+2)+2) (n := rowT))
  have retEq := recEq ((Fin.castAddEmb 2 (n := 142081+2)).trans (Fin.natAddEmb rowT))
  have auxEq := recEq ((Fin.natAddEmb (142081+2) (m := 2)).trans (Fin.natAddEmb rowT))
  change fixed.trans old = _ at fixEq
  change returned.trans old = _ at retEq
  change aux.trans old = _ at auxEq
  refine ⟨off,?_⟩
  simp only [fixEq,retEq,auxEq,siteEq]
  exact installScheduledIntervals (W := W) (U := U) base out apart (fun i => (place i).trans pad) capacity swapRoom

/-- Lift the node directory's separation of rows and results through the
compiler embedding to the work lists used by the stage execution proof. -/
theorem stageInvocationRows {T H : ℕ} {G : StageRun → ℕ} (old : Fin H ↪ Fin T)
    (arena : ∀ i, Fin (G i) ↪ Fin H) (full : Fin (142081+2) ↪ Fin T)
    (work : StageRun → List (Fin T)) (stage : Fin 9)
    (base : NodeIntervalSite → Fin rowT ↪ Fin H) (out : NodeIntervalSite → Fin (142081+2) ↪ Fin H)
    (fixed : Fin rowT ↪ Fin H) (returned : Fin (142081+2) ↪ Fin H) (aux : Fin 2 ↪ Fin H) :
    let site := fun i j => (Sum.inl (stage,i,j) : NodeIntervalSite)
    (∀ i k, k ∉ Set.range (arena i) → old k ∉ Set.range full ∧ old k ∉ work i) →
    (∀ i m, m ≠ i → ∀ j,
      (∀ k, k ≠ rowSource → base (site i j) k ∉ Set.range (arena m)) ∧
      ∀ k, out (site i j) k ∉ Set.range (arena m)) →
    (∀ k, k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux →
      ∀ m, k ∉ Set.range (arena m)) →
    ∀ i j k, (∃ l, l ≠ rowSource ∧ old (base (site i j) l) = k) ∨
      k ∈ Set.range ((out (site i j)).trans old) ∨ k ∈ Set.range (fixed.trans old) ∨
      k ∈ Set.range (returned.trans old) ∨ k ∈ Set.range (aux.trans old) →
      k ∉ Set.range full ∧ ∀ m, m ≠ i → k ∉ work m := by
  intro site outside separate common i j k used
  have other : ∃ m : StageRun, m ≠ i := by
    by_cases h : (0,0) = i
    · exact ⟨(1,0),h ▸ (by decide)⟩
    · exact ⟨(0,0),h⟩
  obtain ⟨m,ne⟩ := other
  have held (l : Fin H) (off : ∀ m, m ≠ i → l ∉ Set.range (arena m)) :
      old l ∉ Set.range full ∧ ∀ n, n ≠ i → old l ∉ work n :=
    ⟨(outside m l (off m ne)).1,fun n hn => (outside n l (off n hn)).2⟩
  rcases used with ⟨l,hl,rfl⟩ | ⟨l,rfl⟩ | ⟨l,rfl⟩ | ⟨l,rfl⟩ | ⟨l,rfl⟩
  · exact held _ (fun n hn => (separate i n hn j).1 l hl)
  · exact held _ (fun n hn => (separate i n hn j).2 l)
  · exact held _ (fun n _ => common _ (Or.inl ⟨l,rfl⟩) n)
  · exact held _ (fun n _ => common _ (Or.inr (Or.inl ⟨l,rfl⟩)) n)
  · exact held _ (fun n _ => common _ (Or.inr (Or.inr ⟨l,rfl⟩)) n)

theorem InvocationCompiler.onStage {L G : ℕ} (stage : Fin 9) (phase : StageRun) (states : ℕ)
    (row : Fin rowT ↪ Fin L) (result : Fin (142081+2) ↪ Fin L) (fan : Fin (142081+2) ↪ Fin G)
    (banks : CopyIndex ⊕ MoveIndex → Fin (rowSwapBlock.tapes+35+L) ↪ Fin G)
    (compile : InvocationCompiler stage phase states row result fan banks) :
    let site := fun j => (Sum.inl (stage,phase,j) : NodeIntervalSite)
    let N := rowSwapBlock.tapes+35
    let r := Fin.castAddEmb L (n := N)
    let src := (scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24
    let share := Record.payloadBank src (row rowSource)
    ∀ {H : ℕ} (arena : Fin G ↪ Fin H) (shared : Fin (142081+2) ↪ Fin H), fan.trans arena = shared →
    let n := Copy.lifecycles.length
    ∀ {T Q : ℕ} {P U : Type} (outer : Fin (H+n*2) ↪ Fin T) (intervals : NodeIntervalSite → Pr P T Q prime U)
      (ports : NodeIntervalSite → Fin N ↪ Fin H) (base : NodeIntervalSite → Fin rowT ↪ Fin H)
      (out : NodeIntervalSite → Fin (142081+2) ↪ Fin H) (fixed : Fin rowT ↪ Fin H)
      (returned : Fin (142081+2) ↪ Fin H) (aux : Fin 2 ↪ Fin H)
      (slots : List (Fin T)) (source : Fin 6 ↪ Fin T) (cut : Fin T) (entry : P),
    let old := (Fin.castAddEmb (n*2)).trans outer
    let place := arena.trans old
    let full := shared.trans old
    let regs := fun j => (ports j).trans old
    let rows := fun j => (base j).trans old
    let results := fun j => (out j).trans old
    states ≤ Q →
    (∀ j, ports (site j) = (r.trans (banks j)).trans arena ∧
      base (site j) = ((row.trans share).trans (banks j)).trans arena ∧
      out (site j) = ((result.trans share).trans (banks j)).trans arena) →
    (∀ k, k ∉ Set.range (fixed.trans old) → k ∉ Set.range (returned.trans old) → k ∈ slots) →
    (∀ k, k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux → k ∉ Set.range arena) →
    (∀ k, k = cut ∨ k ∈ Set.range source → k ∉ Set.range outer) → cut ≠ source 4 → cut ≠ source 5 →
    ∃ (ctr : CopyIndex → Fin 2 ↪ Fin T) (work : List (Fin T)) (growth : ℕ) (headers : Fin 3 → PhaseHeaderDestinations full) (code : Pr P T Q prime U),
    (∀ i, (headers i).tapes ⊆ Set.range place) ∧
    (∀ k ∈ work, k ∉ Set.range full) ∧
    (∀ j i, ctr j i ∉ Set.range full) ∧
    (∀ k, k = cut ∨ k ∈ Set.range source ∨ k = (aux.trans old) 0 →
      k ∉ Set.range full ∧ k ∉ work) ∧
    (∀ k, k ∉ Set.range arena → old k ∉ Set.range full ∧ old k ∉ work) ∧
    InvocationExecution stage phase intervals entry regs rows (fixed.trans old) results (returned.trans old)
      full (aux.trans old) slots source cut ctr work growth headers code := by
  intro site N r src share H arena shared owner n T Q P U outer intervals ports base out fixed returned aux
    slots source cut entry old place full regs rows results room routes covers common sources tmp saved
  subst shared
  obtain ⟨locals,privateCtr,install⟩ := compile arena
  obtain ⟨work,growth,headers,code,headerTapes,footprint,away,run⟩ := install outer intervals ports base out
    fixed returned aux slots source cut entry room routes covers common sources tmp saved
  let ctr := fun j => ((Fin.natAddEmb 142081 (m := 2)).trans (locals j)).trans outer
  refine ⟨ctr,work,growth,headers,code,headerTapes,fun k hk => (footprint k hk).1,?_,?_,away,run⟩
  · rintro j i ⟨k,eq⟩
    exact privateCtr j i ⟨arena (fan k),outer.injective eq⟩
  · intro k hk
    rcases hk with ext | ext | rfl
    · subst k
      have off := sources cut (Or.inl rfl)
      exact ⟨fun ⟨i,e⟩ => off ⟨_,e⟩,fun mem => by
        rcases (footprint _ mem).2 with ⟨v,e⟩ | ⟨j,i,e⟩ <;> exact off ⟨_,e⟩⟩
    · have off := sources k (Or.inr ext)
      exact ⟨fun ⟨i,e⟩ => off ⟨_,e⟩,fun mem => by
        rcases (footprint _ mem).2 with ⟨v,e⟩ | ⟨j,i,e⟩ <;> exact off ⟨_,e⟩⟩
    · exact away _ (common _ (Or.inr (Or.inr ⟨0,rfl⟩)))

end IntegerMultBounds.MathlibTM2.M6.BitNode
