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
theorem invocationDispatcherPorts (T B C : ℕ) :
    let caller := Fin.castAddEmb B (n := T+C+7)
    let directory := ((Fin.castAddEmb C (n := T)).trans (Fin.castAddEmb 7)).trans caller
    let counters := ((Fin.natAddEmb T (m := C)).trans (Fin.castAddEmb 7)).trans caller
    let source := (Fin.natAddEmb (T+C) (m := 7)).trans caller
    let recursive := Fin.natAddEmb (T+C+7) (m := B)
    ∃ outer : Fin ((T+B)+C) ↪ Fin ((T+C+7)+B),
      (∀ i : Fin T, outer ((i.castAdd B).castAdd C) = directory i) ∧
      (∀ i : Fin B, outer ((i.natAdd T).castAdd C) = recursive i) ∧
      (∀ i : Fin C, outer (i.natAdd (T+B)) = counters i) ∧
      ∀ j, source j ∉ Set.range outer := by
  intro caller directory counters source recursive
  have dr (i : Fin T) (j : Fin B) : directory i ≠ recursive j := by
    intro eq
    have h := congrArg Fin.val eq
    change i.val = T+C+7+j.val at h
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
    change T+C+7+i.val = T+j.val at h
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
      change T+C+7+l.val = T+C+j.val at h
      omega
  · simp only [outer,appendPorts,Function.Embedding.coeFn_mk,Fin.addCases_right]
    intro e
    have h := congrArg Fin.val e
    change T+k.val = T+C+j.val at h
    omega

/-- Install the node's interval table on the invocation compiler's register
maps while reserving the seven header inputs and the COPY counters. -/
theorem installInvocationDirectory {W U : Type} {L T Q : ℕ}
    (base : Fin rowT ↪ Fin L) (out : Fin (142081+2) ↪ Fin L) (apart : ∀ j k, base j ≠ out k)
    (place : NodeIntervalSite → Fin ((rowSwapBlock.tapes+35)+L) ↪ Fin T)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (swapRoom : rowSwapBlock.states ≤ Q) :
    let N := rowSwapBlock.tapes+35
    let C := Copy.lifecycles.length*2
    let B := rowT+((142081+2)+2)
    let caller := Fin.castAddEmb B (n := T+C+7)
    let source := (Fin.natAddEmb (T+C) (m := 7)).trans caller
    let share := Record.payloadBank ((scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24) (base rowSource)
    let localSite := fun i => (place i).trans (Fin.castAddEmb B)
    let privateBank := Fin.natAddEmb T (m := B)
    let fixed := (Fin.castAddEmb ((142081+2)+2) (n := rowT)).trans privateBank
    let rest := (Fin.natAddEmb rowT (m := (142081+2)+2)).trans privateBank
    let returned := (Fin.castAddEmb 2 (n := 142081+2)).trans rest
    let aux := (Fin.natAddEmb (142081+2) (m := 2)).trans rest
    ∃ outer : Fin ((T+B)+C) ↪ Fin ((T+C+7)+B),
    let old := (Fin.castAddEmb C).trans outer
    (∀ j, source j ∉ Set.range outer) ∧
    ∃ (k : ℕ) (framePorts : Fin k ↪ Fin ((T+C+7)+B)),
    (∀ j, j ∈ frameSlots framePorts ↔ j ∉ Set.range (fixed.trans old) ∧ j ∉ Set.range (returned.trans old)) ∧
    let Label := Option ((NodeIntervalSite ⊕ W) ⊕ (Fin k × Bool))
    let Prog := Pr Label ((T+C+7)+B) Q prime U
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
  let pad := (Fin.castAddEmb C (n := T)).trans (Fin.castAddEmb 7)
  obtain ⟨outer,dir,recPort,_,off⟩ := invocationDispatcherPorts T B C
  refine ⟨outer,?_⟩
  intro old
  let phys := Fin.natAddEmb (T+C+7) (m := B)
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

end IntegerMultBounds.MathlibTM2.M6.BitNode
