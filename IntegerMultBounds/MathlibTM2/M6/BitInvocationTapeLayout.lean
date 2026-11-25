module

public import IntegerMultBounds.MathlibTM2.M6.BitMovePartition
public import IntegerMultBounds.MathlibTM2.M6.BitPreparedSiteCopy

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

/-- Place the two MOVE phases and COPY on one owner bank. Local phase indices
select the exact global interval site used by the recursive dispatcher. -/
theorem placeInvocationTapeLayout (stage : Fin 9) (phase : StageRun) {L : ℕ}
    (base : Fin rowT ↪ Fin L) (out : Fin (142081+2) ↪ Fin L) (apart : ∀ j k, base j ≠ out k) :
    let I := fun b => Fin (selectedPhaseSchedule b).1.length
    let J := CopyIndex ⊕ (I false ⊕ I true)
    let slot : J → CopyIndex ⊕ MoveIndex := Sum.map id (Sum.elim (selectedPhaseIndex false) (selectedPhaseIndex true))
    let N := rowSwapBlock.tapes+35
    let ports := Fin.castAddEmb L (n := N)
    let src := (scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24
    let share := Record.payloadBank src (base rowSource)
    let row := base.trans share
    let result := out.trans share
    ∀ A B : J → List (FlatCoordinateSchedule.Op 16),
    ∃ (G : ℕ) (fan : Fin (142081+2) ↪ Fin G) (site : CopyIndex ⊕ MoveIndex → Fin (N+L) ↪ Fin G)
      (a : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (A j)) ↪ Fin G)
      (b : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (B j)) ↪ Fin G),
    ∀ {T : ℕ} (outer : Fin G ↪ Fin T),
    let full := fan.trans outer
    let embed := fun j => (site (slot j)).trans outer
    let enter := fun j => (a j).trans outer
    let leave := fun j => (b j).trans outer
    let work := fun j => scalarWindowWork (enter j) (leave j) (ports.trans (embed j))
      (row.trans (embed j)) (result.trans (embed j)) full
    let before := (List.finRange (selectedPhaseSchedule false).1.length).flatMap (fun i => work (.inr (.inl i)))
    let copy := (List.finRange Copy.lifecycles.length).flatMap (fun i => work (.inl i))
    let after := (List.finRange (selectedPhaseSchedule true).1.length).flatMap (fun i => work (.inr (.inr i)))
    before.Disjoint copy ∧ (before++copy).Disjoint after ∧
    (∀ {n : ℕ} (part : Fin n ↪ J), ∃ headers : PhaseHeaderLayout (A ∘ part) (B ∘ part)
      (fun j => enter (part j)) (fun j => leave (part j)) (fun j => ports.trans (embed (part j)))
      (fun j => row.trans (embed (part j))) (fun j => result.trans (embed (part j))) full,
      ∀ j k, headers.bank j k ∈ Set.range outer) ∧
    (∀ j, SiteBasisLayout (A j) (B j) (enter j) (leave j) (ports.trans (embed j))
      (row.trans (embed j)) (result.trans (embed j)) full ((basisOccurrence (slot j)).owner stage phase)) ∧
    (∀ j k, k ∈ work j → k ∉ Set.range full ∧ k ∈ Set.range outer) ∧
    (∀ i j, i ≠ j → (work i).Disjoint (work j)) ∧
    (∀ j k, k ≠ rowSource → (embed j) (row k) ∈ work j) ∧
    ∀ j k, (embed j) (result k) ∈ work j := by
  intro I J slot N ports src share row result A B
  obtain ⟨e,left,right⟩ := selectedMovePartition
  let directory : J ≃ CopyIndex ⊕ MoveIndex := (Equiv.refl CopyIndex).sumCongr e
  have atSlot j : directory j = slot j := by
    rcases j with j | (j | j)
    · rfl
    · exact congrArg Sum.inr (left j)
    · exact congrArg Sum.inr (right j)
  have back j : directory.symm (slot j) = j := (atSlot j) ▸ directory.symm_apply_apply j
  obtain ⟨G,fan,localSite,a,b,placed⟩ := placeIntervalSites (fun j => (basisOccurrence (slot j)).owner stage phase)
    base out apart A B
  refine ⟨G,fan,localSite ∘ directory.symm,a,b,?_⟩
  intro T outer full embed
  have same : embed = fun j => (localSite j).trans outer := by
    funext j
    change (localSite (directory.symm (slot j))).trans outer = _
    rw [back]
  rw [same]
  intro enter leave work before copy after
  obtain ⟨headers,layouts,inside,apartWork,rowsIn,resultsIn⟩ := placed outer
  have disjoint {X Y : Type} (xs : List X) (ys : List Y) (f : X → J) (g : Y → J)
      (ne : ∀ i j, f i ≠ g j) : (xs.flatMap (fun i => work (f i))).Disjoint (ys.flatMap (fun j => work (g j))) := by
    intro k hk hl
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hk
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hl
    exact apartWork _ _ (ne i j) hi hj
  refine ⟨disjoint _ _ _ _ (fun _ _ => by simp),List.disjoint_append_left.mpr ⟨?_,?_⟩,
    headers,layouts,inside,apartWork,rowsIn,resultsIn⟩
  · exact disjoint _ _ _ _ (fun _ _ => by rintro h; cases h)
  · exact disjoint _ _ _ _ (fun _ _ => by simp)

end IntegerMultBounds.MathlibTM2.M6.BitNode
