module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledSitePhase

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

/-- Allocate every scalar site of a phase around the same owner fan. The
disjointness of the cleared tape lists persists under placement in the node. -/
theorem placeScalarPhase (stage : Fin 9) (phase : StageRun) (afterCopy : Bool) {L : ℕ}
    (base : Fin rowT ↪ Fin L) (out : Fin (142081+2) ↪ Fin L) (apart : ∀ j k, base j ≠ out k) :
    let J := Fin (selectedPhaseSchedule afterCopy).1.length
    let N := rowSwapBlock.tapes+35
    let ports := Fin.castAddEmb L (n := N)
    let src := (scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24
    let share := Record.payloadBank src (base rowSource)
    let row := base.trans share
    let result := out.trans share
    let owner := fun j : J => (basisOccurrence (.inr (selectedPhaseIndex afterCopy j))).owner stage phase
    ∀ A B : J → List (FlatCoordinateSchedule.Op 16),
    ∃ (G : ℕ) (fan : Fin (142081+2) ↪ Fin G) (site : J → Fin (N+L) ↪ Fin G)
      (a : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (A j)) ↪ Fin G)
      (b : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (B j)) ↪ Fin G),
    ∀ {T : ℕ} (outer : Fin G ↪ Fin T),
    let full := fan.trans outer
    let embed := fun j => (site j).trans outer
    let enter := fun j => (a j).trans outer
    let leave := fun j => (b j).trans outer
    let work := fun j => scalarWindowWork (enter j) (leave j) (ports.trans (embed j))
      (row.trans (embed j)) (result.trans (embed j)) full
    (∀ j, SiteBasisLayout (A j) (B j) (enter j) (leave j) (ports.trans (embed j))
      (row.trans (embed j)) (result.trans (embed j)) full (owner j)) ∧
    (∀ j k, k ∈ work j → k ∉ Set.range full ∧ k ∈ Set.range outer) ∧
    (∀ i j, i ≠ j → (work i).Disjoint (work j)) ∧
    (∀ j k, k ≠ rowSource → (embed j) (row k) ∈ work j) ∧
    ∀ j k, (embed j) (result k) ∈ work j := by
  classical
  intro J N ports src share row result owner A B
  have localLayout : SiteIntervalLayout ports row result :=
    placedRowIntervalLayout base out apart (Function.Embedding.refl _)
  choose H inner owners pre post layout using fun j => placeSiteBasis (A j) (B j) ports row result localLayout (owner j)
  obtain ⟨G,fan,bank,atOwner,_,_,separate⟩ := copyWindowBanks H owners
  refine ⟨G,fan,fun j => (inner j).trans (bank j),fun j => (pre j).trans (bank j),
    fun j => (post j).trans (bank j),?_⟩
  intro T outer full embed enter leave work
  let place := fun j => (bank j).trans outer
  have eqFan j : (owners j).trans (place j) = full := by
    apply Function.Embedding.ext
    intro k
    exact congrArg outer (atOwner j k)
  have placed j : SiteBasisLayout (A j) (B j) (enter j) (leave j) (ports.trans (embed j))
      (row.trans (embed j)) (result.trans (embed j)) full (owner j) := by
    rw [← eqFan j]
    exact layout j (place j)
  have mem j k : k ∈ work j ↔ k ∉ Set.range full ∧
      (k ∈ Set.range (enter j) ∨ k ∈ Set.range (leave j) ∨ k ∈ Set.range (ports.trans (embed j)) ∨
        k ∈ Set.range (row.trans (embed j)) ∨ k ∈ Set.range (result.trans (embed j))) := by
    simp [work,scalarWindowWork]
  have inside j k (hk : k ∈ work j) : ∃ l, place j l = k := by
    rcases ((mem j k).mp hk).2 with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    all_goals exact ⟨_,rfl⟩
  have other j k (ne : k ≠ (owner j).castAdd 2) := (placed j).fanOff k ne
  refine ⟨placed,?_,?_,?_,?_⟩
  · intro j k hk
    obtain ⟨l,rfl⟩ := inside j k hk
    exact ⟨((mem ..).mp hk).1,⟨_,rfl⟩⟩
  · intro i j ne k hi hj
    obtain ⟨l,rfl⟩ := inside i k hi
    obtain ⟨q,eq⟩ := inside j _ hj
    apply (separate i l ?_).2 j ne.symm q (outer.injective eq)
    intro h atPort
    exact ((mem ..).mp hi).1 ⟨h,by change outer (fan h) = outer (bank i l); rw [← atOwner i h,atPort]⟩
  · intro j k ne
    apply (mem j _).2
    refine ⟨?_,Or.inr (Or.inr (Or.inr (Or.inl ⟨k,rfl⟩)))⟩
    rintro ⟨h,eq⟩
    by_cases hit : h = (owner j).castAdd 2
    · subst h
      have same := (placed j).fanSlot.symm.trans (placed j).source
      exact ne (row.injective ((embed j).injective (eq.symm.trans same)))
    · exact (other j h hit).2.2.2.1 ⟨k,eq.symm⟩
  · intro j k
    apply (mem j _).2
    refine ⟨?_,Or.inr (Or.inr (Or.inr (Or.inr ⟨k,rfl⟩)))⟩
    rintro ⟨h,eq⟩
    by_cases hit : h = (owner j).castAdd 2
    · subst h
      exact (placed j).freeOut k ⟨_,(placed j).fanSlot.trans eq⟩
    · exact (other j h hit).2.2.2.2 ⟨k,eq.symm⟩

/-- Load the two basis headers while preserving the shared source and all tapes
outside the basis banks. The caller supplies the record and row contents. -/
theorem SiteBasisLayout.seedBasis {T A B a b ports base out fan owner}
    (layout : SiteBasisLayout (T := T) A B a b ports base out fan owner)
    (w W : ℕ) [NeZero (prime^w)] (worker : Stacks T prime) :
    ∃ S : Stacks T prime, S.inp = worker.inp ∧ S.out = worker.out ∧
      CopyBasisWorkspace w W A a S ∧ CopyBasisWorkspace w W B b S ∧
      ∀ k, k ∈ Set.range ports ∨ k ∈ Set.range base ∨ k ∈ Set.range out ∨ k ∈ Set.range fan ∨
        (k ∉ Set.range a ∧ k ∉ Set.range b) →
        S.L k = worker.L k ∧ S.R k = worker.R k := by
  classical
  let X := basisHeaderStacks A w W
  let Y := basisHeaderStacks B w W
  let fill {α : Type} (x : Fin _ → α) (y : Fin _ → α) (old : Fin T → α) :=
    Function.update (embExt a x (embExt b y old)) (a (segmentSource A)) (old (a (segmentSource A)))
  let S : Stacks T prime := ⟨worker.inp,worker.out,fill X.L Y.L worker.L,fill X.R Y.R worker.R⟩
  refine ⟨S,rfl,rfl,?_,?_,?_⟩
  · intro i ne h
    simp only [S,fill,Function.update_of_ne (a.injective.ne ne),embExt_apply a.injective,X]
    simpa only [basisWorkspace,SharedPlacementAlphabet.setTape,Function.update_of_ne ne,phaseBasisTapes] using
      basisHeaderStacks_rep (w := w) (W := W) A (fun _ => 0) i h
  · intro i ne h
    have off := layout.apart i ne
    simp only [S,fill,Function.update_of_ne (off _).symm,embExt_off _ _ off,embExt_apply b.injective,Y]
    simpa only [basisWorkspace,SharedPlacementAlphabet.setTape,Function.update_of_ne ne,phaseBasisTapes] using
      basisHeaderStacks_rep (w := w) (W := W) B (fun _ => 0) i h
  · intro k hk
    have geom : k = a (segmentSource A) ∨ (k ∉ Set.range a ∧ k ∉ Set.range b) := by
      by_cases src : k = a (segmentSource A)
      · exact Or.inl src
      right
      have away (h : k ∈ Set.range ports ∨ k ∈ Set.range base ∨ k ∈ Set.range out) : k ∉ Set.range b := by
        rintro ⟨i,rfl⟩
        have ne : i ≠ segmentSource B := fun eq => src (eq ▸ layout.shared.symm)
        obtain ⟨hp,hr,ho⟩ := layout.reverseOff i ne
        exact h.elim hp (fun rest => rest.elim hr ho)
      rcases hk with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ | off
      · refine ⟨layout.recordOff i ?_,away (Or.inl ⟨i,rfl⟩)⟩
        intro eq
        apply src
        exact (congrArg ports (Fin.ext eq)).trans layout.recordSlot.symm
      · exact ⟨layout.privateBase i (fun eq => src (eq ▸ layout.source.symm)),away (Or.inr (Or.inl ⟨i,rfl⟩))⟩
      · exact ⟨layout.freeOut i,away (Or.inr (Or.inr ⟨i,rfl⟩))⟩
      · have off := layout.fanOff i (fun eq => src (eq ▸ layout.fanSlot.symm))
        exact ⟨off.1,off.2.1⟩
      · exact off
    rcases geom with rfl | ⟨ha,hb⟩
    · simp [S,fill]
    · have missA i : a i ≠ k := fun eq => ha ⟨i,eq⟩
      have missB i : b i ≠ k := fun eq => hb ⟨i,eq⟩
      simp [S,fill,Function.update_of_ne (missA _).symm,embExt_off _ _ missA,embExt_off _ _ missB]

/-- Seed the scheduled record and both basis banks over a prepared row. The
row's private registers and every result tape retain their caller contents. -/
theorem SiteBasisLayout.seedRecord {T A B a b ports base out fan owner}
    (layout : SiteBasisLayout (T := T) A B a b ports base out fan owner)
    (rows : SiteIntervalLayout ports base out) (p : CutoffNodeInput) (caller : Stacks T prime) :
    let W := p.stageWidth
    let M := prime^(p.w+1)
    let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
    let record := binSyms (A := prime) p.root.width.size p.cutoff
    ∃ S : Stacks T prime,
      RecordReady (b := prime) (w := p.w) (W := W) (d := 16) (scheduledRecordPorts ports)
        M.size W.size record SparseRoleCircuit.encode (fun _ => blank) (fun _ => blank) 0 0 (fun _ => 0) S ∧
      CopyBasisWorkspace (p.w+1) W A a S ∧ CopyBasisWorkspace (p.w+1) W B b S ∧
      (∀ k : Fin (rowSwapBlock.tapes+35), 35 ≤ k.val → S.L (ports k) = [] ∧ S.R (ports k) = []) ∧
      (∀ k, k ≠ rowSource → S.L (base k) = caller.L (base k) ∧ S.R (base k) = caller.R (base k)) ∧
      ∀ k, S.L (out k) = caller.L (out k) ∧ S.R (out k) = caller.R (out k) := by
  intro W M inst record
  let X := moveRecordSeed p.w W record [] []
  let worker : Stacks T prime := ⟨caller.inp,caller.out,embExt ports X.L caller.L,embExt ports X.R caller.R⟩
  obtain ⟨S,_,_,pre,post,keep⟩ := layout.seedBasis (p.w+1) W worker
  have regs k : S.L (ports k) = X.L k ∧ S.R (ports k) = X.R k := by
    obtain ⟨hl,hr⟩ := keep _ (Or.inl ⟨k,rfl⟩)
    simpa [worker,embExt_apply ports.injective] using And.intro hl hr
  obtain ⟨ready,empty⟩ := moveRecordStacks (w := p.w) (W := W) record (fun _ => blank) 0 [] []
    (fun z => by simp [readAt_nil_left,wordTape_nil]; rfl)
  refine ⟨S,ready.returnPayload (fun i _ => regs _) (fun z => ?_),pre,post,?_,?_,?_⟩
  · change _ = readAt blank (S.L (ports _)) (S.R (ports _)) _
    rw [(regs _).1,(regs _).2]
    exact (ready.src z).symm
  · intro k hk
    exact ⟨(regs k).1.trans (empty k hk).1,(regs k).2.trans (empty k hk).2⟩
  · intro k ne
    have miss i : ports i ≠ base k := by
      intro eq
      by_cases src : i.val = 24
      · exact ne (base.injective (eq.symm.trans ((congrArg ports (Fin.ext src)).trans rows.shared)))
      · exact rows.privatePort i src ⟨k,eq.symm⟩
    simpa [worker,embExt_off _ _ miss] using keep _ (Or.inr (Or.inl ⟨k,rfl⟩))
  · intro k
    have miss i : ports i ≠ out k := fun eq => rows.freeOut k ⟨i,eq⟩
    simpa [worker,embExt_off _ _ miss] using keep _ (Or.inr (Or.inr (Or.inl ⟨k,rfl⟩)))

/-- Install the private entry stacks of every window at once, preserving the
caller on all other tapes (including the shared owner fan). -/
theorem seedScalarPhase {T : ℕ} {J : Type} (work : J → List (Fin T))
    (apart : ∀ i j, i ≠ j → (work i).Disjoint (work j))
    (caller : Stacks T prime) (seed : J → Stacks T prime) :
    ∃ S : Stacks T prime, S.inp = caller.inp ∧ S.out = caller.out ∧
      (∀ i k, k ∈ work i → S.L k = (seed i).L k ∧ S.R k = (seed i).R k) ∧
      ∀ k, (∀ i, k ∉ work i) → S.L k = caller.L k ∧ S.R k = caller.R k := by
  classical
  let src (k : Fin T) := if h : ∃ i, k ∈ work i then seed h.choose else caller
  refine ⟨⟨caller.inp,caller.out,fun k => (src k).L k,fun k => (src k).R k⟩,rfl,rfl,?_,?_⟩
  · intro i k hk
    have h : ∃ j, k ∈ work j := ⟨i,hk⟩
    have same : h.choose = i := by
      by_contra ne
      exact apart _ _ ne h.choose_spec hk
    simp [src,h,same]
  · intro k off
    have h : ¬ ∃ i, k ∈ work i := fun ⟨i,hi⟩ => off i hi
    simp [src,h]

end IntegerMultBounds.MathlibTM2.M6.BitNode
