module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledSitePhase
import IntegerMultBounds.MathlibTM2.M6.BitCompactWorkerSeeds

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
    (∃ (H : J → ℕ) (inner : ∀ j, Fin (N+L) ↪ Fin (H j))
        (owners : ∀ j, Fin (142081+2) ↪ Fin (H j)) (bank : ∀ j, Fin (H j) ↪ Fin T)
        (pre : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (A j)) ↪ Fin (H j))
        (post : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (B j)) ↪ Fin (H j)),
      (∀ j, Nonempty (SiteHeaderLayout (inner j) ports (owners j) (A j) (B j) (pre j) (post j))) ∧
      (∀ j, (inner j).trans (bank j) = embed j ∧ (pre j).trans (bank j) = enter j ∧
        (post j).trans (bank j) = leave j ∧ (owners j).trans (bank j) = full) ∧
      (∀ j k, bank j k ∈ Set.range outer) ∧
      ∀ i k, (∀ h, owners i h ≠ k) → ∀ j, j ≠ i → ∀ l, bank j l ≠ bank i k) ∧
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
  choose H inner owners pre post headers layout using fun j => placeSiteBasis (A j) (B j) ports row result localLayout (owner j)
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
  refine ⟨⟨H,inner,owners,place,pre,post,headers,fun j => ⟨rfl,rfl,rfl,eqFan j⟩,
    fun _ _ => ⟨_,rfl⟩,fun i k off j ne l => outer.injective.ne ((separate i k off).2 j ne l)⟩,placed,?_,?_,?_,?_⟩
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

/-- Execute the shared header writer on the allocated scalar banks. Its private
basis outputs are read through the same embeddings as the installed MOVE. -/
theorem writeScalarHeaders {n L T Q : ℕ} {P U : Type} (host : P → Pr P T Q prime U)
    (H : Fin n → ℕ) (inner : ∀ j, Fin L ↪ Fin (H j)) (ports : Fin (rowSwapBlock.tapes+35) ↪ Fin L)
    (fan : ∀ j, Fin (142081+2) ↪ Fin (H j)) (A B : Fin n → List (FlatCoordinateSchedule.Op 16))
    (a : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (A j)) ↪ Fin (H j))
    (b : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (B j)) ↪ Fin (H j))
    (header : ∀ j, SiteHeaderLayout (inner j) ports (fan j) (A j) (B j) (a j) (b j))
    (bank : ∀ j, Fin (H j) ↪ Fin T) (caller : Fin 6 ↪ Fin T) (cut : Fin T)
    (away : ∀ j l k, bank j l ≠ caller k) (offCut : ∀ j l, bank j l ≠ cut)
    (tmp : cut ≠ caller 4) (saved : cut ≠ caller 5)
    (separate : ∀ i k, (∀ h, fan i h ≠ k) → ∀ j, j ≠ i → ∀ l, bank j l ≠ bank i k) :
    let regs := fun j => ports.trans (inner j)
    let writes := fun j k => (∃ i : Fin (rowSwapBlock.tapes+35), i.val ≠ 24 ∧ regs j i = k) ∨
      k ∈ Set.range (header j).pre ∨ k ∈ Set.range (header j).post
    ∃ code, ∀ w W u (S : Stacks T prime),
      let M := prime^(w+1)
      let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
      0 < W → S.R (caller 0) = binSyms M.size M → S.R (caller 1) = binSyms W.size W →
      S.R (caller 2) = binSyms 1 1 → S.R (caller 3) = binSyms (w+1).size (w+1) →
      S.R (caller 4) = [] → S.R (caller 5) = [] →
      (∀ j k, writes j k → S.L (bank j k) = [] ∧ S.R (bank j k) = []) →
      ∃ z F t, Exec host code (mk u S) t (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F t (178*n*(M^16*W)+n*(8*(S.R cut).length+6)+2) ∧
        (∀ j (k : Fin (rowSwapBlock.tapes+35)), k.val ≠ 24 → let X := moveRecordSeed w W (S.R cut) [] []
          F.L (bank j (regs j k)) = X.L k ∧ F.R (bank j (regs j k)) = X.R k) ∧
        (∀ j, CopyBasisWorkspace (w+1) W (A j) ((a j).trans (bank j)) F ∧
          CopyBasisWorkspace (w+1) W (B j) ((b j).trans (bank j)) F) ∧
        ∀ k, (∀ j l, writes j l → bank j l ≠ k) → F.L k = S.L k ∧ F.R k = S.R k := by
  intro regs writes
  have apart i k (h : writes i k) := separate i k (by
    rcases h with ⟨l,ne,rfl⟩ | ⟨l,rfl⟩ | ⟨l,rfl⟩
    · exact (header i).owned.recordPrivate l ne
    · exact (header i).owned.reversePrivate l
    · exact (header i).owned.forwardPrivate l)
  obtain ⟨code,run⟩ := loadCompactWorkerHeaders host H regs (fun i => (header i).worker) bank fan caller cut
    away offCut tmp saved (fun i => (header i).owned) apart
  refine ⟨code,?_⟩
  intro w W u S M inst pos modulus width unit atom scratch buffer empty
  obtain ⟨z,F,t,exec,user,paid,stored,frame⟩ := run w W u S pos modulus width unit atom scratch buffer empty
  have banks j := recordBasisStacks_banks (regs j) (header j).pre (header j).post
    (fun i => (header j).preOff (ports i)) (fun i => (header j).postOff (ports i)) (header j).separate
    (moveRecordSeed w W (S.R cut) [] []) (basisHeaderStacks (A j) (w+1) W) (basisHeaderStacks (B j) (w+1) W)
  refine ⟨z,F,t,exec,user,paid,?_,?_,frame⟩
  · intro j k ne
    obtain ⟨hl,hr⟩ := stored j _ (Or.inl ⟨k,ne,rfl⟩)
    exact ⟨hl.trans ((banks j).1 k).1,hr.trans ((banks j).1 k).2⟩
  · intro j
    constructor
    · intro i ne h
      obtain ⟨hl,hr⟩ := stored j _ (Or.inr (Or.inl ⟨i,rfl⟩))
      change _ = readAt blank (F.L (bank j (a j i))) (F.R (bank j (a j i))) _
      rw [(header j).enters i ne]
      change _ = readAt blank (F.L (bank j ((header j).worker.reverseBank i))) (F.R (bank j ((header j).worker.reverseBank i))) _
      rw [hl.trans ((banks j).2.1 i).1,hr.trans ((banks j).2.1 i).2]
      simpa only [basisWorkspace,SharedPlacementAlphabet.setTape,Function.update_of_ne ne,phaseBasisTapes] using
          basisHeaderStacks_rep (w := w+1) (W := W) (A j) (fun _ => 0) i h
    · intro i ne h
      obtain ⟨hl,hr⟩ := stored j _ (Or.inr (Or.inr ⟨i,rfl⟩))
      change _ = readAt blank (F.L (bank j (b j i))) (F.R (bank j (b j i))) _
      rw [(header j).leaves i ne]
      change _ = readAt blank (F.L (bank j ((header j).worker.forwardBank i))) (F.R (bank j ((header j).worker.forwardBank i))) _
      rw [hl.trans ((banks j).2.2 i).1,hr.trans ((banks j).2.2 i).2]
      simpa only [basisWorkspace,SharedPlacementAlphabet.setTape,Function.update_of_ne ne,phaseBasisTapes] using
          basisHeaderStacks_rep (w := w+1) (W := W) (B j) (fun _ => 0) i h

private theorem stageWidth_le_cells (p : CutoffNodeInput) : p.stageWidth ≤ p.cells := by
  rw [← p.stageCells]
  exact Nat.le_mul_of_pos_left _ (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _)

private theorem basisSeedStock (p : CutoffNodeInput) (ops : List (FlatCoordinateSchedule.Op 16)) i :
    let S := basisHeaderStacks ops (p.w+1) p.stageWidth
    cleanupWeight (S.L i) (S.R i) ≤ 600*p.cells := by
  have room := p.remainderSetup_le 1
  have pos : 0 < p.cells := by omega
  have bits := FlatCoordinateDimensions.bits_length_le_twice (Nat.le_refl (p.w+1)) (by omega : 0 < p.w+1)
  have width := FlatCoordinateDimensions.bits_length_le_twice (stageWidth_le_cells p) pos
  by_cases a : i.val = 2 <;> by_cases b : i.val = 3 <;>
    simp [basisHeaderStacks,cleanupWeight,a,b] <;> omega

private theorem recordSeedStock (p : CutoffNodeInput) i :
    let S := moveRecordSeed p.w p.stageWidth (binSyms (A := prime) p.root.width.size p.cutoff) [] []
    cleanupWeight (S.L i) (S.R i) ≤ 600*p.cells := by
  have room := p.remainderSetup_le 1
  have width := stageWidth_le_cells p
  have digits : p.stageWidth.size ≤ p.stageWidth := Nat.size_le.mpr Nat.lt_two_pow_self
  have cells := p.stageCells
  simp only [moveRecordSeed,cleanupWeight,ite_self,List.length_nil,Nat.mul_zero,Nat.zero_add]
  repeat' split
  all_goals
    simp [payloadWord,length_binSyms]
    omega

/-- Load the two basis headers while preserving the shared source and all tapes
outside the basis banks. The caller supplies the record and row contents. -/
theorem SiteBasisLayout.seedBasis {T A B a b ports base out fan owner}
    (layout : SiteBasisLayout (T := T) A B a b ports base out fan owner)
    (w W : ℕ) [NeZero (prime^w)] (worker : Stacks T prime) :
    ∃ S : Stacks T prime, S.inp = worker.inp ∧ S.out = worker.out ∧
      CopyBasisWorkspace w W A a S ∧ CopyBasisWorkspace w W B b S ∧
      (∀ bound, (∀ i, let X := basisHeaderStacks A w W
        cleanupWeight (X.L i) (X.R i) ≤ bound) → (∀ i, let Y := basisHeaderStacks B w W
        cleanupWeight (Y.L i) (Y.R i) ≤ bound) → ∀ k,
        cleanupWeight (S.L k) (S.R k) ≤ max bound (cleanupWeight (worker.L k) (worker.R k))) ∧
      ∀ k, k ∈ Set.range ports ∨ k ∈ Set.range base ∨ k ∈ Set.range out ∨ k ∈ Set.range fan ∨
        (k ∉ Set.range a ∧ k ∉ Set.range b) →
        S.L k = worker.L k ∧ S.R k = worker.R k := by
  classical
  let X := basisHeaderStacks A w W
  let Y := basisHeaderStacks B w W
  let fill {α : Type} (x : Fin _ → α) (y : Fin _ → α) (old : Fin T → α) :=
    Function.update (embExt a x (embExt b y old)) (a (segmentSource A)) (old (a (segmentSource A)))
  let S : Stacks T prime := ⟨worker.inp,worker.out,fill X.L Y.L worker.L,fill X.R Y.R worker.R⟩
  refine ⟨S,rfl,rfl,?_,?_,?_,?_⟩
  · intro i ne h
    simp only [S,fill,Function.update_of_ne (a.injective.ne ne),embExt_apply a.injective,X]
    simpa only [basisWorkspace,SharedPlacementAlphabet.setTape,Function.update_of_ne ne,phaseBasisTapes] using
      basisHeaderStacks_rep (w := w) (W := W) A (fun _ => 0) i h
  · intro i ne h
    have off := layout.apart i ne
    simp only [S,fill,Function.update_of_ne (off _).symm,embExt_off _ _ off,embExt_apply b.injective,Y]
    simpa only [basisWorkspace,SharedPlacementAlphabet.setTape,Function.update_of_ne ne,phaseBasisTapes] using
      basisHeaderStacks_rep (w := w) (W := W) B (fun _ => 0) i h
  · intro bound pre post k
    by_cases src : k = a (segmentSource A)
    · subst k
      simp [S,fill]
    by_cases ha : k ∈ Set.range a
    · obtain ⟨i,rfl⟩ := ha
      simpa [S,fill,Function.update_of_ne src,embExt_apply a.injective,X] using
        (pre i).trans (Nat.le_max_left bound (cleanupWeight (worker.L (a i)) (worker.R (a i))))
    have miss i : a i ≠ k := fun eq => ha ⟨i,eq⟩
    by_cases hb : k ∈ Set.range b
    · obtain ⟨i,rfl⟩ := hb
      simpa [S,fill,Function.update_of_ne src,embExt_off _ _ miss,embExt_apply b.injective,Y] using
        (post i).trans (Nat.le_max_left bound (cleanupWeight (worker.L (b i)) (worker.R (b i))))
    have missB i : b i ≠ k := fun eq => hb ⟨i,eq⟩
    simp [S,fill,Function.update_of_ne src,embExt_off _ _ miss,embExt_off _ _ missB]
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
      (∀ k, cleanupWeight (S.L k) (S.R k) ≤ max (600*p.cells) (cleanupWeight (caller.L k) (caller.R k))) ∧
      (∀ k, k ≠ rowSource → S.L (base k) = caller.L (base k) ∧ S.R (base k) = caller.R (base k)) ∧
      ∀ k, S.L (out k) = caller.L (out k) ∧ S.R (out k) = caller.R (out k) := by
  intro W M inst record
  let X := moveRecordSeed p.w W record [] []
  let worker : Stacks T prime := ⟨caller.inp,caller.out,embExt ports X.L caller.L,embExt ports X.R caller.R⟩
  obtain ⟨S,_,_,pre,post,stock,keep⟩ := layout.seedBasis (p.w+1) W worker
  have regs k : S.L (ports k) = X.L k ∧ S.R (ports k) = X.R k := by
    obtain ⟨hl,hr⟩ := keep _ (Or.inl ⟨k,rfl⟩)
    simpa [worker,embExt_apply ports.injective] using And.intro hl hr
  obtain ⟨ready,empty⟩ := moveRecordStacks (w := p.w) (W := W) record (fun _ => blank) 0 [] []
    (fun z => by simp [readAt_nil_left,wordTape_nil]; rfl)
  refine ⟨S,ready.returnPayload (fun i _ => regs _) (fun z => ?_),pre,post,?_,?_,?_,?_⟩
  · change _ = readAt blank (S.L (ports _)) (S.R (ports _)) _
    rw [(regs _).1,(regs _).2]
    exact (ready.src z).symm
  · intro k hk
    exact ⟨(regs k).1.trans (empty k hk).1,(regs k).2.trans (empty k hk).2⟩
  · intro k
    apply (stock _ (basisSeedStock p A) (basisSeedStock p B) k).trans
    apply max_le (Nat.le_max_left ..)
    by_cases h : k ∈ Set.range ports
    · obtain ⟨i,rfl⟩ := h
      simpa [worker,embExt_apply ports.injective,X] using (recordSeedStock p i).trans
        (Nat.le_max_left (600*p.cells) (cleanupWeight (caller.L (ports i)) (caller.R (ports i))))
    · have miss i : ports i ≠ k := fun eq => h ⟨i,eq⟩
      simp [worker,embExt_off _ _ miss]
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

/-- Agreement on the private window suffices for the installed scalar program,
even when earlier MOVEs have changed the shared owner. -/
theorem SiteBasisLayout.windowEntry {T A B a b ports base out fan owner}
    (layout : SiteBasisLayout (T := T) A B a b ports base out fan owner)
    (w W : ℕ) [NeZero (prime^w)] (S D : Stacks T prime)
    (keep : ∀ k ∈ scalarWindowWork a b ports base out fan, D.L k = S.L k ∧ D.R k = S.R k)
    (pre : CopyBasisWorkspace w W A a S) (post : CopyBasisWorkspace w W B b S)
    (empty : ∀ k : Fin (rowSwapBlock.tapes+35), 35 ≤ k.val → S.L (ports k) = [] ∧ S.R (ports k) = []) :
    CopyBasisWorkspace w W A a D ∧ CopyBasisWorkspace w W B b D ∧
    (∀ k : Fin 35, k ≠ 24 → D.L ((scheduledRecordPorts ports) k) = S.L ((scheduledRecordPorts ports) k) ∧
      D.R ((scheduledRecordPorts ports) k) = S.R ((scheduledRecordPorts ports) k)) ∧
    ∀ k : Fin (rowSwapBlock.tapes+35), 35 ≤ k.val → D.L (ports k) = [] ∧ D.R (ports k) = [] := by
  have privateTape {n : ℕ} (bank : Fin n ↪ Fin T) (src : Fin n)
      (shared : bank src = fan (owner.castAdd 2))
      (off : ∀ i, i ≠ owner.castAdd 2 → fan i ∉ Set.range bank)
      (inside : ∀ i, bank i ∈ Set.range a ∨ bank i ∈ Set.range b ∨ bank i ∈ Set.range ports) i (ne : i ≠ src) :
      D.L (bank i) = S.L (bank i) ∧ D.R (bank i) = S.R (bank i) := by
    have miss : bank i ∉ Set.range fan := by
      rintro ⟨j,eq⟩
      by_cases hit : j = owner.castAdd 2
      · subst j
        exact ne (bank.injective (eq.symm.trans shared.symm))
      · exact off j hit ⟨i,eq.symm⟩
    apply keep
    simp only [scalarWindowWork,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
    exact ⟨miss,(inside i).imp_right (fun h => h.imp_right Or.inl)⟩
  have recPort := privateTape ports 24 (layout.recordSlot.symm.trans layout.fanSlot)
    (fun j hj => (layout.fanOff j hj).2.2.1) (fun i => Or.inr (Or.inr ⟨i,rfl⟩))
  refine ⟨?_,?_,?_,?_⟩
  · intro i ne h
    obtain ⟨hl,hr⟩ := privateTape a _ layout.fanSlot (fun j hj => (layout.fanOff j hj).1)
      (fun i => Or.inl ⟨i,rfl⟩) i ne
    simpa only [hl,hr] using pre i ne h
  · intro i ne h
    obtain ⟨hl,hr⟩ := privateTape b _ (layout.shared.symm.trans layout.fanSlot)
      (fun j hj => (layout.fanOff j hj).2.1) (fun i => Or.inr (Or.inl ⟨i,rfl⟩)) i ne
    simpa only [hl,hr] using post i ne h
  · intro k ne
    apply recPort
    exact fun eq => ne (Fin.ext (congrArg (fun x : Fin (rowSwapBlock.tapes+35) => x.val) eq))
  · intro k hk
    obtain ⟨hl,hr⟩ := recPort k (fun eq => by subst k; exact (by decide : ¬ 35 ≤ (24 : Fin (rowSwapBlock.tapes+35)).val) hk)
    exact ⟨hl.trans (empty k hk).1,hr.trans (empty k hk).2⟩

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

/-- Compose the installed MOVE programs for a selected phase, charging each
recursive child and each window's local work once. -/
theorem installedScalarPhaseRun (stage : Fin 9) (phase : StageRun) (afterCopy : Bool) :
    let J := Fin (selectedPhaseSchedule afterCopy).1.length
    let spec := fun j : J => basisOccurrence (.inr (selectedPhaseIndex afterCopy j))
    ∃ (A B : J → List (FlatCoordinateSchedule.Op 16)) (basisRate states : J → ℕ),
    ∀ {P U : Type} {T Q : ℕ} (middle : J → Pr P T Q prime U)
      (a : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (A j)) ↪ Fin T)
      (b : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (B j)) ↪ Fin T)
      (ports : J → Fin (rowSwapBlock.tapes+35) ↪ Fin T) (base : J → Fin rowT ↪ Fin T)
      (out : J → Fin (142081+2) ↪ Fin T) (fixed : Fin rowT ↪ Fin T)
      (returned fan : Fin (142081+2) ↪ Fin T) (aux : Fin 2 ↪ Fin T) (slots : List (Fin T)) (entry : P),
    let work := fun j => scalarWindowWork (a j) (b j) (ports j) (base j) (out j) fan
    (∀ k, k ∉ Set.range fixed → k ∉ Set.range returned → k ∈ slots) →
    (∀ j, SiteBasisLayout (A j) (B j) (a j) (b j) (ports j) (base j) (out j) fan ((spec j).owner stage phase)) →
    (∀ j, SiteIntervalLayout (ports j) (base j) (out j)) →
    (∀ i j, i ≠ j → (work i).Disjoint (work j)) →
    (∀ j k, k ≠ rowSource → base j k ∈ work j) → (∀ j k, out j k ∈ work j) →
    (∀ k, k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux →
      k ∉ Set.range fan ∧ ∀ j, k ∉ work j) →
    (∀ j, states j ≤ Q ∧ stateCount (FlatCoordinateCleanSchedule.program (A j)) ≤ Q ∧
      stateCount (FlatCoordinateCleanSchedule.program (B j)) ≤ Q) →
    ∃ (code : J → Pr P T Q prime U) (scalarRate : J → ℕ), ∀ host rate (setup swaps : J → ℕ),
    let limit := rate+(List.ofFn scalarRate).sum
    600 ≤ rate →
    (∀ j, SiteIntervalRun host (middle j) entry (ports j) (base j) fixed (out j) returned aux slots
      ((spec j).child stage phase) (limit+scalarRate j+(basisRate j+78)) (spec j).lo (spec j).hi 8
      (setup j) (swaps j) (spec j).ordered (spec j).fits) →
    ∀ (p : CutoffNodeInput) blocks, p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width → c.root.Positive →
      142080^(c.depth+1) ∣ c.root.rows → c.root.beforeH = blocks*prime^(64*c.root.width) →
      c.cutoff < c.node.width → MoveRowRun host (.call entry) fixed returned c
        (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let price := fun j => cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1))
      (scheduledChild prime p.node ((spec j).child stage phase))+
      (setup j+swaps j*swapVolumeRate p.w+basisRate j+390+3*(limit+scalarRate j)+scalarRate j+
        142081*(limit+33)+(work j).length*limit+2)*p.cells
    let W := p.stageWidth
    let M := prime^(p.w+1)
    let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
    let order := List.finRange (selectedPhaseSchedule afterCopy).1.length
    ∀ (caller : Stacks T prime), ∃ S : Stacks T prime,
    S.inp = caller.inp ∧ S.out = caller.out ∧
    (∀ k, (∀ j, k ∉ work j) → S.L k = caller.L k ∧ S.R k = caller.R k) ∧
    (∀ k, cleanupWeight (S.L k) (S.R k) ≤ max (600*p.cells) (cleanupWeight (caller.L k) (caller.R k))) ∧
    (∀ j k, k ≠ rowSource → S.L (base j k) = caller.L (base j k) ∧ S.R (base j k) = caller.R (base j k)) ∧
    (∀ j k, S.L (out j k) = caller.L (out j k) ∧ S.R (out j k) = caller.R (out j k)) ∧
    ∀ x u (parent : J → Stacks rowT prime),
    ScalarWindowReturn fan [] x 0 caller caller → caller.L (aux 0) = [] →
    (∀ j, SiteMoveReady (base j) fixed (out j) returned aux slots p rate caller (parent j)) →
    ∃ z F n, Exec host (order.foldr (fun j tail => (code j).seq tail) (.act .done)) (mk u S) n (mk z F) ∧
      z.user = u.user ∧ CleanupBound S F n ((List.ofFn price).sum+1) ∧
      ScalarWindowReturn fan (order.flatMap work) (invocationPhaseOutput (w := p.w+1) (W := W) stage phase afterCopy x)
        ((List.ofFn scalarRate).sum*p.cells) S F := by
  classical
  intro J spec
  choose A B basisRate states install using installedSiteScalarMove stage phase afterCopy
  refine ⟨A,B,basisRate,states,?_⟩
  intro P U T Q middle a b ports base out fixed returned fan aux slots entry work covers layout rowLayout apart baseIn outIn common cap
  have mem j k : k ∈ work j ↔ k ∉ Set.range fan ∧ (k ∈ Set.range (a j) ∨ k ∈ Set.range (b j) ∨
      k ∈ Set.range (ports j) ∨ k ∈ Set.range (base j) ∨ k ∈ Set.range (out j)) := by simp [work,scalarWindowWork]
  have free k (hk : k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux) := common k hk
  have banks j k hk := fun h => (free k hk).2 j ((mem j k).2 ⟨(free k hk).1,h⟩)
  choose code scalarRate run using fun j => install j (middle j) (a j) (b j) (ports j) (base j) fixed
    (out j) returned aux slots entry fan covers (layout j)
    (fun k => ⟨fun h => banks j _ (Or.inl ⟨k,rfl⟩) (Or.inl h),(common _ (Or.inl ⟨k,rfl⟩)).1⟩)
    (fun k => ⟨fun h => banks j _ (Or.inr (Or.inl ⟨k,rfl⟩)) (Or.inl h),(common _ (Or.inr (Or.inl ⟨k,rfl⟩))).1⟩)
    (fun k => by
      have off := banks j _ (Or.inr (Or.inr ⟨k,rfl⟩))
      have off := not_or.mp off
      have rest := not_or.mp off.2
      have banksOff := not_or.mp rest.2
      have ends := not_or.mp banksOff.2
      exact ⟨(common _ (Or.inr (Or.inr ⟨k,rfl⟩))).1,off.1,rest.1,banksOff.1,ends⟩)
    (cap j).1 (cap j).2.1 (cap j).2.2
  refine ⟨code,scalarRate,?_⟩
  intro host rate setup swaps limit large interval p blocks pos rows label wide D R smaller price W M inst order
    caller
  choose seed record pre post clean seedStock baseEq outEq using fun j => (layout j).seedRecord (rowLayout j) p caller
  obtain ⟨S,inpEq,outputEq,seeded,exterior⟩ := seedScalarPhase work apart caller seed
  have stock k : cleanupWeight (S.L k) (S.R k) ≤ max (600*p.cells) (cleanupWeight (caller.L k) (caller.R k)) := by
    by_cases h : ∃ j, k ∈ work j
    · obtain ⟨j,hj⟩ := h
      rw [(seeded j k hj).1,(seeded j k hj).2]
      exact seedStock j k
    · have eq := exterior k (fun j hj => h ⟨j,hj⟩)
      rw [eq.1,eq.2]
      exact Nat.le_max_right ..
  have privateRow j k (ne : k ≠ rowSource) : S.L (base j k) = caller.L (base j k) ∧ S.R (base j k) = caller.R (base j k) := by
    obtain ⟨l,r⟩ := seeded j _ (baseIn j k ne)
    exact ⟨l.trans (baseEq j k ne).1,r.trans (baseEq j k ne).2⟩
  have output j k : S.L (out j k) = caller.L (out j k) ∧ S.R (out j k) = caller.R (out j k) := by
    obtain ⟨l,r⟩ := seeded j _ (outIn j k)
    exact ⟨l.trans (outEq j k).1,r.trans (outEq j k).2⟩
  refine ⟨S,inpEq,outputEq,exterior,stock,privateRow,output,?_⟩
  intro x u parent compact tmp initial
  have fanEq k := exterior (fan k) (fun j hk => ((mem j _).1 hk).1 ⟨k,rfl⟩)
  have view : embStk fan S = embStk fan caller := by
    apply Stacks.ext
    · exact inpEq
    · exact outputEq
    · exact funext (fun k => (fanEq k).1)
    · exact funext (fun k => (fanEq k).2)
  have start : ScalarWindowReturn fan [] x 0 S S := by
    refine ⟨?_,?_,fun _ => by simp,by simp,fun _ _ _ => ⟨rfl,rfl⟩⟩
    · unfold HelperFan
      rw [view]
      exact compact.fanData
    · intro k
      rw [(fanEq _).1,(fanEq _).2]
      exact compact.words k
  have auxEq := exterior (aux 0) (common _ (Or.inr (Or.inr ⟨0,rfl⟩))).2
  have shared k hk := exterior k (common k hk).2
  have bounded k (old : cleanupWeight (caller.L k) (caller.R k) ≤ rate*p.cells) :=
    (stock k).trans (max_le (Nat.mul_le_mul_right _ large) old)
  have entryReady j : SiteMoveReady (base j) fixed (out j) returned aux slots p rate S (parent j) := by
    have old := initial j
    refine ⟨old.controls,old.empty,?_,bounded _ old.payload,fun k hk off => bounded _ (old.exterior k hk off),?_,?_,?_,?_,?_⟩
    · intro k ne
      exact ⟨(privateRow j k ne).1.trans (old.loaded k ne).1,(privateRow j k ne).2.trans (old.loaded k ne).2⟩
    · intro k
      obtain ⟨l,r⟩ := shared _ (Or.inl ⟨k,rfl⟩)
      exact ⟨l.trans (old.fixedFree k).1,r.trans (old.fixedFree k).2⟩
    · intro k
      obtain ⟨l,r⟩ := shared _ (Or.inr (Or.inl ⟨k,rfl⟩))
      exact ⟨l.trans (old.returnedFree k).1,r.trans (old.returnedFree k).2⟩
    · intro k
      exact ⟨(output j k).1.trans (old.outFree k).1,(output j k).2.trans (old.outFree k).2⟩
    · exact auxEq.2.trans old.tmp
    · exact (shared _ (Or.inr (Or.inr ⟨1,rfl⟩))).2.trans old.saved
  apply preparedSitePhase stage phase afterCopy host fan p rate large code work scalarRate price base out fixed returned
    aux slots parent (fun j k hk => ((mem j k).1 hk).1) apart baseIn outIn common x u S start entryReady
  intro j data v E live same tmpEq stock ready
  obtain ⟨forward,backward,regs,scratch⟩ := (layout j).windowEntry _ _ (seed j) E
    (fun k hk => ⟨((same k hk).1).trans (seeded j k hk).1,((same k hk).2).trans (seeded j k hk).2⟩) (pre j) (post j) (clean j)
  exact run j host limit (setup j) (swaps j) (by dsimp [limit]; omega) (interval j) p blocks pos rows label wide D R
    smaller _ _ _ _ data v E (parent j) (seed j) live regs (record j) scratch ready (tmpEq.trans (auxEq.1.trans tmp)) stock forward backward

end IntegerMultBounds.MathlibTM2.M6.BitNode
