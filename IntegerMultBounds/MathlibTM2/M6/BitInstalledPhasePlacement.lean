module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledSitePhase
import IntegerMultBounds.MathlibTM2.M6.BitCompactWorkerSeeds
import IntegerMultBounds.MathlibTM2.M6.BitRecursiveBandCounters

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

/-- A phase's header banks viewed through the very same tape embeddings as
its interval programs. Only the header writer uses the intermediate banks. -/
structure PhaseHeaderLayout {n T : ℕ} (A B : Fin n → List (FlatCoordinateSchedule.Op 16))
    (a : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (A j)) ↪ Fin T)
    (b : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (B j)) ↪ Fin T)
    (ports : Fin n → Fin (rowSwapBlock.tapes+35) ↪ Fin T) (base : Fin n → Fin rowT ↪ Fin T)
    (out : Fin n → Fin (142081+2) ↪ Fin T) (fan : Fin (142081+2) ↪ Fin T) where
  L : ℕ
  H : Fin n → ℕ
  inner : ∀ j, Fin L ↪ Fin (H j)
  record : Fin (rowSwapBlock.tapes+35) ↪ Fin L
  row : Fin rowT ↪ Fin L
  result : Fin (142081+2) ↪ Fin L
  rows : SiteIntervalLayout record row result
  owner : ∀ j, Fin (142081+2) ↪ Fin (H j)
  pre : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (A j)) ↪ Fin (H j)
  post : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (B j)) ↪ Fin (H j)
  header : ∀ j, SiteHeaderLayout (inner j) record (owner j) (A j) (B j) (pre j) (post j)
  bank : ∀ j, Fin (H j) ↪ Fin T
  atOwner : ∀ j h, bank j (owner j h) = fan h
  atPre : ∀ j, (pre j).trans (bank j) = a j
  atPost : ∀ j, (post j).trans (bank j) = b j
  atRecord : ∀ j, (record.trans (inner j)).trans (bank j) = ports j
  atRow : ∀ j, (row.trans (inner j)).trans (bank j) = base j
  atResult : ∀ j, (result.trans (inner j)).trans (bank j) = out j
  separate : ∀ i k, (∀ h, owner i h ≠ k) → ∀ j, j ≠ i → ∀ l, bank j l ≠ bank i k

/-- Allocate a finite family of interval sites around the same owner fan. The
disjointness of the cleared tape lists persists under placement in the node. -/
theorem placeIntervalSites {J : Type} [Fintype J] (owner : J → Fin 142081) {L : ℕ}
    (base : Fin rowT ↪ Fin L) (out : Fin (142081+2) ↪ Fin L) (apart : ∀ j k, base j ≠ out k) :
    let N := rowSwapBlock.tapes+35
    let ports := Fin.castAddEmb L (n := N)
    let src := (scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24
    let share := Record.payloadBank src (base rowSource)
    let row := base.trans share
    let result := out.trans share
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
    (∀ {n : ℕ} (part : Fin n ↪ J), ∃ headers : PhaseHeaderLayout (A ∘ part) (B ∘ part)
      (fun j => enter (part j)) (fun j => leave (part j)) (fun j => ports.trans (embed (part j)))
      (fun j => row.trans (embed (part j))) (fun j => result.trans (embed (part j))) full,
      ∀ j k, headers.bank j k ∈ Set.range outer) ∧
    (∀ j, SiteBasisLayout (A j) (B j) (enter j) (leave j) (ports.trans (embed j))
      (row.trans (embed j)) (result.trans (embed j)) full (owner j)) ∧
    (∀ j k, k ∈ work j → k ∉ Set.range full ∧ k ∈ Set.range outer) ∧
    (∀ i j, i ≠ j → (work i).Disjoint (work j)) ∧
    (∀ j k, k ≠ rowSource → (embed j) (row k) ∈ work j) ∧
    ∀ j k, (embed j) (result k) ∈ work j := by
  classical
  intro N ports src share row result A B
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
  refine ⟨?_,placed,?_,?_,?_,?_⟩
  · intro n part
    refine ⟨{ L := N+L, H := H ∘ part, inner := fun j => inner (part j), record := ports,
              row := row, result := result, rows := localLayout, owner := fun j => owners (part j),
              pre := fun j => pre (part j), post := fun j => post (part j),
              header := fun j => (headers (part j)).some, bank := fun j => place (part j),
              atOwner := fun j k => congrArg outer (atOwner (part j) k),
              atPre := fun _ => rfl, atPost := fun _ => rfl, atRecord := fun _ => rfl,
              atRow := fun _ => rfl, atResult := fun _ => rfl,
              separate := fun i k off j ne l => outer.injective.ne
                ((separate (part i) k off).2 (part j) (part.injective.ne ne) l) },fun _ _ => ⟨_,rfl⟩⟩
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

/-- Redirect the two control tapes while keeping the selected owner and all
interval tapes fixed. Clearing the private workspace uses exactly the same list. -/
theorem SiteBasisLayout.changeControls {T A B a b ports base out fan owner}
    (layout : SiteBasisLayout (T := T) A B a b ports base out fan owner)
    (localFan : Fin (142081+2) ↪ Fin T)
    (owners : ∀ i : Fin 142081, localFan (i.castAdd 2) = fan (i.castAdd 2))
    (privateControl : ∀ i : Fin 2, let k := localFan (i.natAdd 142081)
      k ∉ Set.range a ∧ k ∉ Set.range b ∧ k ∉ Set.range ports ∧ k ∉ Set.range base ∧ k ∉ Set.range out) :
    SiteBasisLayout A B a b ports base out localFan owner ∧
      scalarWindowWork a b ports base out localFan = scalarWindowWork a b ports base out fan := by
  have placed : SiteBasisLayout A B a b ports base out localFan owner := by
    refine {layout with fanSlot := layout.fanSlot.trans (owners owner).symm, fanOff := ?_}
    intro i ne
    induction i using Fin.addCases with
    | left j => rw [owners]; exact layout.fanOff _ ne
    | right j => exact privateControl j
  refine ⟨placed,?_⟩
  unfold scalarWindowWork
  apply List.filter_congr
  intro k _
  by_cases hit : k ∈ Set.range a ∨ k ∈ Set.range b ∨ k ∈ Set.range ports ∨ k ∈ Set.range base ∨ k ∈ Set.range out
  · have onlyOwner {f : Fin (142081+2) ↪ Fin T} (h : SiteBasisLayout A B a b ports base out f owner) :
        k ∈ Set.range f ↔ k = a (segmentSource A) := by
      constructor
      · rintro ⟨i,rfl⟩
        by_cases eq : i = owner.castAdd 2
        · exact eq ▸ h.fanSlot.symm
        · obtain ⟨ha,hb,hp,hr,ho⟩ := h.fanOff i eq
          exact False.elim (hit.elim ha (fun t => t.elim hb (fun u => u.elim hp (fun v => v.elim hr ho))))
      · exact fun eq => ⟨owner.castAdd 2,h.fanSlot.symm.trans eq.symm⟩
    simp only [onlyOwner layout,onlyOwner placed]
  · simp only [hit,and_false]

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

/-- Execute the shared header writer on the allocated scalar banks. Its private
basis outputs are read through the same embeddings as the installed MOVE. -/
theorem writeScalarHeaders {n L T Q : ℕ} {P U : Type}
    (H : Fin n → ℕ) (inner : ∀ j, Fin L ↪ Fin (H j)) (ports : Fin (rowSwapBlock.tapes+35) ↪ Fin L)
    (row : Fin rowT ↪ Fin L) (out : Fin (142081+2) ↪ Fin L) (rows : SiteIntervalLayout ports row out)
    (fan : ∀ j, Fin (142081+2) ↪ Fin (H j)) (A B : Fin n → List (FlatCoordinateSchedule.Op 16))
    (a : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (A j)) ↪ Fin (H j))
    (b : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (B j)) ↪ Fin (H j))
    (header : ∀ j, SiteHeaderLayout (inner j) ports (fan j) (A j) (B j) (a j) (b j))
    (bank : ∀ j, Fin (H j) ↪ Fin T) (full : Fin (142081+2) ↪ Fin T)
    (atOwner : ∀ j h, bank j (fan j h) = full h) (caller : Fin 6 ↪ Fin T) (cut : Fin T)
    (away : ∀ j l k, bank j l ≠ caller k) (offCut : ∀ j l, bank j l ≠ cut)
    (tmp : cut ≠ caller 4) (saved : cut ≠ caller 5)
    (separate : ∀ i k, (∀ h, fan i h ≠ k) → ∀ j, j ≠ i → ∀ l, bank j l ≠ bank i k) :
    let regs := fun j => ports.trans (inner j)
    let writes := fun j k => (∃ i : Fin (rowSwapBlock.tapes+35), i.val ≠ 24 ∧ regs j i = k) ∨
      k ∈ Set.range (header j).pre ∨ k ∈ Set.range (header j).post
    let work := fun j => scalarWindowWork ((a j).trans (bank j)) ((b j).trans (bank j))
      ((regs j).trans (bank j)) ((row.trans (inner j)).trans (bank j)) ((out.trans (inner j)).trans (bank j)) full
    ∃ code, ∀ (host : P → Pr P T Q prime U) (p : CutoffNodeInput) u (S : Stacks T prime),
      let w := p.w
      let W := p.stageWidth
      let M := prime^(w+1)
      let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
      S.R cut = binSyms (A := prime) p.root.width.size p.cutoff → 0 < W → S.R (caller 0) = binSyms M.size M → S.R (caller 1) = binSyms W.size W →
      S.R (caller 2) = binSyms 1 1 → S.R (caller 3) = binSyms (w+1).size (w+1) →
      S.R (caller 4) = [] → S.R (caller 5) = [] →
      (∀ j k, writes j k → S.L (bank j k) = [] ∧ S.R (bank j k) = []) →
      ∃ z F t, Exec host code (mk u S) t (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F t (178*n*(M^16*W)+n*(8*(S.R cut).length+6)+2) ∧
        (∀ j (k : Fin (rowSwapBlock.tapes+35)), k.val ≠ 24 → let X := moveRecordSeed w W (S.R cut) [] []
          F.L (bank j (regs j k)) = X.L k ∧ F.R (bank j (regs j k)) = X.R k) ∧
        (∀ j, CopyBasisWorkspace (w+1) W (A j) ((a j).trans (bank j)) F ∧
          CopyBasisWorkspace (w+1) W (B j) ((b j).trans (bank j)) F) ∧
        (∀ k, cleanupWeight (F.L k) (F.R k) ≤ max (600*p.cells) (cleanupWeight (S.L k) (S.R k))) ∧
        (∀ j h, let k := bank j (fan j h)
          F.L k = S.L k ∧ F.R k = S.R k) ∧
        (∀ j h, let k := bank j (inner j (row h))
          F.L k = S.L k ∧ F.R k = S.R k) ∧
        (∀ j h, let k := bank j (inner j (out h))
          F.L k = S.L k ∧ F.R k = S.R k) ∧
        (∀ k, (∀ j, k ∉ work j) →
          F.L k = S.L k ∧ F.R k = S.R k) ∧
        ∀ k, (∀ j l, writes j l → bank j l ≠ k) → F.L k = S.L k ∧ F.R k = S.R k := by
  intro regs writes work
  have apart i k (h : writes i k) := separate i k (by
    rcases h with ⟨l,ne,rfl⟩ | ⟨l,rfl⟩ | ⟨l,rfl⟩
    · exact (header i).owned.recordPrivate l ne
    · exact (header i).owned.reversePrivate l
    · exact (header i).owned.forwardPrivate l)
  obtain ⟨code,run⟩ := loadCompactWorkerHeaders (Empty.elim : Empty → Pr Empty T Q prime U) H regs (fun i => (header i).worker) bank fan caller cut
    away offCut tmp saved (fun i => (header i).owned) apart
  let idBank := Function.Embedding.refl (Fin T)
  refine ⟨embProg idBank Empty.elim code,?_⟩
  intro host p u S w W M inst cutoff pos modulus width unit atom scratch buffer empty
  obtain ⟨v,E,t,innerExec,same,paid,stored,frame⟩ := run w W u S pos modulus width unit atom scratch buffer empty
  obtain ⟨z,F,exec,_,lifted,view,_⟩ := exec_emb idBank.injective (body' := host) (ι := Empty.elim)
    (fun e => nomatch e) innerExec u (by cases u; simp [idBank,embDn,Function.comp_def]) S rfl
  change F = E at view
  subst E
  have user := lifted.trans same
  have banks j := recordBasisStacks_banks (regs j) (header j).pre (header j).post
    (fun i => (header j).preOff (ports i)) (fun i => (header j).postOff (ports i)) (header j).separate
    (moveRecordSeed w W (S.R cut) [] []) (basisHeaderStacks (A j) (w+1) W) (basisHeaderStacks (B j) (w+1) W)
  have localFrame j k (unused : ¬ writes j k) : F.L (bank j k) = S.L (bank j k) ∧ F.R (bank j k) = S.R (bank j k) := by
    apply frame
    intro i l used eq
    by_cases hit : i = j
    · subst i
      exact unused ((bank j).injective eq ▸ used)
    · exact apart i l used j (Ne.symm hit) k eq.symm
  have rowFrame j k (off : ∀ i : Fin (rowSwapBlock.tapes+35), i.val ≠ 24 → ports i ≠ k) :
      F.L (bank j (inner j k)) = S.L (bank j (inner j k)) ∧ F.R (bank j (inner j k)) = S.R (bank j (inner j k)) := by
    apply localFrame
    rintro (⟨i,ne,eq⟩ | ⟨i,eq⟩ | ⟨i,eq⟩)
    · exact off i ne ((inner j).injective eq)
    · exact (header j).preOff k i eq.symm
    · exact (header j).postOff k i eq.symm
  refine ⟨z,F,t,exec,user,paid,?_,?_,?_,?_,fun j h => rowFrame j _ (fun i ne eq =>
    rows.privatePort i ne ⟨h,eq.symm⟩),fun j h => rowFrame j _ (fun i _ eq => rows.freeOut h ⟨i,eq⟩),?_,frame⟩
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

  · intro k
    by_cases hit : ∃ j l, writes j l ∧ bank j l = k
    · obtain ⟨j,l,used,rfl⟩ := hit
      obtain ⟨hl,hr⟩ := stored j l used
      apply Nat.le_trans _ (Nat.le_max_left ..)
      rcases used with ⟨i,ne,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
      · rw [hl.trans ((banks j).1 i).1,hr.trans ((banks j).1 i).2,cutoff]
        exact recordSeedStock p i
      · rw [hl.trans ((banks j).2.1 i).1,hr.trans ((banks j).2.1 i).2]
        exact basisSeedStock p (A j) i
      · rw [hl.trans ((banks j).2.2 i).1,hr.trans ((banks j).2.2 i).2]
        exact basisSeedStock p (B j) i
    · obtain ⟨hl,hr⟩ := frame k (fun j l used eq => hit ⟨j,l,used,eq⟩)
      rw [hl,hr]
      exact Nat.le_max_right ..

  · intro j h
    apply localFrame
    rintro (⟨i,ne,eq⟩ | ⟨i,eq⟩ | ⟨i,eq⟩)
    · exact (header j).owned.recordPrivate i ne h eq.symm
    · exact (header j).owned.reversePrivate i h eq.symm
    · exact (header j).owned.forwardPrivate i h eq.symm

  · intro k off
    by_cases owned : k ∈ Set.range full
    · obtain ⟨h,rfl⟩ := owned
      apply frame
      intro j l used eq
      have same := (bank j).injective (eq.trans (atOwner j h).symm)
      rcases used with ⟨i,ne,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact (header j).owned.recordPrivate i ne h same.symm
      · exact (header j).owned.reversePrivate i h same.symm
      · exact (header j).owned.forwardPrivate i h same.symm
    have unused j : k ∉ Set.range ((regs j).trans (bank j)) ∧
        k ∉ Set.range ((a j).trans (bank j)) ∧ k ∉ Set.range ((b j).trans (bank j)) := by
      have h := off j
      simp only [work,scalarWindowWork,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,
        and_iff_right owned,not_or] at h
      exact ⟨h.2.2.1,h.1,h.2.1⟩
    by_cases hit : ∃ j l, writes j l ∧ bank j l = k
    · obtain ⟨j,l,used,rfl⟩ := hit
      obtain ⟨hl,hr⟩ := stored j l used
      obtain ⟨sl,sr⟩ := empty j l used
      rcases used with ⟨i,ne,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact False.elim ((unused j).1 ⟨i,rfl⟩)
      · by_cases src : i = segmentSource (A j)
        · subst i
          rw [hl.trans ((banks j).2.1 _).1,hr.trans ((banks j).2.1 _).2,sl,sr]
          simp [basisHeaderStacks,segmentSource]
        · exact False.elim ((unused j).2.1 ⟨i,congrArg (bank j) ((header j).enters i src)⟩)
      · by_cases src : i = segmentSource (B j)
        · subst i
          rw [hl.trans ((banks j).2.2 _).1,hr.trans ((banks j).2.2 _).2,sl,sr]
          simp [basisHeaderStacks,segmentSource]
        · exact False.elim ((unused j).2.2 ⟨i,congrArg (bank j) ((header j).leaves i src)⟩)
    · exact frame k (fun j l used eq => hit ⟨j,l,used,eq⟩)

-- The existential seed construction is available in 905d02fa.

def PhaseHeaderLayout.writes {n T A B a b ports base out fan}
    (layout : @PhaseHeaderLayout n T A B a b ports base out fan) j (k : Fin (layout.H j)) : Prop :=
  (∃ i : Fin (rowSwapBlock.tapes+35), i.val ≠ 24 ∧ (layout.record.trans (layout.inner j)) i = k) ∨
    k ∈ Set.range (layout.header j).pre ∨ k ∈ Set.range (layout.header j).post

/-- A completed phase preserves blank tapes outside the owner fan, including
any private tape that it used and cleared. -/
theorem ScalarWindowReturn.preservesBlank {T V fan work data growth} {S F : Stacks T prime}
    (done : ScalarWindowReturn (V := V) fan work data growth S F) {k : Fin T}
    (off : k ∉ Set.range fan) (empty : S.L k = [] ∧ S.R k = []) : F.L k = [] ∧ F.R k = [] := by
  by_cases used : k ∈ work
  · exact done.empty k used
  · obtain ⟨l,r⟩ := done.frame k off used
    exact ⟨l.trans empty.1,r.trans empty.2⟩

/-- The only header information needed between phases is which private
destinations must be blank. Each destination lies outside the owner fan. -/
structure PhaseHeaderDestinations {T : ℕ} (fan : Fin (142081+2) ↪ Fin T) where
  tapes : Set (Fin T)
  outside : ∀ k ∈ tapes, k ∉ Set.range fan

def PhaseHeaderDestinations.Blank {T fan} (dest : @PhaseHeaderDestinations T fan) (S : Stacks T prime) : Prop :=
  ∀ k ∈ dest.tapes, S.L k = [] ∧ S.R k = []

theorem PhaseHeaderDestinations.blankAfter {T fan} (dest : @PhaseHeaderDestinations T fan) {V work data growth S F}
    (done : ScalarWindowReturn (V := V) fan work data growth S F) (empty : dest.Blank S) : dest.Blank F :=
  fun k used => done.preservesBlank (dest.outside k used) (empty k used)

def PhaseHeaderLayout.destinations {n T A B a b ports base out fan}
    (layout : @PhaseHeaderLayout n T A B a b ports base out fan) : PhaseHeaderDestinations fan where
  tapes := {t | ∃ j k, layout.writes j k ∧ layout.bank j k = t}
  outside := by
    rintro _ ⟨j,k,used,rfl⟩ ⟨h,eq⟩
    have hit := (layout.bank j).injective ((layout.atOwner j h).trans eq)
    rcases used with ⟨i,ne,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact (layout.header j).owned.recordPrivate i ne h hit
    · exact (layout.header j).owned.reversePrivate i h hit
    · exact (layout.header j).owned.forwardPrivate i h hit

structure PhaseHeaderSource {T : ℕ} (source : Fin 6 ↪ Fin T) (cut : Fin T)
    (p : CutoffNodeInput) (S : Stacks T prime) : Prop where
  cutoff : S.R cut = binSyms p.root.width.size p.cutoff
  modulus : let M := prime^(p.w+1); S.R (source 0) = binSyms M.size M
  width : S.R (source 1) = binSyms p.stageWidth.size p.stageWidth
  unit : S.R (source 2) = binSyms 1 1
  atom : S.R (source 3) = binSyms (p.w+1).size (p.w+1)
  scratch : S.R (source 4) = []
  saved : S.R (source 5) = []

theorem PhaseHeaderSource.afterPhase {T V fan work data growth} {S F : Stacks T prime}
    {source cut p} (input : PhaseHeaderSource source cut p S)
    (done : ScalarWindowReturn (V := V) fan work data growth S F)
    (off : ∀ k, k = cut ∨ k ∈ Set.range source → k ∉ Set.range fan ∧ k ∉ work) :
    PhaseHeaderSource source cut p F := by
  have keep k h := (done.frame k (off k h).1 (off k h).2).2
  have word i := keep (source i) (Or.inr ⟨i,rfl⟩)
  exact ⟨(keep cut (Or.inl rfl)).trans input.cutoff,(word 0).trans input.modulus,
    (word 1).trans input.width,(word 2).trans input.unit,(word 3).trans input.atom,
    (word 4).trans input.scratch,(word 5).trans input.saved⟩

theorem PhaseHeaderLayout.writer {n T A B a b ports base out fan}
    (layout : @PhaseHeaderLayout n T A B a b ports base out fan)
    {P U : Type} {Q : ℕ} (caller : Fin 6 ↪ Fin T) (cut : Fin T)
    (away : ∀ j l k, layout.bank j l ≠ caller k) (offCut : ∀ j l, layout.bank j l ≠ cut)
    (tmp : cut ≠ caller 4) (saved : cut ≠ caller 5) :
    ∃ code, ∀ (host : P → Pr P T Q prime U) (p : CutoffNodeInput) u (S : Stacks T prime),
      let W := p.stageWidth
      let M := prime^(p.w+1)
      let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
      let archive := binSyms (A := prime) p.root.width.size p.cutoff
      S.R cut = archive → 0 < W → S.R (caller 0) = binSyms M.size M → S.R (caller 1) = binSyms W.size W →
      S.R (caller 2) = binSyms 1 1 → S.R (caller 3) = binSyms (p.w+1).size (p.w+1) →
      S.R (caller 4) = [] → S.R (caller 5) = [] →
      (∀ j k, layout.writes j k → S.L (layout.bank j k) = [] ∧ S.R (layout.bank j k) = []) →
      ∃ z F t, Exec host code (Host.mk u S) t (Host.mk z F) ∧ z.user = u.user ∧
        CleanupBound S F t (178*n*p.cells+n*(8*archive.length+6)+2) ∧
        (∀ j (k : Fin (rowSwapBlock.tapes+35)), k.val ≠ 24 → let X := moveRecordSeed p.w W archive [] []
          F.L (ports j k) = X.L k ∧ F.R (ports j k) = X.R k) ∧
        (∀ j, CopyBasisWorkspace (p.w+1) W (A j) (a j) F ∧ CopyBasisWorkspace (p.w+1) W (B j) (b j) F) ∧
        (∀ k, cleanupWeight (F.L k) (F.R k) ≤ max (600*p.cells) (cleanupWeight (S.L k) (S.R k))) ∧
        (∀ j k, F.L (base j k) = S.L (base j k) ∧ F.R (base j k) = S.R (base j k)) ∧
        (∀ j k, F.L (out j k) = S.L (out j k) ∧ F.R (out j k) = S.R (out j k)) ∧
        ∀ k, (∀ j, k ∉ scalarWindowWork (a j) (b j) (ports j) (base j) (out j) fan) →
          F.L k = S.L k ∧ F.R k = S.R k := by
  obtain ⟨code,run⟩ := writeScalarHeaders (P := P) (U := U) (Q := Q) layout.H layout.inner layout.record
    layout.row layout.result layout.rows layout.owner A B layout.pre layout.post layout.header layout.bank fan
    layout.atOwner caller cut away offCut tmp saved layout.separate
  refine ⟨code,?_⟩
  intro host p u S W M inst archive cutoff pos modulus width unit atom scratch buffer blankWork
  obtain ⟨z,F,t,exec,user,paid,written,basis,stock,_,rowEq,outEq,frame,_⟩ :=
    run host p u S cutoff pos modulus width unit atom scratch buffer blankWork
  refine ⟨z,F,t,exec,user,by simpa only [cutoff,p.stageCells] using paid,?_,?_,stock,?_,?_,?_⟩
  · intro j k ne
    rw [← layout.atRecord j,← cutoff]
    exact written j k ne
  · intro j
    simpa only [layout.atPre,layout.atPost] using basis j
  · intro j k
    rw [← layout.atRow j]
    exact rowEq j k
  · intro j k
    rw [← layout.atResult j]
    exact outEq j k
  · intro k off
    apply frame k
    intro j
    simpa only [layout.atPre,layout.atPost,layout.atRecord,layout.atRow,layout.atResult] using off j

/-- The header writer initializes every record port except the live payload.
Embed the canonical seed to witness the record read at this window. -/
theorem writtenWindowRecord {T w W : ℕ} (ports : Fin (rowSwapBlock.tapes+35) ↪ Fin T)
    (archive : List (Fin (prime+4))) (S : Stacks T prime)
    (written : ∀ k : Fin (rowSwapBlock.tapes+35), k.val ≠ 24 →
      let X := moveRecordSeed w W archive [] []
      S.L (ports k) = X.L k ∧ S.R (ports k) = X.R k) :
    let M := prime^(w+1)
    ∃ seed : Stacks T prime,
      RecordReady (b := prime) (w := w) (d := 16) (W := W) (scheduledRecordPorts ports)
        M.size W.size archive SparseRoleCircuit.encode (fun _ => blank) (fun _ => blank) 0 0 (fun _ => 0) seed ∧
      (∀ k : Fin 35, k ≠ 24 → let l := scheduledRecordPorts ports k
        S.L l = seed.L l ∧ S.R l = seed.R l) ∧
      ∀ k : Fin (rowSwapBlock.tapes+35), 35 ≤ k.val → S.L (ports k) = [] ∧ S.R (ports k) = [] := by
  let X := moveRecordSeed w W archive [] []
  let seed : Stacks T prime := ⟨[],[],embExt ports X.L (fun _ => []),embExt ports X.R (fun _ => [])⟩
  have view k : seed.L (ports k) = X.L k ∧ seed.R (ports k) = X.R k := by
    simp [seed,embExt_apply ports.injective]
  obtain ⟨stored,empty⟩ := moveRecordStacks (w := w) (W := W) archive (fun _ => blank) 0 [] []
    (fun z => by simp [readAt_nil_left,wordTape_nil]; rfl)
  refine ⟨seed,stored.returnPayload (output := fun _ => 0) (fun _ _ => view _) ?_,?_,?_⟩
  · intro z
    change _ = readAt blank (seed.L (ports _)) (seed.R (ports _)) _
    rw [(view _).1,(view _).2]
    exact (stored.src z).symm
  · intro k ne
    let l := (scheduledRecordPorts (Function.Embedding.refl (Fin (rowSwapBlock.tapes+35)))) k
    have off : l.val ≠ 24 := fun eq => ne (Fin.ext eq)
    exact ⟨(written l off).1.trans (view l).1.symm,(written l off).2.trans (view l).2.symm⟩
  · intro k hk
    exact ⟨(written k (by omega)).1.trans (empty k hk).1,(written k (by omega)).2.trans (empty k hk).2⟩

/-- Header preparation preserves compact owner words and all row-entry bounds
when it preserves the shared ports and writes only bounded private stock. -/
theorem preparedPhaseEntry {J : Type} {T V : ℕ} {p : CutoffNodeInput} {rate : ℕ}
    {base : J → Fin rowT ↪ Fin T} {out : J → Fin (142081+2) ↪ Fin T} {fixed : Fin rowT ↪ Fin T}
    {fan returned : Fin (142081+2) ↪ Fin T} {aux : Fin 2 ↪ Fin T} {slots : List (Fin T)}
    {caller S : Stacks T prime} {parent : J → Stacks rowT prime} {x : Fin 142081 → Fin V → ZMod 2}
    (large : 600 ≤ rate)
    (stockBound : ∀ k, cleanupWeight (S.L k) (S.R k) ≤ max (600*p.cells) (cleanupWeight (caller.L k) (caller.R k)))
    (shared : ∀ k, k ∈ Set.range fan ∨ k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux →
      S.L k = caller.L k ∧ S.R k = caller.R k)
    (rowEq : ∀ j k, S.L (base j k) = caller.L (base j k) ∧ S.R (base j k) = caller.R (base j k))
    (outEq : ∀ j k, S.L (out j k) = caller.L (out j k) ∧ S.R (out j k) = caller.R (out j k))
    (compact : ScalarWindowReturn fan [] x 0 caller caller) (auxBlank : caller.L (aux 0) = [])
    (initial : ∀ j, SiteMoveReady (base j) fixed (out j) returned aux slots p rate caller (parent j)) :
    ScalarWindowReturn fan [] x 0 S S ∧ S.L (aux 0) = [] ∧
      ∀ j, SiteMoveReady (base j) fixed (out j) returned aux slots p rate S (parent j) := by
  have fanEq k := shared (fan k) (Or.inl ⟨k,rfl⟩)
  have start : ScalarWindowReturn fan [] x 0 S S := by
    refine ⟨?_,?_,fun _ => by simp,by simp,fun _ _ _ => ⟨rfl,rfl⟩⟩
    · intro i h
      simpa only [embStk,Function.comp_apply,(fanEq i).1,(fanEq i).2] using compact.fanData i h
    · intro i
      rw [(fanEq _).1,(fanEq _).2]
      exact compact.words i
  have auxEq k := shared (aux k) (Or.inr (Or.inr (Or.inr ⟨k,rfl⟩)))
  have tmp := (auxEq 0).1.trans auxBlank
  have bounded k (old : cleanupWeight (caller.L k) (caller.R k) ≤ rate*p.cells) :=
    (stockBound k).trans (max_le (Nat.mul_le_mul_right _ large) old)
  have entryReady j : SiteMoveReady (base j) fixed (out j) returned aux slots p rate S (parent j) := by
    have old := initial j
    refine ⟨old.controls,old.empty,?_,bounded _ old.payload,fun k hk off => bounded _ (old.exterior k hk off),?_,?_,?_,?_,?_⟩
    · intro k ne
      exact ⟨(rowEq j k).1.trans (old.loaded k ne).1,(rowEq j k).2.trans (old.loaded k ne).2⟩
    · intro k
      obtain ⟨l,r⟩ := shared _ (Or.inr (Or.inl ⟨k,rfl⟩))
      exact ⟨l.trans (old.fixedFree k).1,r.trans (old.fixedFree k).2⟩
    · intro k
      obtain ⟨l,r⟩ := shared _ (Or.inr (Or.inr (Or.inl ⟨k,rfl⟩)))
      exact ⟨l.trans (old.returnedFree k).1,r.trans (old.returnedFree k).2⟩
    · intro k
      exact ⟨(outEq j k).1.trans (old.outFree k).1,(outEq j k).2.trans (old.outFree k).2⟩
    · exact (auxEq 0).2.trans old.tmp
    · exact (auxEq 1).2.trans old.saved
  exact ⟨start,tmp,entryReady⟩

noncomputable def installedMoveWindowPrice {T : ℕ} (stage : Fin 9) (phase : StageRun) (afterCopy : Bool)
    (work : Fin (selectedPhaseSchedule afterCopy).1.length → List (Fin T))
    (basisRate scalarRate : Fin (selectedPhaseSchedule afterCopy).1.length → ℕ)
    (setup : NodeIntervalSite → ℕ → ℕ) (swaps : NodeIntervalSite → ℕ) (limit : ℕ) (p : CutoffNodeInput) (D R : ℝ) :
    Fin (selectedPhaseSchedule afterCopy).1.length → ℕ :=
  let spec := fun j => basisOccurrence (.inr (selectedPhaseIndex afterCopy j))
  let index := fun j => (Sum.inl (stage,phase,Sum.inr (selectedPhaseIndex afterCopy j)) : NodeIntervalSite)
  fun j => cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1))
      (scheduledChild prime p.node ((spec j).child stage phase))+
      (setup (index j) (limit+scalarRate j+(basisRate j+78))+swaps (index j)*swapVolumeRate p.w+basisRate j+390+3*(limit+scalarRate j)+scalarRate j+
        142081*(limit+33)+(work j).length*limit+2)*p.cells

def InstalledScalarPhaseExecution {P U : Type} {T Q : ℕ} (stage : Fin 9) (phase : StageRun) (afterCopy : Bool)
    (intervals : NodeIntervalSite → Pr P T Q prime U) (entry : P)
    (allPorts : NodeIntervalSite → Fin (rowSwapBlock.tapes+35) ↪ Fin T)
    (allRows : NodeIntervalSite → Fin rowT ↪ Fin T) (fixed : Fin rowT ↪ Fin T)
    (allResults : NodeIntervalSite → Fin (142081+2) ↪ Fin T) (returned fan : Fin (142081+2) ↪ Fin T)
    (aux : Fin 2 ↪ Fin T) (slots : List (Fin T)) (source : Fin 6 ↪ Fin T) (cut : Fin T)
    (work : Fin (selectedPhaseSchedule afterCopy).1.length → List (Fin T))
    (basisRate scalarRate : Fin (selectedPhaseSchedule afterCopy).1.length → ℕ)
    (blankHeaders : Stacks T prime → Prop) (phaseCode : Pr P T Q prime U) : Prop :=
    let J := Fin (selectedPhaseSchedule afterCopy).1.length
    let spec := fun j : J => basisOccurrence (.inr (selectedPhaseIndex afterCopy j))
    let index := fun j : J => (Sum.inl (stage,phase,Sum.inr (selectedPhaseIndex afterCopy j)) : NodeIntervalSite)
    let base := allRows ∘ index
    let out := allResults ∘ index
    ∀ (host : P → Pr P T Q prime U) (setup : NodeIntervalSite → ℕ → ℕ) (swaps : NodeIntervalSite → ℕ),
    ScheduledIntervalsRun host intervals entry allPorts allRows fixed allResults returned aux slots setup swaps →
    ∀ rate,
    let limit := rate+(List.ofFn scalarRate).sum
    600 ≤ rate →
    ∀ (p : CutoffNodeInput) blocks, p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width → c.root.Positive →
      142080^(c.depth+1) ∣ c.root.rows → c.root.beforeH = blocks*prime^(64*c.root.width) →
      c.cutoff < c.node.width → MoveRowRun host (.call entry) fixed returned c
        (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let price := installedMoveWindowPrice stage phase afterCopy work basisRate scalarRate setup swaps limit p D R
    let W := p.stageWidth
    let M := prime^(p.w+1)
    let order := List.finRange (selectedPhaseSchedule afterCopy).1.length
    let archive := binSyms (A := prime) p.root.width.size p.cutoff
    ∀ x u (caller : Stacks T prime) (parent : J → Stacks rowT prime),
    PhaseHeaderSource source cut p caller → 0 < W →
    blankHeaders caller →
    ScalarWindowReturn fan [] x 0 caller caller → caller.L (aux 0) = [] →
    (∀ j, SiteMoveReady (base j) fixed (out j) returned aux slots p rate caller (parent j)) →
    ∃ z F n, Exec host phaseCode (mk u caller) n (mk z F) ∧
      z.user = u.user ∧ CleanupBound caller F n ((178*order.length*p.cells+order.length*(8*archive.length+6)+2)+((List.ofFn price).sum+1)) ∧
      ScalarWindowReturn fan (order.flatMap work) (invocationPhaseOutput (w := p.w+1) (W := W) stage phase afterCopy x)
        ((List.ofFn scalarRate).sum*p.cells) caller F

/-- Compose the installed MOVE programs for a selected phase, charging each
recursive child and each window's local work once. -/
theorem installedScalarPhaseRun (stage : Fin 9) (phase : StageRun) (afterCopy : Bool) :
    let J := Fin (selectedPhaseSchedule afterCopy).1.length
    let spec := fun j : J => basisOccurrence (.inr (selectedPhaseIndex afterCopy j))
    let index := fun j : J => (Sum.inl (stage,phase,Sum.inr (selectedPhaseIndex afterCopy j)) : NodeIntervalSite)
    ∃ (A B : J → List (FlatCoordinateSchedule.Op 16)) (basisRate states : J → ℕ),
    ∀ {P U : Type} {T Q : ℕ} (intervals : NodeIntervalSite → Pr P T Q prime U)
      (a : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (A j)) ↪ Fin T)
      (b : ∀ j, Fin (FlatCoordinateCleanSchedule.tapeCount (B j)) ↪ Fin T)
      (allPorts : NodeIntervalSite → Fin (rowSwapBlock.tapes+35) ↪ Fin T) (allRows : NodeIntervalSite → Fin rowT ↪ Fin T)
      (allResults : NodeIntervalSite → Fin (142081+2) ↪ Fin T) (fixed : Fin rowT ↪ Fin T)
      (returned fan : Fin (142081+2) ↪ Fin T) (aux : Fin 2 ↪ Fin T) (slots : List (Fin T)) (entry : P),
    let ports := allPorts ∘ index
    let base := allRows ∘ index
    let out := allResults ∘ index
    let work := fun j => scalarWindowWork (a j) (b j) (ports j) (base j) (out j) fan
    (∀ k, k ∉ Set.range fixed → k ∉ Set.range returned → k ∈ slots) →
    (∀ j, SiteBasisLayout (A j) (B j) (a j) (b j) (ports j) (base j) (out j) fan ((spec j).owner stage phase)) →
    (∀ i j, i ≠ j → (work i).Disjoint (work j)) →
    (∀ j k, k ≠ rowSource → base j k ∈ work j) → (∀ j k, out j k ∈ work j) →
    (∀ k, k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux →
      k ∉ Set.range fan ∧ ∀ j, k ∉ work j) →
    (∀ j, states j ≤ Q ∧ stateCount (FlatCoordinateCleanSchedule.program (A j)) ≤ Q ∧
      stateCount (FlatCoordinateCleanSchedule.program (B j)) ≤ Q) →
    ∀ (headers : PhaseHeaderLayout A B a b ports base out fan) (source : Fin 6 ↪ Fin T) (cut : Fin T),
    (∀ j l k, headers.bank j l ≠ source k) → (∀ j l, headers.bank j l ≠ cut) →
    cut ≠ source 4 → cut ≠ source 5 →
    ∃ (phaseCode : Pr P T Q prime U) (scalarRate : J → ℕ), InstalledScalarPhaseExecution stage phase afterCopy
      intervals entry allPorts allRows fixed allResults returned fan aux slots source cut work basisRate scalarRate
      headers.destinations.Blank phaseCode := by
  classical
  intro J spec index
  choose A B basisRate states install using installedSiteScalarMove stage phase afterCopy
  refine ⟨A,B,basisRate,states,?_⟩
  intro P U T Q intervals a b allPorts allRows allResults fixed returned fan aux slots entry ports base out work covers layout apart baseIn outIn common cap
  have mem j k : k ∈ work j ↔ k ∉ Set.range fan ∧ (k ∈ Set.range (a j) ∨ k ∈ Set.range (b j) ∨
      k ∈ Set.range (ports j) ∨ k ∈ Set.range (base j) ∨ k ∈ Set.range (out j)) := by simp [work,scalarWindowWork]
  have free k (hk : k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux) := common k hk
  have banks j k hk := fun h => (free k hk).2 j ((mem j k).2 ⟨(free k hk).1,h⟩)
  choose code scalarRate run using fun j => install j (intervals (index j)) (a j) (b j) (ports j) (base j) fixed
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
  intro headers source cut away offCut tmpCut savedCut
  obtain ⟨writer,prepare⟩ := headers.writer (P := P) (U := U) (Q := Q) source cut away offCut tmpCut savedCut
  refine ⟨writer.seq ((List.finRange (selectedPhaseSchedule afterCopy).1.length).foldr
    (fun j tail => (code j).seq tail) (.act .done)),scalarRate,?_⟩
  intro host setup swaps interval rate limit large p blocks pos rows label wide D R smaller price W M order archive
    x u caller parent input posW empty compact auxBlank initial
  letI : NeZero (prime^(p.w+1)) := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
  obtain ⟨v,S,elapsed,write,writerUser,writerBill,written,basis,stockBound,rowEq,outEq,exterior⟩ :=
    prepare host p u caller input.cutoff posW input.modulus input.width input.unit input.atom input.scratch input.saved (fun j k hk => empty _ ⟨j,k,hk,rfl⟩)
  have shared k (hk : k ∈ Set.range fan ∨ k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux) :=
    exterior k (hk.elim (fun inside j used => ((mem j _).1 used).1 inside) (fun h => (common k h).2))
  have fanEq k := shared (fan k) (Or.inl ⟨k,rfl⟩)
  obtain ⟨start,tmp,entryReady⟩ := preparedPhaseEntry large stockBound shared rowEq outEq compact auxBlank initial
  choose seed record seedAt clean using fun j => writtenWindowRecord (ports j) archive S (written j)
  suffices phaseRun : ∃ z F n, Exec host (order.foldr (fun j tail => (code j).seq tail) (.act .done)) (mk v S) n (mk z F) ∧
      z.user = v.user ∧ CleanupBound S F n ((List.ofFn price).sum+1) ∧
      ScalarWindowReturn fan (order.flatMap work) (invocationPhaseOutput (w := p.w+1) (W := W) stage phase afterCopy x)
        ((List.ofFn scalarRate).sum*p.cells) S F by
    obtain ⟨z,F,n,exec,user,paid,result⟩ := phaseRun
    refine ⟨z,F,_,write.seq exec,user.trans writerUser,by simpa only [order,List.length_finRange] using writerBill.seq paid,result.fanData,result.words,?_,result.empty,?_⟩
    · intro i
      simpa only [(fanEq _).1,(fanEq _).2] using result.counters i
    · intro k off unused
      have eq := exterior k (fun j hj => unused (List.mem_flatMap.mpr ⟨j,List.mem_finRange j,hj⟩))
      exact ⟨((result.frame k off unused).1).trans eq.1,((result.frame k off unused).2).trans eq.2⟩
  apply preparedSitePhase stage phase afterCopy host fan p rate large code work scalarRate price base out fixed returned
    aux slots parent (fun j k hk => ((mem j k).1 hk).1) apart baseIn outIn common x v S start entryReady
  intro j data v E live same tmpEq stock ready
  obtain ⟨forward,backward,regs,scratch⟩ := (layout j).windowEntry _ _ S E same (basis j).1 (basis j).2 (clean j)
  have agree (k : Fin 35) (ne : k ≠ 24) : E.L ((scheduledRecordPorts (ports j)) k) = (seed j).L ((scheduledRecordPorts (ports j)) k) ∧ E.R ((scheduledRecordPorts (ports j)) k) = (seed j).R ((scheduledRecordPorts (ports j)) k) := by
    exact ⟨(regs k ne).1.trans (seedAt j k ne).1,(regs k ne).2.trans (seedAt j k ne).2⟩
  exact run j host limit (setup (index j) _) (swaps (index j)) (by dsimp [limit]; omega) (interval (index j) _ (by dsimp [limit]; omega)) p blocks pos rows label wide D R
    smaller _ _ _ _ data v E (parent j) (seed j) live agree (record j) scratch ready (tmpEq.trans tmp) stock forward backward

/-- COPY shares the owner words with the scalar phases and uses two private
control tapes. Clearing those tapes charges their entry stock once and leaves
the scalar counters exactly as the preceding phase returned them. -/
theorem closeCopyControls {P U : Type} {T Q V : ℕ} (host : P → Pr P T Q prime U)
    (copy : Pr P T Q prime U) (fan localFan : Fin (142081+2) ↪ Fin T)
    (shared : ∀ i : Fin 142081, localFan (i.castAdd 2) = fan (i.castAdd 2))
    (privateControl : ∀ i : Fin 2, localFan (i.natAdd 142081) ∉ Set.range fan)
    (x y : Fin 142081 → Fin V → ZMod 2) u v (S D : Stacks T prime) n price
    (exec : Exec host copy (mk u S) n (mk v D)) (user : v.user = u.user)
    (paid : CleanupBound S D n price) (input : HelperFan fan x S) (output : HelperFan localFan y D)
    (words : ∀ i : Fin 142081, D.L (localFan (i.castAdd 2)) = [] ∧
      D.R (localFan (i.castAdd 2)) = List.ofFn (fun j => SparseRoleCircuit.encode (y i j)))
    (work : List (Fin T)) (unusedFan : ∀ i, fan i ∉ work)
    (cleared : ∀ k ∈ work, D.L k = [] ∧ D.R k = [])
    (frame : ∀ k, k ∉ Set.range localFan → k ∉ work → D.L k = S.L k ∧ D.R k = S.R k) :
    let controls := (List.finRange 2).map (fun i => localFan (i.natAdd 142081))
    ∃ z F t, Exec host (copy.seq (clearWorkTapes controls)) (mk u S) t (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F t (price+tapeCharge cleanupWeight controls S+1) ∧
      ScalarWindowReturn fan (work++controls) y 0 S F := by
  intro controls
  have nd : controls.Nodup := (List.nodup_finRange 2).map ((localFan.injective).comp (Fin.natAdd_injective ..))
  have safe k : fan k ∉ controls := by
    rintro h
    obtain ⟨i,_,eq⟩ := List.mem_map.mp h
    exact privateControl i ⟨k,eq.symm⟩
  have outside k (off : k ∉ Set.range fan) (unused : k ∉ controls) : k ∉ Set.range localFan := by
    rintro ⟨i,rfl⟩
    induction i using Fin.addCases with
    | left j => exact off ⟨_,(shared j).symm⟩
    | right j => exact unused (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)
  have counter (i : Fin 2) : fan (i.natAdd 142081) ∉ Set.range localFan := by
    rintro ⟨k,eq⟩
    induction k using Fin.addCases with
    | left j =>
      have h := fan.injective ((shared j).symm.trans eq)
      have e := congrArg Fin.val h
      change j.val = 142081+i.val at e
      omega
    | right j => exact privateControl j ⟨_,eq.symm⟩
  obtain ⟨z,zu,clear⟩ := clearWorkTapes_exec host controls nd v D
  let F := {D with L := fun k => if k ∈ controls then [] else D.L k,
                   R := fun k => if k ∈ controls then [] else D.R k}
  have blank k (h : k ∈ controls) : F.L k = [] ∧ F.R k = [] := by simp [F,h]
  have keep k := frame _ (counter k) (unusedFan _)
  refine ⟨z,F,_,exec.seq clear,zu.trans user,cleanupBound_clearBank controls nd paid (Nat.le_refl _) blank
    (fun k => by by_cases h : k ∈ controls <;> simp [F,h]),?_,?_,?_,?_,?_⟩
  · intro i h
    induction i using Fin.addCases with
    | left j =>
      simpa only [embStk,Function.comp_apply,F,ite_eq_right (safe _),shared] using output (j.castAdd 2) h
    | right j =>
      simpa only [PointwiseRoleGate.bank,Tapes.append,Fin.addCases_right,embStk,Function.comp_apply,F,
        ite_eq_right (safe _),(keep j).1,(keep j).2] using input (j.natAdd 142081) h
  · intro i
    simpa only [F,ite_eq_right (safe _),shared] using words i
  · intro i
    simp [F,safe,(keep i).1,(keep i).2]
  · intro k hk
    by_cases h : k ∈ controls
    · exact blank k h
    · simpa [F,h] using cleared k ((List.mem_append.mp hk).resolve_right h)
  · intro k off unused
    have h : k ∉ controls := fun hk => unused (List.mem_append_right _ hk)
    simpa [F,h] using frame k (outside k off h) (fun hk => unused (List.mem_append_left _ hk))

/-- Marking the private COPY counters and writing the length word preserves
the prepared row at its entry rate. Only the two fresh tapes change. -/
theorem SiteMoveReady.privateCopyControls {T p rate base fixed out returned aux slots S parent}
    (ready : @SiteMoveReady T base fixed out returned aux slots p rate S parent)
    (ctr : Fin 2 ↪ Fin T) (V : ℕ) (cells : V = p.cells) (large : 600 ≤ rate)
    (apart : ∀ i, ctr i ∉ Set.range base ∧ ctr i ∉ Set.range fixed ∧ ctr i ∉ Set.range out ∧
      ctr i ∉ Set.range returned ∧ ctr i ∉ Set.range aux)
    (fresh : ∀ i, S.R (ctr i) = []) :
    let controls := (List.finRange 2).map ctr
    let D := {S with L := fun k => if k ∈ controls then [separator] else S.L k,
                     R := Function.update S.R (ctr 1) (binSyms V.size V)}
    SiteMoveReady base fixed out returned aux slots p rate D parent := by
  intro controls D
  have keep (k : Fin T) (off : k ∉ Set.range ctr) : D.L k = S.L k ∧ D.R k = S.R k := by
    have free : k ∉ controls := fun h => by
      obtain ⟨j,_,eq⟩ := List.mem_map.mp h
      exact off ⟨j,eq⟩
    exact ⟨ite_eq_right free,Function.update_of_ne (fun eq => off ⟨1,eq.symm⟩) ..⟩
  have outside {n : ℕ} (port : Fin n ↪ Fin T) (disj : ∀ i, ctr i ∉ Set.range port) (k : Fin n) :=
    keep (port k) (fun ⟨i,eq⟩ => disj i ⟨k,eq.symm⟩)
  have row := outside base (fun i => (apart i).1)
  refine { ready with
    loaded := fun k h => ⟨(row k).1.trans (ready.loaded k h).1,(row k).2.trans (ready.loaded k h).2⟩
    payload := by simpa only [(row rowSource).1,(row rowSource).2] using ready.payload
    exterior := ?_
    fixedFree := ?_
    returnedFree := ?_
    outFree := ?_
    tmp := ?_
    saved := ?_ }
  · intro k hk off
    by_cases hit : k ∈ Set.range ctr
    · obtain ⟨i,rfl⟩ := hit
      have mem : ctr i ∈ controls := List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
      have positive : 0 < V := by have := p.remainderSetup_le 1; omega
      have size := Nat.size_le.mpr (Nat.lt_two_pow_self (n := V))
      have enough := Nat.mul_le_mul_right p.cells large
      by_cases eq : ctr i = ctr 1
      · simp only [D,eq,ite_eq_left (eq ▸ mem : ctr 1 ∈ controls),Function.update_self,cleanupWeight,List.length_cons,
          List.length_nil,length_binSyms]
        omega
      · simp only [D,ite_eq_left mem,Function.update_of_ne eq,fresh,cleanupWeight,List.length_cons,List.length_nil]
        omega
    · simpa only [(keep k hit).1,(keep k hit).2] using ready.exterior k hk off
  · intro k
    have h := outside fixed (fun i => (apart i).2.1) k
    exact ⟨h.1.trans (ready.fixedFree k).1,h.2.trans (ready.fixedFree k).2⟩
  · intro k
    have h := outside returned (fun i => (apart i).2.2.2.1) k
    exact ⟨h.1.trans (ready.returnedFree k).1,h.2.trans (ready.returnedFree k).2⟩
  · intro k
    have h := outside out (fun i => (apart i).2.2.1) k
    exact ⟨h.1.trans (ready.outFree k).1,h.2.trans (ready.outFree k).2⟩
  · exact (outside aux (fun i => (apart i).2.2.2.2) 0).2.trans ready.tmp
  · exact (outside aux (fun i => (apart i).2.2.2.2) 1).2.trans ready.saved

/-- Prepare the private COPY controls from the preceding scalar fan, execute
the sweep and clear both controls. The preparation pays the clearing reserve. -/
theorem runCopyControls {P U : Type} {T Q : ℕ}
    (copy : Pr P T Q prime U) (fan localFan : Fin (142081+2) ↪ Fin T) (tmp saved : Fin T)
    (shared : ∀ i : Fin 142081, localFan (i.castAdd 2) = fan (i.castAdd 2))
    (privateControl : ∀ i : Fin 2, localFan (i.natAdd 142081) ∉ Set.range fan)
    (ports : [fan ((1 : Fin 2).natAdd 142081),localFan ((1 : Fin 2).natAdd 142081),tmp,saved].Nodup) :
    ∃ code, ∀ (host : P → Pr P T Q prime U) (work : List (Fin T)) V (x : Fin 142081 → Fin V → ZMod 2) u (S : Stacks T prime) price
      (effect : (Fin 142081 → Fin V → ZMod 2) → Prop),
    let controls := (List.finRange 2).map (fun i => localFan (i.natAdd 142081))
    let dst := localFan ((1 : Fin 2).natAdd 142081)
    let marked := {S with L := fun k => if k ∈ controls then [separator] else S.L k}
    let D := {marked with R := Function.update S.R dst (binSyms V.size V)}
    (∀ i, fan i ∉ work) → HelperFan fan x S →
    (∀ i : Fin 2, S.L (localFan (i.natAdd 142081)) = [] ∧ S.R (localFan (i.natAdd 142081)) = []) →
    S.R tmp = [] → S.R saved = [] →
    (∀ v, HelperFan localFan x D → ∃ z F n y, Exec host copy (mk v D) n (mk z F) ∧ z.user = v.user ∧
      CleanupBound D F n price ∧ HelperFan localFan y F ∧
      (∀ i : Fin 142081, F.L (localFan (i.castAdd 2)) = [] ∧
        F.R (localFan (i.castAdd 2)) = List.ofFn (fun j => SparseRoleCircuit.encode (y i j))) ∧
      (∀ k ∈ work, F.L k = [] ∧ F.R k = []) ∧
      (∀ k, k ∉ Set.range localFan → k ∉ work → F.L k = D.L k ∧ F.R k = D.R k) ∧ effect y) →
    ∃ z F n y, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n (price+10*V.size+34) ∧ ScalarWindowReturn fan (work++controls) y 0 S F ∧ effect y := by
  obtain ⟨prep,prepare⟩ := preparePrivateCounters (P := P) (U := U) (Q := Q) localFan _ tmp saved ports
  let ctr := (Fin.natAddEmb 142081 (m := 2)).trans localFan
  let order := List.finRange 2
  refine ⟨(markArchivePorts ctr order).seq (prep.seq (copy.seq (clearWorkTapes (order.map ctr)))),?_⟩
  intro host work V x u S price effect controls dst marked D unusedFan input fresh ht hs sweep
  have mem i : ctr i ∈ controls := List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
  have off k : fan k ∉ controls := by
    intro hit
    obtain ⟨i,_,eq⟩ := List.mem_map.mp hit
    exact privateControl i ⟨k,eq.symm⟩
  obtain ⟨L,mark,charge,left,right⟩ := markArchivePorts_exec host ctr order (List.nodup_finRange _) u S
    (fun i _ => (fresh i).1)
  have eq : L = marked.L := by
    funext k
    by_cases h : k ∈ controls
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      change L (ctr i) = if ctr i ∈ controls then [separator] else S.L (ctr i)
      rw [ite_eq_left (mem i)]
      exact left i hi
    · simpa [marked,h] using right k (fun i hi eq => h (List.mem_map.mpr ⟨i,hi,eq⟩))
  rw [eq] at mark charge
  have markedFresh i : marked.L (ctr i) = [separator] ∧ marked.R (ctr i) = [] := by
    exact ⟨ite_eq_left (mem i),(fresh i).2⟩
  obtain ⟨v,setup,same,ctrl,reserve⟩ := prepare host V u marked (show LengthControl (S.R _) V from helperFan_lengthWord input) markedFresh ht hs
  have miss k : fan k ≠ dst := fun eq => privateControl 1 ⟨k,eq⟩
  have orig : HelperFan fan x D := by
    intro k h
    simpa only [D,marked,ite_eq_right (off k),embStk,Function.comp_apply,Function.update_of_ne (miss k)] using input k h
  have live : HelperFan localFan x D := by
    intro k h
    induction k using Fin.addCases with
    | left j =>
      simpa only [embStk,Function.comp_apply,shared] using orig (j.castAdd 2) h
    | right j =>
      simpa only [PointwiseRoleGate.bank,Tapes.append,Fin.addCases_right,CountedLoopReuseAlphabet.controls,
        ite_self,embStk,Function.comp_apply] using ctrl j h
  obtain ⟨q,G,m,y,run,user,bill,rep,words,cleared,frame,act⟩ := sweep v live
  obtain ⟨z,F,t,finish,last,paid,done⟩ := closeCopyControls host copy fan localFan shared privateControl
    x y v q D G m price run user bill orig rep words work unusedFan cleared frame
  refine ⟨z,F,_,y,mark.seq (setup.seq finish),last.trans same,?_,?_,act⟩
  · intro js nd
    have a := reserve js nd
    change 6*V.size+6+counterCharge localFan D+tapeCharge cleanupWeight js D ≤ tapeCharge cleanupWeight js marked+10*V.size+22 at a
    have b := paid js nd
    have eq : tapeCharge cleanupWeight controls D = counterCharge localFan D := by
      simp [controls,tapeCharge,counterCharge,Fin.sum_univ_two,List.finRange_succ]
    change t+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js D+(price+tapeCharge cleanupWeight controls D+1) at b
    rw [eq] at b
    have c := charge js nd
    change 3+tapeCharge cleanupWeight js marked ≤ tapeCharge cleanupWeight js S+11 at c
    change 3+(6*V.size+6+t)+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js S+(price+10*V.size+34)
    omega
  · refine ⟨done.fanData,done.words,?_,done.empty,?_⟩
    · intro i
      simpa only [D,marked,ite_eq_right (off _),Function.update_of_ne (miss _)] using done.counters i
    · intro k off unused
      have hc : k ∉ controls := fun hk => unused (List.mem_append_right _ hk)
      have ne : k ≠ dst := fun eq => hc (eq ▸ List.mem_map.mpr ⟨1,List.mem_finRange 1,rfl⟩)
      simpa only [D,marked,ite_eq_right hc,Function.update_of_ne ne] using done.frame k off unused

/-- Redirect only the two controls of an installed COPY sweep. Its procedure
labels survive placement, so a larger dispatcher can host the same calls. -/
theorem placeCopyControls {P U : Type} {T Q : ℕ} (src : Fin (142081+2) ↪ Fin T)
    (body : P → Pr P T Q prime U) (copy : Pr P T Q prime U) :
    let fan := src.trans (Fin.castAddEmb 4)
    let extra := Fin.natAddEmb T (m := 4)
    ∃ place : Fin T ↪ Fin (T+4),
    (∀ k, (∀ i, src i ≠ k) → place k = k.castAdd 4) ∧
    ∀ {K : Type} (label : P → K) (host : K → Pr K (T+4) Q prime U),
    (∀ f, host (label f) = embProg place label (body f)) →
    ∃ code, ∀ (work : List (Fin T)) V (x : Fin 142081 → Fin V → ZMod 2) u (S : Stacks (T+4) prime) price
      (effect : (Fin 142081 → Fin V → ZMod 2) → Prop),
    let controls := (List.finRange 2).map (fun i => extra (i.castAdd 2))
    let marked := {S with L := fun k => if k ∈ controls then [separator] else S.L k}
    let D := {marked with R := Function.update S.R (extra 1) (binSyms V.size V)}
    (∀ i, fan i ∉ work.map place) → HelperFan fan x S → (∀ i, S.L (extra i) = [] ∧ S.R (extra i) = []) →
    (∀ v, HelperFan src x (embStk place D) → ∃ z F n y,
      Exec body copy (mk v (embStk place D)) n (mk z F) ∧ z.user = v.user ∧
      CleanupBound (embStk place D) F n price ∧ HelperFan src y F ∧
      (∀ i : Fin 142081, F.L (src (i.castAdd 2)) = [] ∧
        F.R (src (i.castAdd 2)) = List.ofFn (fun j => SparseRoleCircuit.encode (y i j))) ∧
      (∀ k ∈ work, F.L k = [] ∧ F.R k = []) ∧
      (∀ k, k ∉ Set.range src → k ∉ work → F.L k = (embStk place D).L k ∧ F.R k = (embStk place D).R k) ∧ effect y) →
    ∃ z F n y, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n (price+10*V.size+34) ∧ ScalarWindowReturn fan (work.map place++controls) y 0 S F ∧ effect y := by
  intro fan extra
  obtain ⟨place,owners,counters,off,ports⟩ := privateCounterPlacement src
  refine ⟨place,off,?_⟩
  intro K label host installed
  let localFan := src.trans place
  have ctr (i : Fin 2) : localFan (i.natAdd 142081) = extra (i.castAdd 2) := counters i
  have away (i : Fin 2) : localFan (i.natAdd 142081) ∉ Set.range fan := by
    rintro ⟨j,eq⟩
    rw [ctr] at eq
    have e := congrArg Fin.val eq
    change (src j).val = T+i.val at e
    omega
  obtain ⟨code,run⟩ := runCopyControls (embProg place label copy) fan localFan (extra 2) (extra 3) owners away ports
  refine ⟨code,?_⟩
  intro work V x u S price effect controls marked D unusedFan live fresh sweep
  have ready := run host (work.map place) V x u S price effect
  simp only [ctr] at ready
  apply ready unusedFan live (fun i => fresh _) (fresh 2).2 (fresh 3).2
  intro v input
  have project (E : Stacks (T+4) prime) : embStk src (embStk place E) = embStk localFan E := rfl
  obtain ⟨q,G,n,y,exec,user,paid,rep,words,cleared,frame,act⟩ := sweep (embDn place v)
    (by simpa only [HelperFan,project,D,marked,controls,show (1 : Fin 2).castAdd 2 = 1 by decide] using input)
  obtain ⟨z,F,placed,_,zu,view,rest⟩ := exec_emb (body' := host) (ι := label) place.injective installed exec v rfl D rfl
  subst G
  refine ⟨z,F,n,y,placed,zu.trans user,CleanupBound.place place rest paid,?_,words,?_,?_,act⟩
  · simpa only [HelperFan,project] using rep
  · intro k hk
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hk
    exact cleared l hl
  · intro k unused hw
    by_cases hit : k ∈ Set.range place
    · obtain ⟨l,rfl⟩ := hit
      exact frame l (fun ⟨i,eq⟩ => unused ⟨i,congrArg place eq⟩) (fun hl => hw (List.mem_map.mpr ⟨l,hl,rfl⟩))
    · exact rest k (fun i eq => hit ⟨i,eq⟩)

/-- Run the nine COPY lifecycles in schedule order on the shared table. Each
window starts with compact owners and the original bound on both counters. -/
theorem copyPhaseRun {P U : Type} {T Q w B K : ℕ} (stage : Fin 9) (phase : StageRun)
    (host : P → Pr P T Q prime U) (fan : Fin (142081+2) ↪ Fin T) :
    let V := (prime^w)^16*(B*prime^(64*(w*64))*K)
    let X := Fin 142081 → Fin V → ZMod 2
    let order := List.finRange Copy.lifecycles.length
    ∀ (code : CopyIndex → Pr P T Q prime U) (work : CopyIndex → List (Fin T)) (price : CopyIndex → ℕ)
      (p : CutoffNodeInput) (rate : ℕ) (cells : V = p.cells) (large : 6 ≤ rate)
      (base : CopyIndex → Fin rowT ↪ Fin T) (out : CopyIndex → Fin (142081+2) ↪ Fin T)
      (fixed : Fin rowT ↪ Fin T) (returned : Fin (142081+2) ↪ Fin T)
      (aux : Fin 2 ↪ Fin T) (slots : List (Fin T)) (parent : CopyIndex → Stacks rowT prime),
    (∀ i k, k ∈ work i → k ∉ Set.range fan) →
    (∀ i j, i ≠ j → (work i).Disjoint (work j)) →
    (∀ i k, k ≠ rowSource → base i k ∈ work i) → (∀ i k, out i k ∈ work i) →
    (∀ k, k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux →
      k ∉ Set.range fan ∧ ∀ i, k ∉ work i) →
    ∀ (x : X) u S, ScalarWindowReturn fan [] x 0 S S →
    (∀ i, SiteMoveReady (base i) fixed (out i) returned aux slots p rate S (parent i)) →
    (∀ i (data : X) v D, HelperFan fan data D →
      (∀ k ∈ work i, D.L k = S.L k ∧ D.R k = S.R k) →
      D.L (aux 0) = S.L (aux 0) →
      (∀ k : Fin 142081, cleanupWeight (D.L (fan (k.castAdd 2))) (D.R (fan (k.castAdd 2))) ≤ rate*p.cells) →
      SiteMoveReady (base i) fixed (out i) returned aux slots p rate D (parent i) →
      ∃ z F n y, Exec host (code i) (mk v D) n (mk z F) ∧ z.user = v.user ∧ CleanupBound D F n (price i) ∧
        ScalarWindowReturn fan (work i) y 0 D F ∧ CopyFanoutEffect stage phase.1 phase.2 Copy.lifecycles[i.val]
          (List.getElem_mem ..) w B K data y) →
    ∃ z F n y, Exec host (order.foldr (fun i tail => (code i).seq tail) (.act .done)) (mk u S) n (mk z F) ∧
      z.user = u.user ∧ CleanupBound S F n ((List.ofFn price).sum+1) ∧ ScalarWindowReturn fan (order.flatMap work) y 0 S F ∧
      InvocationComponentEffect stage phase w B K 1 x y := by
  intro V X order code work price p rate cells large base out fixed returned aux slots parent
    off disjoint baseIn outIn common x u S initial prepared step
  let trace (ls : List CopyIndex) (x y : X) := ls.foldr (fun i next a =>
    ∃ b, CopyFanoutEffect stage phase.1 phase.2 Copy.lifecycles[i.val] (List.getElem_mem ..) w B K a b ∧ next b)
    (fun a => a = y) x
  have run (ls pre : List CopyIndex) (split : order = pre++ls) (data : X) v D
      (ready : ScalarWindowReturn fan (pre.flatMap work) data 0 S D) :
      ∃ z F n y, Exec host (ls.foldr (fun i tail => (code i).seq tail) (.act .done)) (mk v D) n (mk z F) ∧
        z.user = v.user ∧ CleanupBound D F n ((ls.map price).sum+1) ∧
        ScalarWindowReturn fan (order.flatMap work) y 0 S F ∧ trace ls data y := by
    induction ls generalizing pre data v D with
    | nil =>
      simp only [List.append_nil] at split
      exact ⟨v,D,1,data,Exec.act ..,rfl,fun _ _ => by simp; omega,split ▸ ready,rfl⟩
    | cons i ls ih =>
      have prior : ScalarWindowReturn fan (pre.flatMap work) data (0*p.cells) S D := by simpa using ready
      obtain ⟨row,keep,tmp⟩ := prior.nextWindow (List.nodup_finRange _) split cells (prepared i) large
        off disjoint (baseIn i) (outIn i) common
      have stock (k : Fin 142081) := ready.words k
      have bound k : cleanupWeight (D.L (fan (Fin.castAdd 2 k))) (D.R (fan (k.castAdd 2))) ≤ rate*p.cells := by
        obtain ⟨l,r⟩ := stock k
        simp only [l,r,cleanupWeight,List.length_nil,List.length_ofFn,Nat.mul_zero,Nat.zero_add,cells]
        have pos : 0 < p.cells := by have := p.remainderSetup_le 1; omega
        have enough := Nat.mul_le_mul_right p.cells large
        omega
      obtain ⟨q,E,m,b,exec,user,paid,ret,effect⟩ := step i data v D ready.fanData keep tmp bound (by simpa using row)
      have next := ready.seq ret (fun k hk => by
        obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hk
        exact off j k hj)
      obtain ⟨z,F,n,y,finish,last,bill,done,rest⟩ := ih (pre++[i]) (by simpa using split) b q E
        (by simpa [List.flatMap_append] using next)
      exact ⟨z,F,_,y,exec.seq finish,last.trans user,by simpa [Nat.add_assoc] using paid.seq bill,done,⟨b,effect,rest⟩⟩
  obtain ⟨z,F,n,y,exec,user,paid,done,effect⟩ := run order [] (by simp) x u S initial
  exact ⟨z,F,n,y,exec,user,by simpa only [List.ofFn_eq_map] using paid,done,
    copyWindowTrace stage phase.1 phase.2 x y effect⟩

/-- Compose the two scalar phases and the COPY sweep on a single dispatcher.
All three cleanup bounds telescope across the actual intermediate stacks. -/
theorem installedInvocationRun {P U : Type} {T Q w B K : ℕ} (stage : Fin 9) (phase : StageRun)
    (host : P → Pr P T Q prime U) (before copy after : Pr P T Q prime U)
    (fan : Fin (142081+2) ↪ Fin T) (left mid right : List (Fin T))
    (offLeft : ∀ k ∈ left, k ∉ Set.range fan) (offMid : ∀ k ∈ mid, k ∉ Set.range fan)
    (a b c growthBefore growthAfter : ℕ) :
    let W := B*prime^(64*(w*64))*K
    let X := Fin 142081 → Fin ((prime^w)^16*W) → ZMod 2
    ∀ (x : X) u S,
    let loaded := invocationPhaseOutput (w := w) (W := W) stage phase false x
    (∃ v D n, Exec host before (mk u S) n (mk v D) ∧ v.user = u.user ∧
      CleanupBound S D n a ∧ ScalarWindowReturn fan left loaded growthBefore S D) →
    (∀ v D, ScalarWindowReturn fan left loaded growthBefore S D →
      ∃ q E m y, Exec host copy (mk v D) m (mk q E) ∧ q.user = v.user ∧ CleanupBound D E m b ∧
        ScalarWindowReturn fan mid y 0 D E ∧ InvocationComponentEffect stage phase w B K 1 loaded y) →
    (∀ y q E, ScalarWindowReturn fan (left++mid) y growthBefore S E →
      ∃ z F t, Exec host after (mk q E) t (mk z F) ∧ z.user = q.user ∧ CleanupBound E F t c ∧
        ScalarWindowReturn fan right (invocationPhaseOutput (w := w) (W := W) stage phase true y) growthAfter E F) →
    ∃ z F t y, Exec host (before.seq (copy.seq after)) (mk u S) t (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F t (a+(b+c)) ∧ ScalarWindowReturn fan ((left++mid)++right) y (growthBefore+growthAfter) S F ∧
      BorrowedStep stage w B K phase x y := by
  intro W X x u S loaded ⟨v,D,n,first,vu,pa,start⟩ sweep finish
  obtain ⟨q,E,m,y,middle,qv,pb,copied,effect⟩ := sweep v D start
  have prior := start.seq copied offLeft
  rw [Nat.add_zero] at prior
  obtain ⟨z,F,t,last,zq,pc,result⟩ := finish y q E prior
  refine ⟨z,F,_,_,first.seq (middle.seq last),zq.trans (qv.trans vu),pa.seq (pb.seq pc),prior.seq result ?_,?_⟩
  · intro k hk
    exact (List.mem_append.mp hk).elim (offLeft k) (offMid k)
  · exact invocationComponentEffects stage phase x loaded y _ rfl effect rfl

end IntegerMultBounds.MathlibTM2.M6.BitNode
