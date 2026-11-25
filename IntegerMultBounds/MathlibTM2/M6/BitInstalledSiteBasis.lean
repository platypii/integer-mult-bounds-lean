module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledSiteInterval

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

/-- Placement of an interval and its basis workspace around a particular owner. -/
structure SiteBasisLayout {T : ℕ} (A B : List (FlatCoordinateSchedule.Op 16))
    (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin T)
    (b : Fin (FlatCoordinateCleanSchedule.tapeCount B) ↪ Fin T)
    (ports : Fin (rowSwapBlock.tapes+35) ↪ Fin T) (base : Fin rowT ↪ Fin T)
    (out fan : Fin (142081+2) ↪ Fin T) (owner : Fin 142081) : Prop where
  shared : a (segmentSource A) = b (segmentSource B)
  recordSlot : a (segmentSource A) = (scheduledRecordPorts ports) 24
  source : a (segmentSource A) = base rowSource
  apart : ∀ k, k ≠ segmentSource B → ∀ l, a l ≠ b k
  reverseOff : ∀ k, k ≠ segmentSource B → b k ∉ Set.range ports ∧ b k ∉ Set.range base ∧ b k ∉ Set.range out
  recordOff : ∀ k : Fin (rowSwapBlock.tapes+35), k.val ≠ 24 → ports k ∉ Set.range a
  privateBase : ∀ k, k ≠ rowSource → base k ∉ Set.range a
  freeOut : ∀ k, out k ∉ Set.range a
  fanSlot : a (segmentSource A) = fan (owner.castAdd 2)
  fanOff : ∀ k, k ≠ owner.castAdd 2 → fan k ∉ Set.range a ∧ fan k ∉ Set.range b ∧
    fan k ∉ Set.range ports ∧ fan k ∉ Set.range base ∧ fan k ∉ Set.range out

/-- Private header destinations. The two source tapes of the executing
program are redirected to the owner, so only non-source indices coincide. -/
structure SiteHeaderLayout {T H : ℕ} (inner : Fin T ↪ Fin H)
    (ports : Fin (rowSwapBlock.tapes+35) ↪ Fin T) (fan : Fin (142081+2) ↪ Fin H)
    (A B : List (FlatCoordinateSchedule.Op 16))
    (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin H)
    (b : Fin (FlatCoordinateCleanSchedule.tapeCount B) ↪ Fin H) where
  pre : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin H
  post : Fin (FlatCoordinateCleanSchedule.tapeCount B) ↪ Fin H
  preOff : ∀ i j, inner i ≠ pre j
  postOff : ∀ i j, inner i ≠ post j
  separate : ∀ i j, pre i ≠ post j
  owned : (WorkerBasisLayout.mk A B pre post (fun i => preOff (ports i))
    (fun i => postOff (ports i)) separate : WorkerBasisLayout (ports.trans inner)).OwnerTapes fan
  enters : ∀ i, i ≠ segmentSource A → a i = pre i
  leaves : ∀ i, i ≠ segmentSource B → b i = post i

def SiteHeaderLayout.worker {T H inner ports fan A B a b}
    (s : @SiteHeaderLayout T H inner ports fan A B a b) : WorkerBasisLayout (ports.trans inner) :=
  ⟨A,B,s.pre,s.post,fun i => s.preOff (ports i),fun i => s.postOff (ports i),s.separate⟩

/-- Allocate the basis tapes and keep the prescribed owner when the worker
is subsequently embedded into the full node. -/
theorem placeSiteBasis {T : ℕ} (A B : List (FlatCoordinateSchedule.Op 16))
    (ports : Fin (rowSwapBlock.tapes+35) ↪ Fin T) (base : Fin rowT ↪ Fin T)
    (out : Fin (142081+2) ↪ Fin T) (layout : SiteIntervalLayout ports base out) (owner : Fin 142081) :
    ∃ (H : ℕ) (inner : Fin T ↪ Fin H) (fan : Fin (142081+2) ↪ Fin H)
      (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin H)
      (b : Fin (FlatCoordinateCleanSchedule.tapeCount B) ↪ Fin H),
      Nonempty (SiteHeaderLayout inner ports fan A B a b) ∧
      ∀ {Z : ℕ} (place : Fin H ↪ Fin Z), SiteBasisLayout A B (a.trans place) (b.trans place)
        ((ports.trans inner).trans place) ((base.trans inner).trans place) ((out.trans inner).trans place)
        (fan.trans place) owner := by
  let src := base rowSource
  obtain ⟨H,inner,fan,a,b,ownerAt,enter,leave,other,pre,post,ra,rb,pa,pb,ab,fa,fb,sameA,sameB⟩ := phaseMoveBanks src owner A B
  refine ⟨H,inner,fan,a,b,⟨⟨ra,rb,pa,pb,ab,?_,sameA,sameB⟩⟩,?_⟩
  · refine ⟨?_,?_,(fun i j => fa i j),(fun i j => fb i j)⟩
    · intro i ne j eq
      by_cases hit : j = owner.castAdd 2
      · subst j
        exact layout.privatePort i ne ⟨rowSource,inner.injective (ownerAt.trans eq)⟩
      · exact (other j hit).1 (ports i) eq.symm
    · intro i eq
      refine ⟨owner.castAdd 2,ownerAt.symm.trans (congrArg inner ?_)⟩
      exact layout.shared.symm.trans (congrArg ports (Fin.ext eq.symm))
  intro Z place
  have srcAt : a (segmentSource A) = inner src := enter.trans ownerAt.symm
  have outside (k : Fin T) (ne : k ≠ src) : place (inner k) ∉ Set.range (a.trans place) := by
    rintro ⟨l,eq⟩
    exact pre k ne l (place.injective eq)
  have miss {m : ℕ} {g : Fin m ↪ Fin H} {k : Fin H}
      (off : ∀ l, g l ≠ k) : place k ∉ Set.range (g.trans place) := by
    rintro ⟨l,eq⟩
    exact off l (place.injective eq)
  refine ⟨congrArg place (enter.trans leave.symm),congrArg place (srcAt.trans (congrArg inner layout.shared.symm)),
    congrArg place srcAt,fun k ne l => place.injective.ne ((post k ne).1 l),?_,?_,
    fun k ne => outside _ (base.injective.ne ne),?_,congrArg place enter,?_⟩
  · intro k ne
    exact ⟨miss (fun j => (post k ne).2 (ports j)),miss (fun j => (post k ne).2 (base j)),
      miss (fun j => (post k ne).2 (out j))⟩
  · intro k ne
    apply outside
    intro eq
    exact layout.privatePort k ne ⟨rowSource,eq.symm⟩
  · intro k
    exact outside _ (fun eq => layout.freeOut k ⟨_,layout.shared.trans eq.symm⟩)
  · intro k ne
    obtain ⟨bank,first,last⟩ := other k ne
    exact ⟨miss first,miss last,miss (fun j => bank (ports j)),miss (fun j => bank (base j)),
      miss (fun j => bank (out j))⟩

/-- The two basis changes and their recursive interval share one host. The
forward basis change supplies the extra stock charged at interval entry. -/
theorem installedSiteBasis (stage : Fin 9) (phase : StageRun) (j : CopyIndex ⊕ MoveIndex) :
    let spec := basisOccurrence j
    ∃ (A B : List (FlatCoordinateSchedule.Op 16)) (basisRate : ℕ),
    ∀ {P U : Type} {T Q : ℕ} (middle : Pr P T Q prime U)
      (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin T)
      (b : Fin (FlatCoordinateCleanSchedule.tapeCount B) ↪ Fin T)
      (ports : Fin (rowSwapBlock.tapes+35) ↪ Fin T) (base fixed : Fin rowT ↪ Fin T)
      (out returned : Fin (142081+2) ↪ Fin T) (aux : Fin 2 ↪ Fin T) (slots : List (Fin T)) (entry : P),
    let slot := a (segmentSource A)
    ∀ (fan : Fin (142081+2) ↪ Fin T), let owner := spec.owner stage phase
    SiteBasisLayout A B a b ports base out fan owner →
    (∀ k, fixed k ∉ Set.range a) → (∀ k, returned k ∉ Set.range a) → (∀ k, aux k ∉ Set.range a) →
    stateCount (FlatCoordinateCleanSchedule.program A) ≤ Q →
    stateCount (FlatCoordinateCleanSchedule.program B) ≤ Q →
    ∃ code : Pr P T Q prime U, ∀ host rate setup swaps,
    SiteIntervalRun host middle entry ports base fixed out returned aux slots (spec.child stage phase)
      (rate+(basisRate+78)) spec.lo spec.hi 8 setup swaps spec.ordered spec.fits →
    ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width → c.root.Positive →
      142080^(c.depth+1) ∣ c.root.rows → c.root.beforeH = blocks*prime^(64*c.root.width) →
      c.cutoff < c.node.width → MoveRowRun host (.call entry) fixed returned c
        (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let W := p.stageWidth
    let M := prime^(p.w+1)
    let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
    let V := M^16*W
    ∀ record dest q (initial : Fin V → ZMod 2) (x : Fin 142081 → Fin V → ZMod 2) u S parent (seed : Stacks T prime),
    HelperFan fan x S →
    (∀ k : Fin 35, k ≠ 24 → S.L ((scheduledRecordPorts ports) k) = seed.L ((scheduledRecordPorts ports) k) ∧
      S.R ((scheduledRecordPorts ports) k) = seed.R ((scheduledRecordPorts ports) k)) →
    RecordReady (b := prime) (w := p.w) (W := W) (d := 16)
      (scheduledRecordPorts ports) M.size W.size record SparseRoleCircuit.encode (fun _ => blank) dest 0 q initial seed →
    (∀ k : Fin (rowSwapBlock.tapes+35), 35 ≤ k.val → S.L (ports k) = [] ∧ S.R (ports k) = []) →
    SiteMoveReady base fixed out returned aux slots p rate S parent →
    CopyBasisWorkspace (p.w+1) W A a S → CopyBasisWorkspace (p.w+1) W B b S →
    ∃ z F n, ∃ y : Fin V → ZMod 2, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n (cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1))
        (scheduledChild prime p.node (spec.child stage phase))+
        (setup+swaps*swapVolumeRate p.w+basisRate+390)*p.cells+
        3*cleanupWeight (S.L slot) (S.R slot)) ∧
      HelperFan fan (Function.update x owner y) F ∧
      (∀ k, k ∉ Set.range a → k ∉ Set.range b → k ∉ Set.range ports →
        k ∉ Set.range base → k ∉ Set.range out → F.L k = S.L k ∧ F.R k = S.R k) ∧
      ∀ s h, y (copyAddress.symm (AffineFieldProgram.run (selectedWord (p.w+1) spec.edge) s,h)) =
        x owner (copyAddress.symm (s,h)) := by
  intro spec
  obtain ⟨A,B,basisRate,build⟩ := basisInterval spec.edge spec.lo spec.hi spec.ordered spec.fits spec.profile
  refine ⟨A,B,basisRate,?_⟩
  intro P U T Q middle a b ports base fixed out returned aux slots entry slot fan owner layout freeFixed freeReturn freeAux qa qb
  obtain ⟨shared,recordSlot,source,apart,reverseOff,recordOff,privateBase,freeOut,fanSlot,fanOff⟩ := layout
  obtain ⟨code,run⟩ := build middle a b shared apart qa qb
  refine ⟨code,?_⟩
  intro host rate setup swaps interval p blocks pos rows label wide D R smaller W M inst V record dest q initial x u S parent seed
    live recordFrame stored clean ready forward backward
  have cells : V = p.cells := p.stageCells
  have nonzero : 0 < p.cells := by have := p.remainderSetup_le 1; omega
  have width : 0 < W := Nat.pos_of_mul_pos_left (show 0 < V by rw [cells]; exact nonzero)
  let price := cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1))
    (scheduledChild prime p.node (spec.child stage phase))+(setup+swaps*swapVolumeRate p.w)*p.cells
  let keep := fun k => k ∉ Set.range a ∧ k ∉ Set.range b ∧ k ∉ Set.range ports ∧
    k ∉ Set.range base ∧ k ∉ Set.range out
  have payload : RecordPayload slot (fun _ => blank) 0 (x owner) S := by
    rw [show slot = fan (owner.castAdd 2) from fanSlot]
    exact fanPayload live owner
  obtain ⟨z,F,n,y,exec,user,bill,answer,frame,effect⟩ := run host (p.w+1) W width (x owner) u S price keep
    (fun _ h => ⟨fun k eq => h.1 ⟨k,eq⟩,fun k eq => h.2.1 ⟨k,eq⟩⟩) payload forward backward (by
      intro loaded v E word same stock
      have off k (h : k ∉ Set.range a) := same k (fun l eq => h ⟨l,eq⟩)
      have growth k : cleanupWeight (E.L k) (E.R k) ≤ cleanupWeight (S.L k) (S.R k)+(basisRate+78)*p.cells := by
        have bound := stock [k] (by simp)
        change cleanupWeight (E.L k) (E.R k)+0 ≤ cleanupWeight (S.L k) (S.R k)+0+basisRate*V+78 at bound
        rw [cells] at bound
        rw [Nat.add_mul]
        omega
      have site := ready.afterPass a E _ growth off privateBase freeFixed freeReturn freeOut freeAux
      have packed := stored.returnPayload (outBank := scheduledRecordPorts ports) (F := E) (output := loaded)
        (fun k ne => by
          have h := off _ (recordOff ((Fin.castLEEmb (Nat.le_add_left 35 rowSwapBlock.tapes)) k) (fun eq => ne (Fin.ext eq)))
          exact ⟨h.1.trans (recordFrame k ne).1,h.2.trans (recordFrame k ne).2⟩) (fun k => by
          simpa only [recordSlot,List.map_ofFn] using (word k).symm)
      let size := phaseIntervalChild_volume spec.ordered spec.fits (p.w+1) W
      let input := fun k => loaded (Fin.cast size k)
      obtain ⟨z,G,t,call,sameUser,cost,result,_,rest⟩ := interval p blocks pos rows label wide D R smaller W width
        cells record dest q input v E (by simpa only [input,Fin.cast_cast,Fin.cast_refl,id_eq] using packed)
        (fun k hk => by
          have h := off _ (recordOff k (by omega))
          exact ⟨h.1.trans (clean k hk).1,h.2.trans (clean k hk).2⟩) parent site
      refine ⟨z,G,t,call,sameUser,?_,?_,fun k ne => rest _ (reverseOff k ne).1 (reverseOff k ne).2.1
        (reverseOff k ne).2.2,fun k h => rest _ h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
      · simpa only [source] using cost
      · intro k
        simpa only [recordSlot,List.map_ofFn] using result.src k)
  rw [fanSlot] at answer
  refine ⟨z,F,n,y,exec,user,?_,fanUpdate owner y live answer (fun k ne => frame _ (fanOff k ne)),fun k ha hb hp hs ho => frame k ⟨ha,hb,hp,hs,ho⟩,effect⟩
  intro js nd
  apply (bill js nd).trans
  apply Nat.add_le_add_left
  dsimp only [price]
  have size : basisRate*((prime^(p.w+1))^16*W) = basisRate*p.cells := congrArg (basisRate*·) cells
  dsimp only [slot]
  simp only [Nat.add_mul]
  omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
