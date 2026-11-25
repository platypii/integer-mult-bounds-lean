module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledSiteBasis

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

/-- Private worker tapes used by the scalar window, excluding the live fan. -/
noncomputable def scalarWindowWork {T aN bN rN baseN outN fanN : ℕ}
    (a : Fin aN ↪ Fin T) (b : Fin bN ↪ Fin T) (ports : Fin rN ↪ Fin T)
    (base : Fin baseN ↪ Fin T) (out : Fin outN ↪ Fin T) (fan : Fin fanN ↪ Fin T) : List (Fin T) := by
  classical
  exact (List.finRange T).filter (fun k => decide (k ∉ Set.range fan ∧
    (k ∈ Set.range a ∨ k ∈ Set.range b ∨ k ∈ Set.range ports ∨ k ∈ Set.range base ∨ k ∈ Set.range out)))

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

/-- Physical return of a completed scalar window. Any subsequent window
shares the compacted fan and starts from its own private tapes. -/
structure ScalarWindowReturn {T V : ℕ} (fan : Fin (142081+2) ↪ Fin T) (work : List (Fin T))
    (data : Fin 142081 → Fin V → ZMod 2) (counterGrowth : ℕ) (S F : Stacks T prime) : Prop where
  fanData : HelperFan fan data F
  words : ∀ k : Fin 142081, F.L (fan (k.castAdd 2)) = [] ∧
    F.R (fan (k.castAdd 2)) = List.ofFn (fun h => SparseRoleCircuit.encode (data k h))
  counters : ∀ k : Fin 2, let port := fan (k.natAdd 142081)
    cleanupWeight (F.L port) (F.R port) ≤ cleanupWeight (S.L port) (S.R port)+counterGrowth
  empty : ∀ k ∈ work, F.L k = [] ∧ F.R k = []
  frame : ∀ k, k ∉ Set.range fan → k ∉ work → F.L k = S.L k ∧ F.R k = S.R k

theorem ScalarWindowReturn.tapeBound {T V fan work data growth} {S F : Stacks T prime}
    (result : ScalarWindowReturn (V := V) fan work data growth S F) (k : Fin T) :
    cleanupWeight (F.L k) (F.R k) ≤ max (2*V+4) (cleanupWeight (S.L k) (S.R k)+growth) := by
  by_cases inside : k ∈ Set.range fan
  · obtain ⟨j,rfl⟩ := inside
    induction j using Fin.addCases with
    | left j =>
      obtain ⟨l,r⟩ := result.words j
      simpa only [l,r,cleanupWeight,List.length_nil,List.length_ofFn,Nat.mul_zero,Nat.zero_add]
        using (Nat.le_max_left (2*V+4) (cleanupWeight (S.L (fan (j.castAdd 2))) (S.R (fan (j.castAdd 2)))+growth))
    | right j => exact (result.counters j).trans (Nat.le_max_right _ _)
  · by_cases used : k ∈ work
    · obtain ⟨l,r⟩ := result.empty k used
      simp only [l,r,cleanupWeight,List.length_nil,Nat.mul_zero,Nat.zero_add]
      omega
    · obtain ⟨l,r⟩ := result.frame k inside used
      rw [l,r]
      omega

/-- A disjoint site's prepared row survives a completed window. Its new
saved-tape rate includes only scalar work on the two fan counters. -/
theorem ScalarWindowReturn.nextReady {T V fan work data scalarRate} {S F : Stacks T prime}
    {p : CutoffNodeInput} (cells : V = p.cells)
    (result : ScalarWindowReturn (V := V) fan work data (scalarRate*p.cells) S F)
    {base fixed out returned aux slots rate parent}
    (ready : SiteMoveReady base fixed out returned aux slots p rate S parent) (large : 6 ≤ rate)
    (privateBase : ∀ k, k ≠ rowSource → base k ∉ Set.range fan ∧ base k ∉ work)
    (fixedOff : ∀ k, fixed k ∉ Set.range fan ∧ fixed k ∉ work)
    (returnOff : ∀ k, returned k ∉ Set.range fan ∧ returned k ∉ work)
    (outOff : ∀ k, out k ∉ Set.range fan ∧ out k ∉ work)
    (auxOff : ∀ k, aux k ∉ Set.range fan ∧ aux k ∉ work) :
    SiteMoveReady base fixed out returned aux slots p (rate+scalarRate) F parent := by
  have positive : 0 < p.cells := by have := p.remainderSetup_le 1; omega
  have compact : 2*V+4 ≤ rate*p.cells := by
    have h := Nat.mul_le_mul_right p.cells large
    omega
  have bound k (old : cleanupWeight (S.L k) (S.R k) ≤ rate*p.cells) :
      cleanupWeight (F.L k) (F.R k) ≤ (rate+scalarRate)*p.cells := by
    rw [Nat.add_mul]
    exact (result.tapeBound k).trans (max_le (by omega) (Nat.add_le_add_right old _))
  have agree {k} (off : k ∉ Set.range fan ∧ k ∉ work) := result.frame k off.1 off.2
  have blankAt {k} (off : k ∉ Set.range fan ∧ k ∉ work) (h : S.L k = [] ∧ S.R k = []) :=
    And.intro ((agree off).1.trans h.1) ((agree off).2.trans h.2)
  exact ⟨ready.controls,ready.empty,fun k ne =>
    ⟨(agree (privateBase k ne)).1.trans (ready.loaded k ne).1,
     (agree (privateBase k ne)).2.trans (ready.loaded k ne).2⟩,
    bound _ ready.payload,fun k hk off => bound _ (ready.exterior k hk off),
    fun k => blankAt (fixedOff k) (ready.fixedFree k),fun k => blankAt (returnOff k) (ready.returnedFree k),
    fun k => blankAt (outOff k) (ready.outFree k),(agree (auxOff 0)).2.trans ready.tmp,
    (agree (auxOff 1)).2.trans ready.saved⟩

/-- Execute the gates at the literal scalar schedule position around the basis
worker. The prefix's actual tape growth pays for the enlarged saved frame. -/
theorem installedSiteScalarMove (stage : Fin 9) (phase : StageRun) (afterCopy : Bool)
    (j : Fin (selectedPhaseSchedule afterCopy).1.length) :
    let spec := basisOccurrence (.inr (selectedPhaseIndex afterCopy j))
    ∃ (A B : List (FlatCoordinateSchedule.Op 16)) (basisRate states : ℕ),
    ∀ {P U : Type} {T Q : ℕ} (middle : Pr P T Q prime U)
      (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin T)
      (b : Fin (FlatCoordinateCleanSchedule.tapeCount B) ↪ Fin T)
      (ports : Fin (rowSwapBlock.tapes+35) ↪ Fin T) (base fixed : Fin rowT ↪ Fin T)
      (out returned : Fin (142081+2) ↪ Fin T) (aux : Fin 2 ↪ Fin T) (slots : List (Fin T)) (entry : P),
    ∀ (fan : Fin (142081+2) ↪ Fin T), let owner := spec.owner stage phase
    let work := scalarWindowWork a b ports base out fan
    (∀ k, k ∉ Set.range fixed → k ∉ Set.range returned → k ∈ slots) →
    SiteBasisLayout A B a b ports base out fan owner →
    (∀ k, fixed k ∉ Set.range a ∧ fixed k ∉ Set.range fan) →
    (∀ k, returned k ∉ Set.range a ∧ returned k ∉ Set.range fan) →
    (∀ k, aux k ∉ Set.range fan ∧ aux k ∉ Set.range a ∧ aux k ∉ Set.range b ∧
      aux k ∉ Set.range ports ∧ aux k ∉ Set.range base ∧ aux k ∉ Set.range out) →
    states ≤ Q →
    stateCount (FlatCoordinateCleanSchedule.program A) ≤ Q →
    stateCount (FlatCoordinateCleanSchedule.program B) ≤ Q →
    ∃ (code : Pr P T Q prime U) (scalarRate : ℕ), ∀ host rate setup swaps,
    600 ≤ rate → SiteIntervalRun host middle entry ports base fixed out returned aux slots (spec.child stage phase)
      (rate+scalarRate+(basisRate+78)) spec.lo spec.hi 8 setup swaps spec.ordered spec.fits →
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
    S.L (aux 0) = [] →
    (∀ k : Fin 142081, cleanupWeight (S.L (fan (k.castAdd 2))) (S.R (fan (k.castAdd 2))) ≤ rate*p.cells) →
    CopyBasisWorkspace (p.w+1) W A a S → CopyBasisWorkspace (p.w+1) W B b S →
    ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n (cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1))
        (scheduledChild prime p.node (spec.child stage phase))+
        (setup+swaps*swapVolumeRate p.w+basisRate+390+3*(rate+scalarRate)+scalarRate+142081*(rate+33)+work.length*rate+2)*p.cells) ∧
      ScalarWindowReturn fan work (selectedMoveOutput (w := p.w+1) (W := W) stage phase afterCopy j x)
        (scalarRate*p.cells) S F := by
  classical
  intro spec
  obtain ⟨A,B,basisRate,build⟩ := installedSiteBasis stage phase (.inr (selectedPhaseIndex afterCopy j))
  obtain ⟨states,block⟩ := framedScalarMoveBlock stage phase afterCopy j
  refine ⟨A,B,basisRate,states,?_⟩
  intro P U T Q middle a b ports base fixed out returned aux slots entry fan owner work covers layout freeFixed
    freeReturn freeAux capacity qa qb
  obtain ⟨basis,convert⟩ := build middle a b ports base fixed out returned aux slots entry fan layout
    (fun k => (freeFixed k).1) (fun k => (freeReturn k).1) (fun k => (freeAux k).2.1) qa qb
  obtain ⟨code,scalarRate,execute⟩ := block (P := P) (U := U) capacity fan basis
  let owners := List.finRange 142081
  let pack : Pr P T Q prime U := owners.foldr
    (fun i tail => (compactOwner (fan (i.castAdd 2)) (aux 0) (aux 1)).seq tail) (.act .done)
  refine ⟨(code.seq pack).seq (clearWorkTapes work),scalarRate,?_⟩
  intro host rate setup swaps large interval p blocks pos rows label wide D R smaller W M inst V record dest q
    initial x u S parent seed live recordFrame stored clean ready tmpLeft ownerStock forward backward
  have cells : V = p.cells := p.stageCells
  have nonzero : 0 < p.cells := by have := p.remainderSetup_le 1; omega
  let budget := cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (spec.child stage phase))
  let cost := setup+swaps*swapVolumeRate p.w+basisRate+390
  let price := budget+(cost+3*(rate+scalarRate))*p.cells
  let keep := fun k => k ∉ Set.range a ∧ k ∉ Set.range b ∧ k ∉ Set.range ports ∧
    k ∉ Set.range base ∧ k ∉ Set.range out
  obtain ⟨z,F,n,run,user,bill,preserved,answer⟩ := execute host (p.w+1) W x u S price
    (show 0 < V by rw [cells]; exact nonzero) live keep (by
      intro data v E liveE same growth
      have frame k (off : k ∉ Set.range fan) := same k (fun h eq => off ⟨h,eq⟩)
      have outside {k : Fin T} (ne : k ≠ a (segmentSource A))
          (off : ∀ h, h ≠ owner.castAdd 2 → fan h ≠ k) : k ∉ Set.range fan := by
        rintro ⟨h,eq⟩
        by_cases hit : h = owner.castAdd 2
        · subst h
          exact ne (eq.symm.trans layout.fanSlot.symm)
        · exact off h hit eq
      have baseOff k (ne : k ≠ rowSource) := outside (fun eq => ne (base.injective (eq.trans layout.source)))
        (fun h miss eq => (layout.fanOff h miss).2.2.2.1 ⟨k,eq.symm⟩)
      have outOff k := outside (fun eq => layout.freeOut k ⟨_,eq.symm⟩)
        (fun h miss eq => (layout.fanOff h miss).2.2.2.2 ⟨k,eq.symm⟩)
      have portOff (k : Fin (rowSwapBlock.tapes+35)) (ne : k.val ≠ 24) :=
        outside (fun eq => ne (congrArg Fin.val (ports.injective (eq.trans layout.recordSlot))))
          (fun h miss eq => (layout.fanOff h miss).2.2.1 ⟨k,eq.symm⟩)
      have site := ready.afterPass fan E scalarRate (fun k => by simpa only [← cells] using growth k)
        frame baseOff (fun k => (freeFixed k).2) (fun k => (freeReturn k).2) outOff (fun k => (freeAux k).1)
      obtain ⟨q,G,t,y,exec,user,paid,result,rest,action⟩ := convert host (rate+scalarRate) setup swaps interval
        p blocks pos rows label wide D R smaller record dest q initial data v E parent seed liveE
        (fun k ne => by
          have h := frame _ (portOff ((Fin.castLEEmb (Nat.le_add_left 35 rowSwapBlock.tapes)) k) (fun e => ne (Fin.ext e)))
          exact ⟨h.1.trans (recordFrame k ne).1,h.2.trans (recordFrame k ne).2⟩)
        stored (fun k hk => by
          have h := frame _ (portOff k (by omega))
          exact ⟨h.1.trans (clean k hk).1,h.2.trans (clean k hk).2⟩) site
        (fun k ne h => by
          have eq := frame _ (outside (a.injective.ne ne) (fun i hi eq => (layout.fanOff i hi).1 ⟨k,eq.symm⟩))
          rw [eq.1,eq.2]; exact forward k ne h)
        (fun k ne h => by
          have eq := frame _ (outside (fun eq => ne (b.injective (eq.trans layout.shared)))
            (fun i hi eq => (layout.fanOff i hi).2.1 ⟨k,eq.symm⟩))
          rw [eq.1,eq.2]; exact backward k ne h)
      refine ⟨q,G,t,y,exec,user,?_,fun k h => rest k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2,result,action⟩
      intro js nd
      apply (paid js nd).trans
      apply Nat.add_le_add_left
      have payload := site.payload
      rw [← layout.source] at payload
      change budget+cost*p.cells+3*_ ≤ price
      dsimp only [price]
      rw [Nat.add_mul cost,Nat.mul_assoc 3]
      omega)
  have regs (k : Fin 142081) : [fan (k.castAdd 2),aux 0,aux 1].Nodup := by
    have neq (h : Fin 2) : fan (k.castAdd 2) ≠ aux h := fun e => (freeAux h).1 ⟨_,e⟩
    simp [List.nodup_cons,neq,aux.injective.ne (by decide : (0 : Fin 2) ≠ 1)]
  obtain ⟨last,G,t,compact,same,paid,result,words,frame⟩ := compactReturnedOwners host fan
    (aux 0) (aux 1) regs owners (List.nodup_finRange _) _ z S F n _ (rate*p.cells) bill answer
    (fun k _ => ownerStock k) (((preserved _ (freeAux 0).2).1 (freeAux 0).1).1.trans tmpLeft)
    (((preserved _ (freeAux 0).2).1 (freeAux 0).1).2.trans ready.tmp) (((preserved _ (freeAux 1).2).1 (freeAux 1).1).2.trans ready.saved)
  have nd : work.Nodup := (List.nodup_finRange _).filter _
  have mem k : k ∈ work ↔ k ∉ Set.range fan ∧
      (k ∈ Set.range a ∨ k ∈ Set.range b ∨ k ∈ Set.range ports ∨ k ∈ Set.range base ∨ k ∈ Set.range out) := by
    simp [work,scalarWindowWork]
  have safe k : fan k ∉ work := fun h => ((mem _).mp h).1 ⟨k,rfl⟩
  obtain ⟨z',zu,clear⟩ := clearWorkTapes_exec host work nd last G
  let H := {G with L := fun k => if k ∈ work then [] else G.L k,
                   R := fun k => if k ∈ work then [] else G.R k}
  have empty k (hk : k ∈ work) : H.L k = [] ∧ H.R k = [] := by simp [H,hk]
  have clearedCost := cleanupBound_clearBank work nd paid (Nat.le_refl (tapeCharge cleanupWeight work G+1))
    (F := H) empty (fun k => by by_cases hk : k ∈ work <;> simp [H,hk])
  refine ⟨z',H,_,(run.seq compact).seq clear,zu.trans (same.trans user),?_,?_,?_,?_,empty,?_⟩
  · intro js nd
    apply (clearedCost js nd).trans
    apply Nat.add_le_add_left
    have stock := ready.workStock large work (fun k _ _ => by
      by_cases f : k ∈ Set.range fixed
      · exact Or.inr (Or.inl f)
      by_cases r : k ∈ Set.range returned
      · exact Or.inr (Or.inr r)
      exact Or.inl (covers k f r))
    change price+scalarRate*V+owners.length*(rate*p.cells+14*V+19)+1+tapeCharge cleanupWeight work S+1 ≤
      budget+(cost+3*(rate+scalarRate)+scalarRate+142081*(rate+33)+work.length*rate+2)*p.cells
    rw [cells,show owners.length = 142081 from List.length_finRange]
    dsimp only [price]
    ring_nf at stock ⊢
    omega
  · intro k h
    simpa only [embStk,Function.comp_apply,H,ite_eq_right (safe k)] using result k h
  · intro k
    simpa only [H,ite_eq_right (safe _)] using words k (List.mem_finRange k)
  · intro k port
    have ne (i : Fin 142081) : i.castAdd 2 ≠ k.natAdd 142081 := by
      intro eq
      have h := congrArg Fin.val eq
      change i.val = 142081+k.val at h
      omega
    have h := (preserved port (layout.fanOff _ (ne owner).symm)).2
    have eq := frame port (fun j _ => fan.injective.ne (ne j))
    change cleanupWeight (H.L port) (H.R port) ≤ _
    have clearPort : port ∉ work := safe _
    simp only [H,ite_eq_right clearPort]
    rw [eq.1,eq.2]
    simpa only [← cells] using h
  · intro k hf hw
    have outside := fun h => hw ((mem k).2 ⟨hf,h⟩)
    have h := frame k (fun i _ e => hf ⟨_,e⟩)
    have old := (preserved k ⟨fun h => outside (Or.inl h),fun h => outside (Or.inr (Or.inl h)),
      fun h => outside (Or.inr (Or.inr (Or.inl h))),fun h => outside (Or.inr (Or.inr (Or.inr (Or.inl h)))),
      fun h => outside (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩).1 hf
    exact ⟨(ite_eq_right hw).trans (h.1.trans old.1),(ite_eq_right hw).trans (h.2.trans old.2)⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
