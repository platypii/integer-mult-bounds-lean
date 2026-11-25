module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledSiteBasis

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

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
    SiteBasisLayout A B a b ports base out fan owner →
    (∀ k, fixed k ∉ Set.range a ∧ fixed k ∉ Set.range fan) →
    (∀ k, returned k ∉ Set.range a ∧ returned k ∉ Set.range fan) →
    (∀ k, aux k ∉ Set.range fan ∧ aux k ∉ Set.range a ∧ aux k ∉ Set.range b ∧
      aux k ∉ Set.range ports ∧ aux k ∉ Set.range base ∧ aux k ∉ Set.range out) →
    states ≤ Q →
    stateCount (FlatCoordinateCleanSchedule.program A) ≤ Q →
    stateCount (FlatCoordinateCleanSchedule.program B) ≤ Q →
    ∃ (code : Pr P T Q prime U) (scalarRate : ℕ), ∀ host rate setup swaps,
    SiteIntervalRun host middle entry ports base fixed out returned aux slots (spec.child stage phase)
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
        (setup+swaps*swapVolumeRate p.w+basisRate+390+3*(rate+scalarRate)+scalarRate+142081*(rate+33)+1)*p.cells) ∧
      HelperFan fan (selectedMoveOutput (w := p.w+1) (W := W) stage phase afterCopy j x) F ∧
      (∀ k : Fin 142081, F.L (fan (k.castAdd 2)) = [] ∧ F.R (fan (k.castAdd 2)) =
        List.ofFn (fun h => SparseRoleCircuit.encode (selectedMoveOutput (w := p.w+1) (W := W) stage phase afterCopy j x k h))) ∧
      ∀ k, k ∉ Set.range fan → k ∉ Set.range a → k ∉ Set.range b → k ∉ Set.range ports →
        k ∉ Set.range base → k ∉ Set.range out → F.L k = S.L k ∧ F.R k = S.R k := by
  intro spec
  obtain ⟨A,B,basisRate,build⟩ := installedSiteBasis stage phase (.inr (selectedPhaseIndex afterCopy j))
  obtain ⟨states,block⟩ := framedScalarMoveBlock stage phase afterCopy j
  refine ⟨A,B,basisRate,states,?_⟩
  intro P U T Q middle a b ports base fixed out returned aux slots entry fan owner layout freeFixed
    freeReturn freeAux capacity qa qb
  obtain ⟨basis,convert⟩ := build middle a b ports base fixed out returned aux slots entry fan layout
    (fun k => (freeFixed k).1) (fun k => (freeReturn k).1) (fun k => (freeAux k).2.1) qa qb
  obtain ⟨code,scalarRate,execute⟩ := block (P := P) (U := U) capacity fan basis
  let owners := List.finRange 142081
  let pack : Pr P T Q prime U := owners.foldr
    (fun i tail => (compactOwner (fan (i.castAdd 2)) (aux 0) (aux 1)).seq tail) (.act .done)
  refine ⟨code.seq pack,scalarRate,?_⟩
  intro host rate setup swaps interval p blocks pos rows label wide D R smaller W M inst V record dest q
    initial x u S parent seed live recordFrame stored clean ready tmpLeft ownerStock forward backward
  have cells : V = p.cells := p.stageCells
  have nonzero : 0 < p.cells := by have := p.remainderSetup_le 1; omega
  let budget := cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (spec.child stage phase))
  let cost := setup+swaps*swapVolumeRate p.w+basisRate+390
  let price := budget+(cost+3*(rate+scalarRate))*p.cells
  let keep := fun k => k ∉ Set.range fan ∧ k ∉ Set.range a ∧ k ∉ Set.range b ∧ k ∉ Set.range ports ∧
    k ∉ Set.range base ∧ k ∉ Set.range out
  obtain ⟨z,F,n,run,user,bill,preserved,answer⟩ := execute host (p.w+1) W x u S price
    (show 0 < V by rw [cells]; exact nonzero) live keep (fun _ h => h.1) (by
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
      refine ⟨q,G,t,y,exec,user,?_,fun k h => rest k h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2,result,action⟩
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
    (fun k _ => ownerStock k) ((preserved _ (freeAux 0)).1.trans tmpLeft)
    ((preserved _ (freeAux 0)).2.trans ready.tmp) ((preserved _ (freeAux 1)).2.trans ready.saved)
  refine ⟨last,G,n+t,run.seq compact,same.trans user,?_,result,fun k => words k (List.mem_finRange k),?_⟩
  · intro js nd
    apply (paid js nd).trans
    apply Nat.add_le_add_left
    change price+scalarRate*V+owners.length*(rate*p.cells+14*V+19)+1 ≤
      budget+(cost+3*(rate+scalarRate)+scalarRate+142081*(rate+33)+1)*p.cells
    rw [cells,show owners.length = 142081 from List.length_finRange]
    dsimp only [price]
    ring_nf
    omega
  · intro k hf ha hb hp hs ho
    have h := frame k (fun i _ e => hf ⟨_,e⟩)
    have old := preserved k ⟨hf,ha,hb,hp,hs,ho⟩
    exact ⟨h.1.trans old.1,h.2.trans old.2⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
