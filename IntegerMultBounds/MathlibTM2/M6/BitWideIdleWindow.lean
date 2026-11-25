module

public import IntegerMultBounds.MathlibTM2.M6.BitLiveIdlePack
public import IntegerMultBounds.MathlibTM2.M6.BitIdleWindowTraversal

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance wideIdleWindowNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

local notation "B" => rowSwapBlock.tapes+35

/-- Execute the wide remainder in directory order with one private workspace. -/
theorem wideIdleWindow {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (stage : Fin 9) (installed : ∀ j : Fin idleCopies.length, IdlePackOn blocks registers directory counters split
      source temp buffer D R dst host stage idleCopies[j.val].2 (idleDirectoryIndex (stage,j)))
    {C : ℕ} (owners : Fin 142081 ↪ Fin C) (control : Fin (T+N) ↪ Fin C) (words : Fin 6 ↪ Fin C)
    (oc : ∀ i j, owners i ≠ control j) (ow : ∀ i j, owners i ≠ words j) (cw : ∀ i j, control i ≠ words j) :
    let H := (T+N)+10
    let G := B+H
    let front := Fin.castAddEmb G (n := C)
    let fan := owners.trans front
    let parent := control.trans front
    let chart := words.trans front
    let caller := Fin.castAddEmb N (n := T)
    let regs := registers.trans caller
    let fields := caller ∘ directory
    let count := counters.trans caller
    let bank := split.trans caller
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    let reset := parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory
      (registers 38) counters temp buffer
    reset.Nodup → source ∉ reset → (∀ j k, bank j ≠ regs k) → (∀ j, caller source ≠ bank j) →
    let slot := ((scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24).castAdd H
    let selected := fun j : Fin idleCopies.length => idleTape stage idleCopies[j.val]
    let arena := fun j => Record.payloadBank (owners (selected j)) slot
    let place := Fin.castAddEmb 10 (n := T+N)
    let share := Record.payloadBank ((scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24) (place (caller source))
    let table := fun j f => embProg (arena j) id (embProg share id (embProg place id (host f)))
    let body := fun label : Fin idleCopies.length × Option (P ⊕ K) =>
      embProg id (Prod.mk label.1) (table label.1 label.2)
    ∃ (code : Pr (Fin idleCopies.length × Option (P ⊕ K)) (C+G) Q prime U) (setup swaps rate : Fin idleCopies.length → ℕ),
    ∀ localRate leafRate : ℝ, D ≤ localRate → R ≤ leafRate → ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) → (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      64*p.cutoff < 49*(p.w+1) →
      let idx (j : Fin idleCopies.length) := idleDirectoryIndex (stage,j)
      (∀ j, 4096*p.cutoff < 49*(nodeChildren5[(idx j).val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))) localRate leafRate p (idx j)) →
      let W := p.idleWidth*142080
      let M := prime^(p.w+1)
      let price (j : Fin idleCopies.length) := 300*p.cells+((18*M.size+8*W.size+8*(p.w+1)+11*(p.w+1).size+53)+
        (cutoffTreeBudget localRate leafRate p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (idx j))+
          2000001100*p.cells+4*(N+intervalSplitTapes+1)+2+4*(2*p.cells+4)+
          rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells))+4*(B-1)+1)+4*G+1+14*p.cells+19
      ∀ (x : Fin 142081 → Fin (M^128*W) → ZMod 2) (u : HS (C+G) Q prime U) (S : Stacks (C+G) prime), (∀ i, RecordPayload (fan i) (fun _ => blank) 0 (x i) S) →
        (∀ i, cleanupWeight (S.L (fan i)) (S.R (fan i)) ≤ 2*p.cells+4) →
        (∀ i : Fin 4, S.R (chart (i.castAdd 2)) = stageChartWords (p.w+1) W false i) →
        (∀ j : Fin G, S.L (j.natAdd C) = [] ∧ S.R (j.natAdd C) = []) →
        S.R (chart 4) = [] → S.R (chart 5) = [] →
        MoveControls p r fields cut count (caller temp) (caller buffer) (embStk parent S) →
        ∃ (y : Fin 142081 → Fin (M^128*W) → ZMod 2) (F : Stacks (C+G) prime) (z : HS (C+G) Q prime U) (n : ℕ), Exec body code (mk u S) n (mk z F) ∧ CleanupBound S F n ((∑ j,price j)+1) ∧ z.user = u.user ∧
          (∀ i, RecordPayload (fan i) (fun _ => blank) 0 (y i) F) ∧
          (∀ i, cleanupWeight (F.L (fan i)) (F.R (fan i)) ≤ 2*p.cells+4) ∧
          (∀ j : Fin W, let addr := fun v => flatWindowEquiv (p.w+1) W (windowState (p.w+1) v,j)
            readRoles addr y = (Piece.remainder stage.val).run (readRoles addr x)) ∧
          ∀ t, (∀ i, fan i ≠ t) → F.L t = S.L t ∧ F.R t = S.R t := by
  intro H G front fan parent chart caller regs fields count bank r cut reset unique sourceOff bankOff payloadBank
    slot selected arena place share table body
  classical
  have privateOff (j : Fin G) (l : Fin C) : j.natAdd C ≠ front l := by
    intro eq
    have v := congrArg Fin.val eq
    change C+j.val = l.val at v
    omega
  have disjoint j (l : Fin C) (ne : owners (selected j) ≠ l) i : arena j i ≠ front l := by
    by_cases hit : i = slot
    · subst i
      rw [show arena j slot = front (owners (selected j)) from Record.payloadBank_shared _ _]
      exact front.injective.ne ne
    · rw [show arena j i = i.natAdd C from Record.payloadBank_private _ _ _ hit]
      exact privateOff i l
  have branch (j : Fin idleCopies.length) := liveIdlePack blocks registers directory counters split source temp buffer D R dst host stage
    idleCopies[j.val].2 (idleDirectoryIndex (stage,j)) (installed j) (arena j) chart
    (fun i h => disjoint j _ (ow _ h) i) parent (fun i h => disjoint j _ (oc _ h) i)
    (fun i h => front.injective.ne (cw i h)) unique sourceOff bankOff payloadBank
  choose program setup swaps rate run using branch
  let call := fun j => embProg id (Prod.mk j) (program j)
  refine ⟨Prog.seqList (idleCopies.map (fun k => call (idleCopyIndex k))),setup,swaps,rate,?_⟩
  intro localRate leafRate localRoom leafRoom p pos rows align off wide idx recurse W M price x u S live compact ready fresh ht hs ctrl
  apply traverseIdleRecordsWithStock stage body fan call price S u x live (fun l r => cleanupWeight l r ≤ 2*p.cells+4) compact
  intro j k a v A represented stock frame
  have same : arena j slot = fan (selected j) := Record.payloadBank_shared _ _
  have keepWord h := frame (chart h) (fun i => front.injective.ne (ow i h))
  have current := ctrl.restore (F := embStk parent A) (fun l _ => frame _ (fun i => front.injective.ne (oc i l)))
  obtain ⟨z,F,n,y,exec,user,paid,out,weight,read,saved⟩ := run j localRate leafRate localRoom leafRoom p pos rows align off wide (recurse j) a (embDn id v) A
    (same.symm ▸ represented) (fun h => (keepWord _).2.trans (ready h)) (fun l ne => by
      rw [show arena j l = l.natAdd C from Record.payloadBank_private _ _ _ ne]
      have h := frame _ (fun i => (privateOff l (owners i)).symm)
      exact ⟨h.1.trans (fresh l).1,h.2.trans (fresh l).2⟩)
    ((keepWord _).2.trans ht) ((keepWord _).2.trans hs) current
  obtain ⟨z',F',placed,_,user',view,_⟩ := exec_emb (e := id) (body' := body) (ι := Prod.mk j)
    Function.injective_id (fun _ => rfl) exec v rfl A rfl
  change F' = F at view
  subst F'
  change RecordPayload (arena j slot) _ _ _ F at out
  change cleanupWeight (F.L (arena j slot)) (F.R (arena j slot)) = _ at weight
  rw [same] at out weight
  have initial : cleanupWeight (A.L (arena j slot)) (A.R (arena j slot)) ≤ 2*p.cells+4 := same.symm ▸ stock
  refine ⟨z',F,n,y,placed,user'.trans user,?_,out,weight.le,read,fun l ne => saved l (same.symm ▸ ne)⟩
  intro tapes nd
  apply (paid tapes nd).trans
  dsimp only [price]
  gcongr
  exact initial

end IntegerMultBounds.MathlibTM2.M6.BitNode
