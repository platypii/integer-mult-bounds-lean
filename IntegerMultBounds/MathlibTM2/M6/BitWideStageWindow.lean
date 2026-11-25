module

public import IntegerMultBounds.MathlibTM2.M6.BitWideIdleWindow
public import IntegerMultBounds.MathlibTM2.M6.BitFlatWideStage

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance wideStageWindowNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

local notation "B" => rowSwapBlock.tapes+35

/-- Follow a flat stage on the live owner bank by the complete wide idle directory. -/
theorem wideStageWindow {U K L : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (stage : Fin 9) (installed : ∀ j : Fin idleCopies.length, IdlePackOn blocks registers directory counters split
      source temp buffer D R dst host stage idleCopies[j.val].2 (idleDirectoryIndex (stage,j)))
    {C : ℕ} (full : Fin (142081+2) ↪ Fin C) (control : Fin (T+N) ↪ Fin C) (words : Fin 6 ↪ Fin C)
    (stageBody : L → Pr L C Q prime U) (stageCode : Pr L C Q prime U)
    (oc : ∀ (i : Fin 142081) j, full (i.castAdd 2) ≠ control j) (ow : ∀ (i : Fin 142081) j, full (i.castAdd 2) ≠ words j) (cw : ∀ i j, control i ≠ words j) :
    let owners := (Fin.castAddEmb 2 (n := 142081)).trans full
    let H := (T+N)+10
    let G := B+H
    let front := Fin.castAddEmb G (n := C)
    let fan := owners.trans front
    let parent := control.trans front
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
    let machine := Sum.elim (fun f => embProg front Sum.inl (stageBody f)) (fun f => embProg id Sum.inr (body f))
    ∃ (idle : Pr (Fin idleCopies.length × Option (P ⊕ K)) (C+G) Q prime U) (setup swaps rate : Fin idleCopies.length → ℕ),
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
      ∀ (x : Fin 142081 → Fin (M^128*W) → ZMod 2) (u : HS (C+G) Q prime U) (S : Stacks (C+G) prime), ∀ (fee : ℕ) (effect : State → State) (saved : Set (Fin C)),
        (∃ v E m a, Exec stageBody stageCode (mk (embDn front u) (embStk front S)) m (mk v E) ∧
          v.user = u.user ∧ CleanupBound (embStk front S) E m fee ∧ HelperFan full a E ∧
          (∀ i, cleanupWeight (E.L (owners i)) (E.R (owners i)) ≤ 2*p.cells+4) ∧
          (∀ i ∈ saved, E.L i = S.L (front i) ∧ E.R i = S.R (front i)) ∧
          (∀ i ∈ parentMoveReset r fields cut count (caller temp) (caller buffer), E.L (control i) = S.L (parent i) ∧ E.R (control i) = S.R (parent i)) ∧
          (∀ i : Fin 4, E.R (words (i.castAdd 2)) = stageChartWords (p.w+1) W false i) ∧
          (∀ i : Fin 2, E.R (words (i.natAdd 4)) = []) ∧
          ∀ j : Fin W, let addr := fun v => flatWindowEquiv (p.w+1) W (windowState (p.w+1) v,j)
            readRoles addr a = effect (readRoles addr x)) →
        (∀ j : Fin G, S.L (j.natAdd C) = [] ∧ S.R (j.natAdd C) = []) →
        MoveControls p r fields cut count (caller temp) (caller buffer) (embStk parent S) →
        ∃ (y : Fin 142081 → Fin (M^128*W) → ZMod 2) (F : Stacks (C+G) prime) (z : HS (C+G) Q prime U) (n : ℕ), Exec machine ((embProg front Sum.inl stageCode).seq (embProg id Sum.inr idle)) (mk u S) n (mk z F) ∧ CleanupBound S F n (fee+((∑ j,price j)+1)) ∧ z.user = u.user ∧
          (∀ l, (∀ i, fan i ≠ l) → (∀ j, front j = l → j ∈ saved) → F.L l = S.L l ∧ F.R l = S.R l) ∧
          HelperFan (full.trans front) y F ∧
          (∀ i, cleanupWeight (F.L (fan i)) (F.R (fan i)) ≤ 2*p.cells+4) ∧
          (∀ i : Fin 4, F.R (front (words (i.castAdd 2))) = stageChartWords (p.w+1) W false i) ∧
          (∀ i : Fin 2, F.R (front (words (i.natAdd 4))) = []) ∧
          (∀ j : Fin W, let addr := fun v => flatWindowEquiv (p.w+1) W (windowState (p.w+1) v,j)
            readRoles addr y = (Piece.remainder stage.val).run (effect (readRoles addr x))) := by
  intro owners H G front fan parent caller regs fields count bank r cut reset unique sourceOff bankOff sourceBank slot selected arena place share table body machine
  obtain ⟨idle,setup,swaps,rate,run⟩ := wideIdleWindow blocks registers directory counters split source temp buffer D R dst host stage installed
    owners control words oc ow cw unique sourceOff bankOff sourceBank
  refine ⟨idle,setup,swaps,rate,?_⟩
  intro localRate leafRate localRoom leafRoom p pos rows align off wide idx recurse W M price x u S fee effect saved before fresh ctrl
  obtain ⟨v,E,m,a,start,same,paid,rep,stock,kept,controls,headers,temps,act⟩ := before
  obtain ⟨q,A,first,_,user,view,away⟩ := exec_emb (body' := machine) (ι := Sum.inl) front.injective
    (fun _ => rfl) start u rfl S rfl
  rw [← view] at rep stock kept controls headers temps paid
  have current := ctrl.restore (F := embStk parent A) controls
  obtain ⟨y,F,z,n,finish,cost,last,out,weight,read,frame⟩ := run localRate leafRate localRoom leafRoom p pos rows align off wide recurse a (embDn id q) A
    (fun i => fanPayload rep i) stock headers (fun j => by
      have h := away (j.natAdd C) (fun i eq => by
        have v := congrArg Fin.val eq
        change i.val = C+j.val at v
        omega)
      exact ⟨h.1.trans (fresh j).1,h.2.trans (fresh j).2⟩)
    (temps 0) (temps 1) current
  obtain ⟨z',F',second,_,user',view',_⟩ := exec_emb (e := id) (body' := machine) (ι := Sum.inr)
    Function.injective_id (fun _ => rfl) finish q rfl A rfl
  change F' = F at view'
  subst F'
  have chart i := (frame (front (words i)) (fun j => front.injective.ne (ow j i))).2
  refine ⟨y,F,z',m+n,first.seq second,(CleanupBound.place front away paid).seq cost,user'.trans (last.trans (user.trans same)),
    ?_,?_,weight,fun i => (chart _).trans (headers i),fun i => (chart _).trans (temps i),fun j => (read j).trans (congrArg (Piece.remainder stage.val).run (act j))⟩
  · intro l offFan keep
    have tail := frame l offFan
    by_cases hit : ∃ j, front j = l
    · obtain ⟨j,rfl⟩ := hit
      have h := kept j (keep j rfl)
      exact ⟨tail.1.trans h.1,tail.2.trans h.2⟩
    · have h := away l (fun j eq => hit ⟨j,eq⟩)
      exact ⟨tail.1.trans h.1,tail.2.trans h.2⟩
  intro i
  refine Fin.addCases (fun j t => ?_) (fun j t => ?_) i
  · have payload := out j t
    rw [encodedOwnerCell] at payload
    have port : (Fin.castAddEmb 2) j = j.castAdd 2 := rfl
    have enc : SparseRoleCircuit.encoded (a := prime) y j = fun i => SparseRoleCircuit.encode (y j i) := rfl
    simpa only [PointwiseRoleGate.bank,Tapes.append,Fin.addCases_left,embStk,Function.comp_apply,
      enc,owners,Function.Embedding.trans_apply,front,G,H,port] using payload.symm
  · have keep := frame (front (full (j.natAdd 142081))) (fun l => by
      intro eq
      have ne := full.injective (front.injective eq)
      have h := congrArg Fin.val ne
      change l.val = 142081+j.val at h
      omega)
    simpa only [PointwiseRoleGate.bank,Tapes.append,Fin.addCases_right,embStk,Function.comp_apply,
      Function.Embedding.trans_apply,keep.1,keep.2] using rep (j.natAdd 142081) t

end IntegerMultBounds.MathlibTM2.M6.BitNode
