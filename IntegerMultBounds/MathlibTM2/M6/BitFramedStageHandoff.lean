module

public import IntegerMultBounds.MathlibTM2.M6.BitFramedIdleWindow
public import IntegerMultBounds.MathlibTM2.M6.BitWideIdleCost
public import IntegerMultBounds.MathlibTM2.M6.BitWideStageWindow

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance framedStageHandoffNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- Run an idle sweep using the chart and compact owners left by a stage. -/
theorem framedStageHandoff {P U L : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (swapRoom : rowSwapBlock.states ≤ Q) (stage : Fin 9)
    {C : ℕ} (full : Fin (142081+2) ↪ Fin C) (control : Fin rowT ↪ Fin C) (words : Fin 6 ↪ Fin C)
    (stageBody : L → Pr L C Q prime U) (stageCode : Pr L C Q prime U)
    (oc : ∀ (i : Fin 142081) j, full (i.castAdd 2) ≠ control j) (ow : ∀ (i : Fin 142081) j, full (i.castAdd 2) ≠ words j) (cw : ∀ i j, control i ≠ words j) :
    let owners := (Fin.castAddEmb 2 (n := 142081)).trans full
    let B := rowSwapBlock.tapes+35
    let G := B+T
    let front := Fin.castAddEmb G (n := C)
    let fan := owners.trans front
    let parent := control.trans front
    let slot := ((scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24).castAdd T
    let selected := fun j : Fin idleCopies.length => idleTape stage idleCopies[j.val]
    let arena := fun j => Record.payloadBank (owners (selected j)) slot
    let share := Record.payloadBank ((scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24) (base rowSource)
    let table := fun j f => embProg (arena j) id (embProg share id (host f))
    let body := fun label : Fin idleCopies.length × P =>
      embProg id (Prod.mk label.1) (table label.1 label.2)
    let machine := Sum.elim (fun f => embProg front Sum.inl (stageBody f)) (fun f => embProg id Sum.inr (body f))
    ∃ (idle : Pr (Fin idleCopies.length × P) (C+G) Q prime U) (work : CutoffNodeInput → ℕ),
    (∃ C : ℝ, ∀ p, (work p : ℝ) ≤ C*((p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)) ∧
    ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width →
      c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → c.cutoff < c.node.width →
      MoveRowRun host entry base out c (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
      let idx (j : Fin idleCopies.length) := idleDirectoryIndex (stage,j)
      let W := p.idleWidth*142080
      let M := prime^(p.w+1)
      let child := fun j => cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (idx j))
      ∀ (x : Fin 142081 → Fin (M^128*W) → ZMod 2) (u : HS (C+G) Q prime U) (S : Stacks (C+G) prime), ∀ (fee : ℕ) (effect : State → State) (saved : Set (Fin C)),
        (∃ v E m a, Exec stageBody stageCode (mk (embDn front u) (embStk front S)) m (mk v E) ∧
          v.user = u.user ∧ CleanupBound (embStk front S) E m fee ∧ HelperFan full a E ∧
          (∀ i, cleanupWeight (E.L (owners i)) (E.R (owners i)) ≤ 2*p.cells+4) ∧
          (∀ i ∈ saved, E.L i = S.L (front i) ∧ E.R i = S.R (front i)) ∧
          (∀ i ∈ parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters) rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer, E.L (control i) = S.L (parent i) ∧ E.R (control i) = S.R (parent i)) ∧
          (∀ i : Fin 4, E.R (words (i.castAdd 2)) = stageChartWords (p.w+1) W false i) ∧
          (∀ i : Fin 2, E.R (words (i.natAdd 4)) = []) ∧
          ∀ j : Fin W, let addr := fun v => flatWindowEquiv (p.w+1) W (windowState (p.w+1) v,j)
            readRoles addr a = effect (readRoles addr x)) →
        (∀ j : Fin G, S.L (j.natAdd C) = [] ∧ S.R (j.natAdd C) = []) →
        MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters) rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer (embStk parent S) →
        ∃ (y : Fin 142081 → Fin (M^128*W) → ZMod 2) (F : Stacks (C+G) prime) (z : HS (C+G) Q prime U) (n : ℕ), Exec machine ((embProg front Sum.inl stageCode).seq (embProg id Sum.inr idle)) (mk u S) n (mk z F) ∧ CleanupBound S F n (fee+(work p+∑ j,child j)) ∧ z.user = u.user ∧
          (∀ l, (∀ i, fan i ≠ l) → (∀ j, front j = l → j ∈ saved) → F.L l = S.L l ∧ F.R l = S.R l) ∧
          HelperFan (full.trans front) y F ∧
          (∀ i, cleanupWeight (F.L (fan i)) (F.R (fan i)) ≤ 2*p.cells+4) ∧
          (∀ i : Fin 4, F.R (front (words (i.castAdd 2))) = stageChartWords (p.w+1) W false i) ∧
          (∀ i : Fin 2, F.R (front (words (i.natAdd 4))) = []) ∧
          (∀ j : Fin W, let addr := fun v => flatWindowEquiv (p.w+1) W (windowState (p.w+1) v,j)
            readRoles addr y = (Piece.remainder stage.val).run (effect (readRoles addr x))) := by
  intro owners B G front fan parent slot selected arena share table body machine
  obtain ⟨idle,work,bound,run⟩ := framedIdleWindow host base out apart ports baseOff outOff entry framed chain capacity swapRoom stage owners control words oc ow cw
  refine ⟨idle,work,bound,?_⟩
  intro p blocks pos rows align wide D R smaller idx W M child x u S fee effect saved before fresh ctrl
  obtain ⟨v,E,m,a,start,same,paid,rep,stock,kept,controls,headers,temps,act⟩ := before
  obtain ⟨q,A,first,_,user,view,away⟩ := exec_emb (body' := machine) (ι := Sum.inl) front.injective
    (fun _ => rfl) start u rfl S rfl
  rw [← view] at rep stock kept controls headers temps paid
  have current := ctrl.restore (F := embStk parent A) controls
  obtain ⟨y,F,z,n,finish,cost,last,out,weight,read,frame⟩ := run p blocks pos rows align wide D R smaller a (embDn id q) A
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
      enc,owners,Function.Embedding.trans_apply,front,G,port] using payload.symm
  · have keep := frame (front (full (j.natAdd 142081))) (fun l => by
      intro eq
      have ne := full.injective (front.injective eq)
      have h := congrArg Fin.val ne
      change l.val = 142081+j.val at h
      omega)
    simpa only [PointwiseRoleGate.bank,Tapes.append,Fin.addCases_right,embStk,Function.comp_apply,
      Function.Embedding.trans_apply,keep.1,keep.2] using rep (j.natAdd 142081) t

end IntegerMultBounds.MathlibTM2.M6.BitNode
