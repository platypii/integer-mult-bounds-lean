module

public import IntegerMultBounds.MathlibTM2.M6.BitFramedLiveIdle
public import IntegerMultBounds.MathlibTM2.M6.BitWideIdleCost
public import IntegerMultBounds.MathlibTM2.M6.BitWideIdleWindow

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance framedIdleWindowNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

private theorem sumIdleCharges {k : ℕ} (price work child : Fin k → ℕ) (extra cells : ℕ)
    (each : ∀ j, price j ≤ work j + extra*cells + child j) :
    (∑ j,price j)+1 ≤ ((∑ j,work j)+k*extra*cells+1)+∑ j,child j := by
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at sum
  rw [Nat.mul_assoc]
  exact (Nat.add_le_add_right sum 1).trans_eq (by ac_rfl)

/-- Traverse the full idle directory on the framed row machine. -/
theorem framedIdleWindow {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (swapRoom : rowSwapBlock.states ≤ Q) (stage : Fin 9)
    {C : ℕ} (owners : Fin 142081 ↪ Fin C) (control : Fin rowT ↪ Fin C) (words : Fin 6 ↪ Fin C)
    (oc : ∀ i j, owners i ≠ control j) (ow : ∀ i j, owners i ≠ words j) (cw : ∀ i j, control i ≠ words j) :
    let B := rowSwapBlock.tapes+35
    let G := B+T
    let front := Fin.castAddEmb G (n := C)
    let fan := owners.trans front
    let parent := control.trans front
    let chart := words.trans front
    let slot := ((scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24).castAdd T
    let selected := fun j : Fin idleCopies.length => idleTape stage idleCopies[j.val]
    let arena := fun j => Record.payloadBank (owners (selected j)) slot
    let share := Record.payloadBank ((scheduledRecordPorts (Function.Embedding.refl (Fin B))) 24) (base rowSource)
    let table := fun j f => embProg (arena j) id (embProg share id (host f))
    let body := fun label : Fin idleCopies.length × P =>
      embProg id (Prod.mk label.1) (table label.1 label.2)
    ∃ (code : Pr (Fin idleCopies.length × P) (C+G) Q prime U) (work : CutoffNodeInput → ℕ),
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
      ∀ (x : Fin 142081 → Fin (M^128*W) → ZMod 2) (u : HS (C+G) Q prime U) (S : Stacks (C+G) prime), (∀ i, RecordPayload (fan i) (fun _ => blank) 0 (x i) S) →
        (∀ i, cleanupWeight (S.L (fan i)) (S.R (fan i)) ≤ 2*p.cells+4) →
        (∀ i : Fin 4, S.R (chart (i.castAdd 2)) = stageChartWords (p.w+1) W false i) →
        (∀ j : Fin G, S.L (j.natAdd C) = [] ∧ S.R (j.natAdd C) = []) →
        S.R (chart 4) = [] → S.R (chart 5) = [] →
        MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters) rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer (embStk parent S) →
        ∃ (y : Fin 142081 → Fin (M^128*W) → ZMod 2) (F : Stacks (C+G) prime) (z : HS (C+G) Q prime U) (n : ℕ), Exec body code (mk u S) n (mk z F) ∧ CleanupBound S F n (work p+∑ j,child j) ∧ z.user = u.user ∧
          (∀ i, RecordPayload (fan i) (fun _ => blank) 0 (y i) F) ∧
          (∀ i, cleanupWeight (F.L (fan i)) (F.R (fan i)) ≤ 2*p.cells+4) ∧
          (∀ j : Fin W, let addr := fun v => flatWindowEquiv (p.w+1) W (windowState (p.w+1) v,j)
            readRoles addr y = (Piece.remainder stage.val).run (readRoles addr x)) ∧
          ∀ t, (∀ i, fan i ≠ t) → F.L t = S.L t ∧ F.R t = S.R t := by
  intro B G front fan parent chart slot selected arena share table body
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
  have branch (j : Fin idleCopies.length) := framedLiveIdlePack host base out apart ports baseOff outOff entry framed chain capacity swapRoom stage j (arena j) chart
    (fun i h => disjoint j _ (ow _ h) i) parent (fun i h => disjoint j _ (oc _ h) i)
    (fun i h => front.injective.ne (cw i h))
  choose program setup swaps rate run using branch
  let call := fun j => embProg id (Prod.mk j) (program j)
  let extra := (prime+9)*600+3*1192+12
  let localWork (p : CutoffNodeInput) := (∑ j, wideIdleLocal T B G (setup j) (swaps j) (rate j) p)+
    idleCopies.length*extra*p.cells+1
  refine ⟨Prog.seqList (idleCopies.map (fun k => call (idleCopyIndex k))),localWork,?_,?_⟩
  · obtain ⟨C,bound⟩ := wideIdleLocal_bound T B G setup swaps rate
    refine ⟨C+(idleCopies.length*extra : ℕ)+1,fun p => ?_⟩
    have pos : 0 < p.cells := by have := p.remainderSetup_le 1; omega
    have cells : (p.cells : ℝ) ≤ p.cells*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau := le_mul_of_one_le_right (Nat.cast_nonneg p.cells)
      (Real.one_le_rpow (by exact_mod_cast Nat.le_add_left 1 p.w) M8.Machine.BudgetBound.exponent_range.1.le)
    have one := (show (1 : ℝ) ≤ p.cells by exact_mod_cast pos).trans cells
    simpa only [localWork,Nat.cast_add,Nat.cast_mul,Nat.cast_one,add_mul,one_mul] using
      add_le_add (add_le_add (bound p) (mul_le_mul_of_nonneg_left cells (Nat.cast_nonneg (idleCopies.length*extra)))) one
  intro p blocks pos rows align wide D R smaller idx W M child x u S live compact ready fresh ht hs ctrl
  let price (j : Fin idleCopies.length) := 300*p.cells+((18*M.size+8*W.size+8*(p.w+1)+11*(p.w+1).size+53)+
        (cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (idx j))+
          (prime+9)*(600*p.cells)+2000001100*p.cells+3*(1192*p.cells+4)+4*T+2+4*(2*p.cells+4)+
          rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells))+4*(B-1)+1)+4*G+1+14*p.cells+19
  have charges : (∑ j,price j)+1 ≤ localWork p+∑ j,child j := by
    have pos : 0 < p.cells := by have := p.remainderSetup_le 1; omega
    have each j : price j ≤ wideIdleLocal T B G (setup j) (swaps j) (rate j) p + extra*p.cells + child j := by
      dsimp only [price,wideIdleLocal,child,extra,M,W]
      simp only [Nat.add_mul,Nat.mul_assoc]
      omega
    exact sumIdleCharges price _ child extra p.cells each
  have traverse := traverseIdleRecordsWithStock stage body fan call price S u x live (fun l r => cleanupWeight l r ≤ 2*p.cells+4) compact
  apply Exists.elim (traverse ?_)
  · intro y h
    obtain ⟨F,z,n,exec,paid,rest⟩ := h
    exact ⟨y,F,z,n,exec,fun js nd => (paid js nd).trans (Nat.add_le_add_left charges _),rest⟩
  intro j k a v A represented stock frame
  have same : arena j slot = fan (selected j) := Record.payloadBank_shared _ _
  have keepWord h := frame (chart h) (fun i => front.injective.ne (ow i h))
  have current := ctrl.restore (F := embStk parent A) (fun l _ => frame _ (fun i => front.injective.ne (oc i l)))
  obtain ⟨z,F,n,y,exec,user,paid,out,weight,read,saved⟩ := run j p blocks pos rows align wide D R smaller a (embDn id v) A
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
