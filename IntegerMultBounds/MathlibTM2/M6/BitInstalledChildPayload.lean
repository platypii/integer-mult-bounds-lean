module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledMoveSequence

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

/-- An installed child can be called from any record permutation. It returns the
transposed payload and preserves the parent controls and empty private workspace. -/
theorem RestoredChildPrograms.payload {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    (sourceOff : source ∉ parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (program : Fin nodeChildren5.length → Pr (Option (P ⊕ K)) ((T+N)+10) Q prime U)
    (run : RestoredChildPrograms blocks registers directory counters split source temp buffer D R dst host program)
    (index : Fin nodeChildren5.length) (p : CutoffNodeInput) {eligible} (op : BandMoveAt p eligible)
    (atIndex : op.index = index) (pos : p.root.Positive) (rows : 142080^(p.depth+1) ∣ p.root.rows)
    (label : p.root.beforeH = blocks*prime^(64*p.root.width)) :
    let caller := Fin.castAddEmb N (n := T)
    let regs := registers.trans caller
    let fields := caller ∘ directory
    let count := counters.trans caller
    let bank := split.trans caller
    let payload := caller source
    let tmp := caller temp
    let buf := caller buffer
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    let place := Fin.castAddEmb 10 (n := T+N)
    let H := (T+N)+10
    (∀ j, payload ≠ bank j) → (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
    (4096*p.cutoff < 49*(nodeChildren5[index.val]*(p.w+1)) →
      ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
        dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
        D R p index) →
      let valid := fun S : Stacks H prime =>
        MoveControls p r fields cut count tmp buf (embStk place S) ∧
        (∀ j, S.L (place (bank j)) = [] ∧ S.R (place (bank j)) = []) ∧
        (∀ j : Fin N, S.L (place (j.natAdd T)) = [] ∧ S.R (place (j.natAdd T)) = []) ∧
        ∀ j : Fin 10, S.L (j.natAdd (T+N)) = [] ∧ S.R (j.natAdd (T+N)) = []
      let price := cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node index)+
        2000001100*p.cells+4*(N+intervalSplitTapes+1)+2
      (∀ {S F : Stacks H prime}, (∀ j, j ≠ place payload → S.L j = F.L j ∧ S.R j = F.R j) → valid S → valid F) ∧
      ∀ x u S, RecordPayload (place payload) (fun _ => blank) 0 x S → valid S →
        ∃ z F n, Exec (fun j => embProg place id (host j)) (program index) (mk u S) n (mk z F) ∧ z.user = u.user ∧
          CleanupBound S F n (price+3*cleanupWeight (S.L (place payload)) (S.R (place payload))) ∧
          RecordPayload (place payload) (fun _ => blank) 0 (op.apply x) F ∧ valid F := by
  intro caller regs fields count bank payload tmp buf r cut place H payloadBank off recurse valid price
  let reset := parentMoveReset r fields cut count tmp buf
  have resetMap : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory
      (registers 38) counters temp buffer).map caller = reset := by
    simp only [reset,parentMoveReset,parentMoveScratch,List.map_append,List.map_ofFn,List.map_cons,List.map_nil]
    rfl
  have miss (j) (h : j ∈ reset) : j ≠ payload := by
    rintro rfl
    rw [← resetMap] at h
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp h
    exact sourceOff (caller.injective eq ▸ hk)
  have separate {a b : ℕ} (i : Fin a) (j : Fin b) : j.natAdd a ≠ i.castAdd b := by
    intro eq
    have h := congrArg Fin.val eq
    change a+j.val = i.val at h
    omega
  have transfer {S F : Stacks H prime} (same : ∀ j, j ≠ place payload → S.L j = F.L j ∧ S.R j = F.R j)
      (h : valid S) : valid F := by
    refine ⟨h.1.restore (fun j hj => ?_),?_,?_,?_⟩
    · obtain ⟨l,r⟩ := same _ (place.injective.ne (miss _ hj))
      exact ⟨l.symm,r.symm⟩
    · intro j
      obtain ⟨l,r⟩ := same _ (place.injective.ne (payloadBank j).symm)
      exact ⟨l.symm.trans (h.2.1 j).1,r.symm.trans (h.2.1 j).2⟩
    · intro j
      obtain ⟨l,r⟩ := same _ (place.injective.ne (separate source j))
      exact ⟨l.symm.trans (h.2.2.1 j).1,r.symm.trans (h.2.2.1 j).2⟩
    · intro j
      obtain ⟨l,r⟩ := same _ (separate payload j)
      exact ⟨l.symm.trans (h.2.2.2 j).1,r.symm.trans (h.2.2.2 j).2⟩
  refine ⟨transfer,?_⟩
  intro x u S data h
  obtain ⟨z,F,n,exec,user,cost,out,_,ctrl,bankFree,suffix,archive⟩ := run op.index p op.child op.node pos rows label
    op.root op.depth op.path op.cutoff op.active (fun above => by
      rw [atIndex] at above
      have child := recurse above op.child (atIndex ▸ op.node) op.root op.depth (atIndex ▸ op.path) op.cutoff op.active
      simpa only [op.depth,op.path,op.cutoff,op.node,atIndex,List.length_append,List.length_singleton] using child) x u S h.1 h.2.2.2 data (fun k => (h.2.1 k).1)
    (fun k => (h.2.1 k).2) off h.2.2.1
  rw [atIndex] at exec cost
  refine ⟨z,F,n,exec,user,?_,op.castOutput _ _ _ out,ctrl,bankFree,suffix,archive⟩
  intro js nd
  apply (cost js nd).trans
  apply Nat.add_le_add_left
  have arithmetic (tree cells stock tapes : ℕ) :
      tree+2000000000*cells+3*stock+4*tapes+2+1100*cells ≤
      tree+2000001100*cells+4*tapes+2+3*stock := by omega
  dsimp only [price,embStk,Function.comp_apply,place,payload,caller]
  exact arithmetic (cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node index)) p.cells (cleanupWeight (S.L (place payload)) (S.R (place payload))) (N+intervalSplitTapes+1)

end IntegerMultBounds.MathlibTM2.M6.BitNode
