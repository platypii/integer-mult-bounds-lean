module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledRestoredMove

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

/-- The recursive hypothesis at one scheduled child, priced in its parent's directory. -/
def ScheduledChildCall [M8.Machine.Net] (run : CutoffNodeInput → ℕ → Prop) (D R : ℝ)
    (p : CutoffNodeInput) (i : Fin nodeChildren5.length) : Prop :=
  ∀ c : CutoffNodeInput, c.node = scheduledChild prime p.node i → c.root = p.root → c.depth = p.depth →
    c.path = p.path++[i] → c.cutoff = p.cutoff → c.cutoff < c.node.width →
    run c (cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node i))

def childInFirstBand (p : CutoffNodeInput) (i : Fin nodeChildren5.length) : Prop :=
  49*(nodeChildren5[i.val]*(p.w+1)) ≤ 4096*p.cutoff

/-- A live MOVE occurrence with the evidence required by its caller. -/
structure BandMoveAt (p : CutoffNodeInput) (eligible : Fin nodeChildren5.length → Prop := childInFirstBand p) where
  index : Fin nodeChildren5.length
  child : CutoffNodeInput
  node : child.node = scheduledChild prime p.node index
  root : child.root = p.root
  depth : child.depth = p.depth
  path : child.path = p.path++[index]
  cutoff : child.cutoff = p.cutoff
  active : child.cutoff < child.node.width
  band : eligible index

namespace BandMoveAt
/-- A live child at a scheduled index supplies its own cutoff descriptor. -/
theorem atIndex (p : CutoffNodeInput) (blocks : ℕ) (positive : p.root.Positive)
    (rows : 142080^(p.depth+1) ∣ p.root.rows)
    (label : p.root.beforeH = blocks*prime^(64*p.root.width)) (i : Fin nodeChildren5.length)
    (active : p.cutoff < (scheduledChild prime p.node i).width)
    {eligible : Fin nodeChildren5.length → Prop}
    (band : eligible i) :
    ∃ op : BandMoveAt p eligible, op.index = i := by
  have next : (p.path++[i]).foldl (scheduledChild prime) p.root = scheduledChild prime p.node i := by
    simp [CutoffNodeInput.node,List.foldl_append]
  obtain ⟨c,root,path,depth,_,cutoff⟩ := activeCutoffNodeInput p.root p.depth p.b p.cutoff blocks
    positive p.levels p.base p.rootWidth rows label p.stop _ (next ▸ active)
  have node : c.node = scheduledChild prime p.node i := by
    simpa only [CutoffNodeInput.node,root,path] using next
  exact ⟨⟨i,c,node,root,depth,path,cutoff,by simpa only [node,cutoff] using active,band⟩,rfl⟩

-- The index-only phaseRange (19156798) is subsumed by phaseBandMoves, which retains the owner edge.

/-- After a MOVE segment, exactly the budgets of the other positions remain
available for COPY, idle, and subsequent MOVE segments. -/
theorem childBudgetRemaining {p} (steps : List (BandMoveAt p)) (unique : (steps.map index).Nodup)
    (childCost : Fin nodeChildren5.length → ℕ) :
    ((steps.map index).map childCost).sum +
      (∑ i ∈ Finset.univ \ (steps.map index).toFinset, childCost i) = ∑ i, childCost i := by
  rw [← List.sum_toFinset _ unique,Nat.add_comm]
  exact Finset.sum_sdiff (Finset.subset_univ _)

noncomputable abbrev record {p eligible} (op : BandMoveAt p eligible) :=
  packedDescriptor op.child.node.width (CopyChildLayout.spectators op.child.node)

theorem mass {p eligible} (op : BandMoveAt p eligible) : volume prime op.record = p.cells := by
  rw [← scheduledChildVolume p op.index,← op.node]
  simp only [record,volume,packedDescriptor,CopyChildLayout.spectators]
  ring

noncomputable def apply {p eligible} (op : BandMoveAt p eligible) (x : Fin p.cells → ZMod 2) (i : Fin p.cells) :=
  Shared50RecursiveNodeRows.transpose (one_dvd op.record.rows) (fun j => x (j.cast op.mass)) (i.cast op.mass.symm)

theorem castOutput {p T eligible} (op : BandMoveAt p eligible) (x : Fin p.cells → ZMod 2) (port : Fin T) (S : Stacks T prime)
    (out : RecordPayload port (fun _ => blank) 0
      (Shared50RecursiveNodeRows.transpose (one_dvd op.record.rows) (fun j => x (j.cast op.mass))) S) :
    RecordPayload port (fun _ => blank) 0 (op.apply x) S := by
  have castWord {a b : ℕ} (eq : a = b) (f : Fin a → ZMod 2) :
      List.ofFn (fun i : Fin b => f (i.cast eq.symm)) = List.ofFn f := by subst b; rfl
  have eq : List.ofFn (op.apply x) = _ := castWord op.mass (Shared50RecursiveNodeRows.transpose (one_dvd op.record.rows) (fun j => x (j.cast op.mass)))
  unfold RecordPayload at *
  rw [eq]
  exact out

end BandMoveAt

theorem installedMoveSequence {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    (unique : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer).Nodup)
    (sourceOff : source ∉ parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type) (D R : ℝ),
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
    let reset := parentMoveReset r fields cut count tmp buf
    let place := Fin.castAddEmb 10 (n := T+N)
    let Label := Option (P ⊕ K)
    let Prog := Pr Label (T+N) Q prime U
    (∀ j k, fields j ≠ r k) → (∀ k, count 2 ≠ regs k) → (∀ j, fields j ≠ count 2) →
    (∀ j k, bank j ≠ regs k) → (∀ j, bank j ≠ count 2) →
    (∀ j, bank j ≠ tmp) → (∀ j, bank j ≠ buf) → tmp ≠ buf →
    (∀ k, tmp ≠ regs k ∧ buf ≠ regs k) → tmp ≠ count 2 → buf ≠ count 2 →
    (∀ j, payload ≠ bank j) → payload ≠ count 2 → (∀ k, payload ≠ regs k) →
    [payload,tmp,count 0].Nodup → [payload,tmp,bank (Fin.succ 0)].Nodup →
    (let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) →
    ∀ (wide : Prog) (workers : K → Prog), ∃ (dst : Fin (142081+2) ↪ Fin (T+N)) (host : Label → Prog) (code : Fin nodeChildren5.length → Pr Label ((T+N)+10) Q prime U),
    (∀ k, host (some (.inr k)) = workers k) ∧ ∀ (p : CutoffNodeInput),
      p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      ∀ eligible : Fin nodeChildren5.length → Prop,
      (∀ i, eligible i → 4096*p.cutoff < 49*(nodeChildren5[i.val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
          D R p i) →
      ∀ (steps : List (BandMoveAt p eligible)) stock, 1192*p.cells+4 ≤ stock →
      ∀ x : Fin p.cells → ZMod 2, ∀ u (S : Stacks ((T+N)+10) prime),
      let B := embStk place S
      MoveControls p r fields cut count tmp buf B →
      RecordPayload (place payload) (fun _ => blank) 0 x S →
      cleanupWeight (B.L payload) (B.R payload) ≤ stock →
      (∀ j, B.L (bank j) = [] ∧ B.R (bank j) = []) →
      (∀ j : Fin N, B.L (j.natAdd T) = [] ∧ B.R (j.natAdd T) = []) →
      (∀ j : Fin 10, S.L (j.natAdd (T+N)) = [] ∧ S.R (j.natAdd (T+N)) = []) →
      ∃ z G n, Exec (fun j => embProg place id (host j))
        (steps.foldr (fun op tail => (code op.index).seq tail) (.act .done)) (mk u S) n (mk z G) ∧
        z.user = u.user ∧
        CleanupBound S G n (((steps.map BandMoveAt.index).map (fun i => cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1))
          (scheduledChild prime p.node i))).sum+steps.length*(2000001100*p.cells+3*stock+4*(N+intervalSplitTapes+1)+2)+1) ∧
        RecordPayload (place payload) (fun _ => blank) 0 (steps.foldl (fun y op => op.apply y) x) G ∧
        MoveControls p r fields cut count tmp buf (embStk place G) ∧
        cleanupWeight (G.L (place payload)) (G.R (place payload)) ≤ stock ∧
        (∀ j, G.L (place (bank j)) = [] ∧ G.R (place (bank j)) = []) ∧
        (∀ j : Fin N, G.L (place (j.natAdd T)) = [] ∧ G.R (place (j.natAdd T)) = []) ∧
        ∀ j : Fin 10, G.L (j.natAdd (T+N)) = [] ∧ G.R (j.natAdd (T+N)) = [] := by
  obtain ⟨q,build⟩ := installedRestoredMove (U := U) (K := K) blocks registers directory counters split source temp buffer unique sourceOff
  refine ⟨q,?_⟩
  intro Q room
  obtain ⟨N,P,D,R,install⟩ := build room
  refine ⟨N,P,D,R,?_⟩
  intro caller regs fields count bank payload tmp buf r cut reset place Label Prog fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity wide workers
  obtain ⟨dst,host,code,labels,run⟩ := install fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity wide workers
  refine ⟨dst,host,code,labels,?_⟩
  intro p pos rows label off eligible children steps stock fits
  induction steps with
  | nil =>
    intro x u S B controls data weight empty free archive
    refine ⟨u,S,1,Exec.act _ _,rfl,?_,data,controls,weight,empty,free,archive⟩
    intro js _
    simp [Nat.add_comm]
  | cons op steps ih =>
    intro x u S B controls data weight empty free archive
    obtain ⟨v,F,n,exec,user,bill,out,size,ready,clean,suffix,last⟩ := run op.index p op.child op.node pos rows label op.root op.depth op.path op.cutoff op.active (fun above => by
      simpa only [op.cutoff,op.depth,op.path,List.length_append,List.length_singleton,op.node] using
        children op.index op.band above op.child op.node op.root op.depth op.path op.cutoff op.active) x u S controls archive data (fun j => (empty j).1) (fun j => (empty j).2) off free
    have next : RecordPayload (place payload) (fun _ => blank) 0 (op.apply x) F := by
      exact op.castOutput x _ _ out
    obtain ⟨z,G,m,tail,same,cost,result⟩ := ih (op.apply x) v F ready next (size.trans fits) clean suffix last
    refine ⟨z,G,_,exec.seq tail,same.trans user,?_,result⟩
    intro js nd
    apply ((bill.seq cost) js nd).trans
    apply Nat.add_le_add_left
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.succ_mul steps.length]
    dsimp only [B,place,payload,caller] at weight ⊢
    omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
