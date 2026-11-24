module

public import IntegerMultBounds.MathlibTM2.M6.BitRecursiveBandSupplier
public import IntegerMultBounds.MathlibTM2.M6.BitNodeSeedWords

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

/-- Reserve one unit of the local coefficient for dispatch, including integer rounding. -/
theorem recursiveDispatch_localCharge (p : CutoffNodeInput) {D : ℝ} (room : 1 ≤ D) :
    let scale := (volume prime p.node : ℝ)*(p.node.width : ℝ)^M8.Machine.BudgetBound.tau
    ⌊(D-1)*scale⌋₊+(10000*p.cells+2) ≤ ⌊D*scale⌋₊ := by
  intro scale
  have pos : 0 ≤ scale := by dsimp [scale]; positivity
  have fee : (10000*p.cells+2 : ℕ) ≤ ⌊scale⌋₊ := recursiveDispatchFee_le p
  apply Nat.le_floor
  rw [Nat.cast_add]
  have paid := (Nat.cast_le (α := ℝ)).mpr fee
  linarith [paid.trans (Nat.floor_le pos), Nat.floor_le (mul_nonneg (sub_nonneg.mpr room) pos)]

/-- Recursive entry on the rows and header words materialized by a scheduled MOVE. -/
def HeaderRowRun {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U) (code : Pr P T Q prime U)
    (src dst : Fin (142081+2) ↪ Fin T) (headers : Fin 12 → Fin T) (cmp : Fin 10 ↪ Fin T) (privateTape : Fin T → Prop)
    (c : CutoffNodeInput) (price : ℕ) : Prop :=
  ∀ (x : Fin 142081 → Fin c.cells → ZMod 2) u S,
    (∀ j, privateTape j → S.L j = [] ∧ S.R j = []) →
    ParentStageWords (fun j => src (j.castAdd 2)) src c.cells x S →
    (∀ j, S.R (headers j) = nodeSeedWords c j) →
    (S.R (cmp 0)).length = c.w → S.R (cmp 1) = binSyms c.root.width.size c.cutoff →
    (∀ j : Fin 10, 2 ≤ j.val → S.R (cmp j) = []) →
    ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧ CleanupBound S F n price ∧
      ∃ y, ParentStageWords (fun j => dst (j.castAdd 2)) dst c.cells y F ∧ packedChildOutput (c.w+1) c.cells x y

/-- The recursive hypothesis at one scheduled child, priced in its parent's directory. -/
def ScheduledChildCall [M8.Machine.Net] (run : CutoffNodeInput → ℕ → Prop) (D R : ℝ)
    (p : CutoffNodeInput) (i : Fin nodeChildren5.length) : Prop :=
  ∀ c : CutoffNodeInput, c.node = scheduledChild prime p.node i → c.root = p.root → c.depth = p.depth →
    c.path = p.path++[i] → c.cutoff = p.cutoff → c.cutoff < c.node.width →
    run c (cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node i))

/-- A wide worker on the installed host closes recursion by supplying its parent-local work
and the scheduled budgets of the calls it makes. -/
def RecursiveRowClosure [M8.Machine.Net] (call wide : CutoffNodeInput → ℕ → Prop)
    (blocks : ℕ) (D R : ℝ) : Prop :=
  let valid := fun p : CutoffNodeInput => p.root.Positive ∧ 142080^(p.depth+1) ∣ p.root.rows ∧
    p.root.beforeH = blocks*prime^(64*p.root.width) ∧ p.cutoff < p.node.width
  (∀ p : CutoffNodeInput, valid p → 64*p.cutoff < 49*(p.w+1) →
    (∀ i, ScheduledChildCall call D R p i) →
    wide p (⌊(D-1)*((volume prime p.node : ℝ)*(p.node.width : ℝ)^M8.Machine.BudgetBound.tau)⌋₊ +
      ∑ i : Fin nodeChildren5.length, cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1))
        (scheduledChild prime p.node i))) →
  ∀ p, valid p → call p (cutoffTreeBudget D R p.cutoff (p.depth-p.path.length) p.node)

abbrev HeaderRowClosure {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U) (entry : P)
    (wide : Pr P T Q prime U) (src dst : Fin (142081+2) ↪ Fin T) (headers : Fin 12 → Fin T)
    (cmp : Fin 10 ↪ Fin T) (privateTape : Fin T → Prop) (blocks : ℕ) (D R : ℝ) : Prop :=
  let run := fun code => HeaderRowRun host code src dst headers cmp privateTape
  RecursiveRowClosure (run (.call entry)) (run wide) blocks D R

theorem headerRowDispatch {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U) (entry : P)
    (src dst : Fin (142081+2) ↪ Fin T) (headers : Fin 12 → Fin T) (cmp : Fin 10 ↪ Fin T) (privateTape : Fin T → Prop)
    (wide band : Pr P T Q prime U) (installed : host entry = recursiveBandDispatch cmp wide band)
    (D R : ℝ) (room : 1 ≤ D) (blocks : ℕ) :
    let price := fun c : CutoffNodeInput => cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node
    let valid := fun c : CutoffNodeInput => c.root.Positive ∧ 142080^(c.depth+1) ∣ c.root.rows ∧
      c.root.beforeH = blocks*prime^(64*c.root.width) ∧ c.cutoff < c.node.width
    let run := fun code => HeaderRowRun host code src dst headers cmp privateTape
    let work := fun p : CutoffNodeInput =>
      ⌊(D-1)*((volume prime p.node : ℝ)*(p.node.width : ℝ)^M8.Machine.BudgetBound.tau)⌋₊ +
      ∑ i : Fin nodeChildren5.length, cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1))
        (scheduledChild prime p.node i)
    (∀ c : CutoffNodeInput, valid c → 49*(c.w+1) ≤ 64*c.cutoff →
      run band c (cutoffTreeBudget (D-1) R c.cutoff (c.depth-c.path.length) c.node)) →
    (∀ p : CutoffNodeInput, valid p → 64*p.cutoff < 49*(p.w+1) →
      (∀ i, ScheduledChildCall (run (.call entry)) D R p i) →
      run wide p (work p)) →
    ∀ c, valid c → run (.call entry) c (price c) := by
  intro price valid run work base step
  have budget (p : CutoffNodeInput) (ok : valid p) : work p+(10000*p.cells+2) ≤ price p := by
    let : M8.Machine.Net := BinaryRadixEqualShared.supplierNet
    have charge := recursiveDispatch_localCharge p room
    dsimp only [price,work]
    rw [p.remainingDepth_eq ok.2.2.2,cutoffTreeBudget,ite_eq_left ok.2.2.2]
    omega
  have extend {code} {p : CutoffNodeInput} (ok : valid p) (exec : run code p (work p)) :
      run code p (price p-(10000*p.cells+2)) := by
    intro x u S vacant rows words clock cut free
    obtain ⟨z,F,n,h,same,paid,out⟩ := exec x u S vacant rows words clock cut free
    refine ⟨z,F,n,h,same,?_,out⟩
    intro js nd
    exact (paid js nd).trans (Nat.add_le_add_left (Nat.le_sub_of_add_le (budget p ok)) _)
  let Job := Σ c : {p : CutoffNodeInput // valid p}, Fin 142081 → Fin c.val.cells → ZMod 2
  let ready := fun (a : Job) (S : Stacks T prime) =>
    (∀ j, privateTape j → S.L j = [] ∧ S.R j = []) ∧
    ParentStageWords (fun j => src (j.castAdd 2)) src a.1.val.cells a.2 S ∧
    (∀ j, S.R (headers j) = nodeSeedWords a.1 j) ∧
    (S.R (cmp 0)).length = a.1.val.w ∧ S.R (cmp 1) = binSyms a.1.val.root.width.size a.1.val.cutoff ∧
    ∀ j : Fin 10, 2 ≤ j.val → S.R (cmp j) = []
  let result := fun (a : Job) (_ F : Stacks T prime) => ∃ y,
    ParentStageWords (fun j => dst (j.castAdd 2)) dst a.1.val.cells y F ∧ packedChildOutput (a.1.val.w+1) a.1.val.cells a.2 y
  have dispatch := recursiveDispatchCalls cmp host entry wide band installed (fun a : Job => a.1.val)
    ready result (fun a => price a.1) (fun a => (Nat.le_add_left ..).trans (budget a.1 a.1.property)) (fun _ _ valid => valid.2.2.2)
    (by
      rintro a fits u S ⟨vacant,rows,words,clock,cut,free⟩
      apply extend a.1.property _ a.2 u S vacant rows words clock cut free
      intro x v E fresh input directory width cutoff empty
      obtain ⟨z,F,n,exec,user,paid,out⟩ := base a.1 a.1.property fits x v E fresh input directory width cutoff empty
      refine ⟨z,F,n,exec,user,?_,out⟩
      intro js nd
      apply (paid js nd).trans
      apply Nat.add_le_add_left
      dsimp only [work]
      rw [a.1.val.remainingDepth_eq a.1.property.2.2.2,cutoffTreeBudget,ite_eq_left a.1.property.2.2.2]
      exact Nat.add_le_add_left (Finset.sum_le_sum (fun i _ =>
        treeLocal_mono (sub_le_self D zero_le_one) R _ _ (scheduledChild prime a.1.val.node i))) _)
    (by
      rintro a above children u S ⟨vacant,rows,words,clock,cut,free⟩
      apply extend a.1.property (step a.1 a.1.property above _) a.2 u S vacant rows words clock cut free
      intro i c child root depth path cut live x v S fresh input directory width cutoff empty
      have parent := a.1.property
      have ok : valid c := ⟨root ▸ parent.1,by simpa only [root,depth] using parent.2.1,
        root ▸ parent.2.2.1,live⟩
      have h := children i ⟨⟨c,ok⟩,x⟩ child v S ⟨fresh,input,directory,width,cutoff,empty⟩
      have cost : price c = cutoffTreeBudget D R a.1.val.cutoff (a.1.val.depth-(a.1.val.path.length+1))
          (scheduledChild prime a.1.val.node i) := by simp [price,cut,depth,path,child]
      simpa only [← cost] using h)
  intro c ok x u S vacant rows words clock cut free
  exact dispatch ⟨⟨c,ok⟩,x⟩ u S ⟨vacant,rows,words,clock,cut,free⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
