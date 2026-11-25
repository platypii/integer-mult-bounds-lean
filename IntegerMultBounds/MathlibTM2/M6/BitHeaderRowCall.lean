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
def HeaderRowRunFrom {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U) (code : Pr P T Q prime U)
    (src dst : Fin (142081+2) ↪ Fin T) (headers : Fin 12 → Fin T) (cmp : Fin 10 ↪ Fin T) (ready : Stacks T prime → Prop)
    (c : CutoffNodeInput) (price : ℕ) : Prop :=
  ∀ (x : Fin 142081 → Fin c.cells → ZMod 2) u S,
    ready S →
    ParentStageWords (fun j => src (j.castAdd 2)) src c.cells x S →
    (∀ j, S.R (headers j) = nodeSeedWords c j) →
    (S.R (cmp 0)).length = c.w → S.R (cmp 1) = binSyms c.root.width.size c.cutoff →
    (∀ j : Fin 10, 2 ≤ j.val → S.R (cmp j) = []) →
    ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧ CleanupBound S F n price ∧
      ∃ y, ParentStageWords (fun j => dst (j.castAdd 2)) dst c.cells y F ∧ packedChildOutput (c.w+1) c.cells x y

def HeaderRowRun {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U) (code : Pr P T Q prime U)
    (src dst : Fin (142081+2) ↪ Fin T) (headers : Fin 12 → Fin T) (cmp : Fin 10 ↪ Fin T) (privateTape : Fin T → Prop)
    (c : CutoffNodeInput) (price : ℕ) : Prop :=
  HeaderRowRunFrom host code src dst headers cmp
    (fun S => ∀ j, privateTape j → S.L j = [] ∧ S.R j = []) c price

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

theorem headerRowDispatchAt {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U) (entry : P)
    (src dst : Fin (142081+2) ↪ Fin T) (headers : Fin 12 → Fin T) (cmp : Fin 10 ↪ Fin T) (privateTape : Fin T → Prop)
    (wide band : Pr P T Q prime U) (installed : host entry = recursiveBandDispatch cmp wide band)
    (D R : ℝ) (room : 1 ≤ D) :
    let price := fun c : CutoffNodeInput => cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node
    let run := fun code => HeaderRowRun host code src dst headers cmp privateTape
    let work := fun p : CutoffNodeInput =>
      ⌊(D-1)*((volume prime p.node : ℝ)*(p.node.width : ℝ)^M8.Machine.BudgetBound.tau)⌋₊ +
      ∑ i : Fin nodeChildren5.length, cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1))
        (scheduledChild prime p.node i)
    ∀ p : CutoffNodeInput, p.cutoff < p.node.width →
    (49*(p.w+1) ≤ 64*p.cutoff → run band p (cutoffTreeBudget (D-1) R p.cutoff (p.depth-p.path.length) p.node)) →
    (64*p.cutoff < 49*(p.w+1) → run wide p (work p)) →
    run (.call entry) p (price p) := by
  intro price run work p active base step x u S vacant rows words clock cut free
  obtain ⟨z,F,n,exec,user,paid,out⟩ := dispatchRecursiveBand host cmp wide band p u S clock cut free
    (fun F => ∃ y, ParentStageWords (fun j => dst (j.castAdd 2)) dst p.cells y F ∧ packedChildOutput (p.w+1) p.cells x y)
    (work p) (by
      intro v same
      split
      · rename_i fits
        obtain ⟨z,F,n,h,user,bill,out⟩ := base fits x v S vacant rows words clock cut free
        refine ⟨z,F,n,h,user.trans same,fun js nd => ?_,out⟩
        apply (bill js nd).trans
        apply Nat.add_le_add_left
        dsimp only [work]
        rw [p.remainingDepth_eq active,cutoffTreeBudget,ite_eq_left active]
        exact Nat.add_le_add_left (Finset.sum_le_sum (fun i _ =>
          treeLocal_mono (sub_le_self D zero_le_one) R _ _ (scheduledChild prime p.node i))) _
      · rename_i above
        obtain ⟨z,F,n,h,user,bill,out⟩ := step (Nat.lt_of_not_ge above) x v S vacant rows words clock cut free
        exact ⟨z,F,n,h,user.trans same,bill,out⟩)
  refine ⟨z,F,n+2,Exec.call (installed ▸ exec),user,fun js nd => ?_,out⟩
  have bill := paid js nd
  have allowance := recursiveDispatch_localCharge p room
  dsimp only [work] at bill
  dsimp only [price]
  rw [p.remainingDepth_eq active,cutoffTreeBudget,ite_eq_left active]
  omega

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
  intro price valid run work base step p ok
  generalize eq : p.node.width = width
  induction width using Nat.strong_induction_on generalizing p with
  | h width ih =>
    apply headerRowDispatchAt host entry src dst headers cmp privateTape wide band installed D R room p ok.2.2.2 (base p ok)
    intro above
    apply step p ok above
    intro i c child root depth path cut live
    have shrink := scheduledPath_width_le prime p.node [i]
    change (scheduledChild prime p.node i).width*64 ≤ p.node.width*42 at shrink
    have positive := p.width
    have smaller : c.node.width < width := by rw [child]; omega
    have validChild : valid c := ⟨root ▸ ok.1,by simpa only [root,depth] using ok.2.1,root ▸ ok.2.2.1,live⟩
    have result := ih c.node.width smaller c validChild rfl
    simpa only [price,cut,depth,path,List.length_append,List.length_singleton,child] using result

end IntegerMultBounds.MathlibTM2.M6.BitNode
