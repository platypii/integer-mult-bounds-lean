module

public import IntegerMultBounds.MathlibTM2.M6.BitRecursiveBandCounters

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)
open RecursiveInterchangeLayout
noncomputable local instance : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

private structure RecursiveBandNode (height : ℕ) where
  input : CutoffNodeInput
  blocks : ℕ
  positive : input.root.Positive
  rows : 142080^(input.depth+1) ∣ input.root.rows
  label : input.root.beforeH = blocks*prime^(64*input.root.width)
  active : input.cutoff < input.node.width
  band : 49*(input.w+1) ≤ 64*input.cutoff
  stop : ∀ path : List (Fin nodeChildren5.length), path.length = height →
    (path.foldl (scheduledChild prime) input.node).width ≤ input.cutoff

private def RecursiveBandNode.ofBand (p : CutoffNodeInput) (blocks : ℕ) (positive : p.root.Positive)
    (rows : 142080^(p.depth+1) ∣ p.root.rows) (label : p.root.beforeH = blocks*prime^(64*p.root.width))
    (active : p.cutoff < p.node.width) (band : 49*(p.w+1) ≤ 64*p.cutoff) : RecursiveBandNode 11 :=
  ⟨p,blocks,positive,rows,label,active,band,by
    intro path length
    apply Nat.le_of_not_gt
    intro live
    have short := scheduledPath_length_lt prime p.node 11 p.cutoff (by rw [p.width]; omega) path live
    omega⟩

private theorem recursiveBandPackedParent {U : Type} (h : ℕ) :
    ∃ r : ℕ, ∀ {Q : ℕ}, r ≤ Q → ∀ {N : ℕ} {P : Type} {body : P → Pr P N Q prime U} {dst rate},
    RecordTreeFamily (@RecursiveBandNode.input h) body dst rate (fun _ _ _ => True) →
    ∃ (T : ℕ) (L : Type) (host : L → Pr L T Q prime U) (code : Pr L T Q prime U), ∃ src out initial, ∃ A R : ℝ,
    LoadsPackedSeed (nodeSeedWords ∘ RecursiveBandNode.input) (CutoffNodeInput.cells ∘ RecursiveBandNode.input) initial ∧
    ∀ x : RecursiveBandNode (h+1), let p := x.input
      PackedPieceHandoffWithCharge cleanupWeight p.cells (packedChildOutput (p.w+1) p.cells)
        host code src out (initial x) (cutoffTreeBudget A R p.cutoff (p.depth-p.path.length) p.node+10*p.cells.size+22) := by
  obtain ⟨r,parent⟩ := budgetedRecursiveBandParent (U := U) (Config := RecursiveBandNode (h+1))
  refine ⟨r,?_⟩
  intro Q room N P body dst rate family
  obtain ⟨D,A,R,build⟩ := parent room family
  obtain ⟨S,T,table,program,src,out,seed,load,execute⟩ := build RecursiveBandNode.input
    RecursiveBandNode.blocks RecursiveBandNode.band RecursiveBandNode.positive RecursiveBandNode.rows
    RecursiveBandNode.label (by
      intro x i j _ c node root path cut depth live
      let k := idleDirectoryIndex (i,j)
      have shrink := scheduledPath_width_le prime x.input.node [k]
      change (scheduledChild prime x.input.node k).width * 64 ≤ x.input.node.width * 42 at shrink
      rw [← node,c.width,x.input.width] at shrink
      let y : RecursiveBandNode h := ⟨c,x.blocks,root ▸ x.positive,by simpa only [root,depth] using x.rows,
        root ▸ x.label,live,by rw [cut]; have := x.band; omega,by
          intro tail length
          rw [node,cut]
          exact x.stop (k :: tail) (by simp [length])⟩
      exact ⟨y,rfl,fun _ _ => trivial⟩) RecursiveBandNode.active
  have pos (x : RecursiveBandNode (h+1)) : 0 < x.input.cells :=
    Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _)
      (Nat.mul_pos x.input.idlePositive (by decide))
  obtain ⟨host,code,port,initial,loader,run⟩ := packedChildWithPrivateCounters table program src out _ _ pos seed load

  exact ⟨_,_,host,code,_,port,initial,A,R,loader,fun x => run x _ _ (execute x)⟩

private theorem recursiveBandRecords (U : Type) (height : ℕ) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (T : ℕ) (P : Type) (body : P → Pr P T Q prime U) (dst : Fin (142081+2) ↪ Fin T) (rate : ℝ),
      RecordTreeFamily (@RecursiveBandNode.input height) body dst rate (fun _ _ _ => True) := by
  induction height with
  | zero =>
    obtain ⟨q,build⟩ := terminalPackedTree U
    refine ⟨q,?_⟩
    intro Q fits
    obtain ⟨T,P,body,dst,rate,D,pos,install⟩ := build fits
    refine ⟨T,P,body,dst,rate,D,pos,?_⟩
    intro K live record apart H
    obtain ⟨bank,host,code,placed,frame,_⟩ := install live record apart
    exact ⟨bank,host,code,placed,frame,fun _ _ x => False.elim ((x.stop [] rfl).not_gt x.active)⟩
  | succ h ih =>
    obtain ⟨q,child⟩ := ih
    obtain ⟨r,parent⟩ := recursiveBandPackedParent (U := U) h
    refine ⟨max q r,?_⟩
    intro Q room
    obtain ⟨N,P,body,dst,rate,family⟩ := child ((le_max_left ..).trans room)
    obtain ⟨_,_,host,code,_,port,_,A,R,loader,run⟩ := parent ((le_max_right ..).trans room) family
    let price (x : RecursiveBandNode (h+1)) := cutoffTreeBudget A R x.input.cutoff
      (x.input.depth-x.input.path.length) x.input.node
    have record := splitRecordChildFamily (LoadsPackedSeed.fromNodeRecord loader)
      run
    refine ⟨_,_,host,port,R,recordFamilyOfTreeBound record (max 0 A+((32+21 : ℕ) : ℝ)) R ?_⟩
    intro x p active
    have bound := cutoffRecordEntry_le p 32 (price x) A (max 0 A+((32+21 : ℕ) : ℝ)) R
      active le_rfl le_rfl
    have size : p.cells.size ≤ p.cells := Nat.size_le.mpr Nat.lt_two_pow_self
    change price x+10*p.cells.size+22 ≤ _
    omega

/-- Execute the first recursive band directly on packed input rows. Its private
seed is loadable from the twelve node headers generated by the MOVE caller. -/
theorem recursiveBandPackedRows {Config : Type} (U : Type) (input : Config → CutoffNodeInput)
    (blocks : Config → ℕ) (positive : ∀ x, (input x).root.Positive)
    (rows : ∀ x, 142080^((input x).depth+1) ∣ (input x).root.rows)
    (label : ∀ x, (input x).root.beforeH = blocks x*prime^(64*(input x).root.width))
    (active : ∀ x, (input x).cutoff < (input x).node.width)
    (band : ∀ x, 49*((input x).w+1) ≤ 64*(input x).cutoff) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (T : ℕ) (P : Type) (host : P → Pr P T Q prime U) (code : Pr P T Q prime U), ∃ src dst seed, ∃ A R : ℝ,
    LoadsPackedSeed (nodeSeedWords ∘ input) (CutoffNodeInput.cells ∘ input) seed ∧
    ∀ x, let p := input x
      PackedPieceHandoffWithCharge cleanupWeight p.cells (packedChildOutput (p.w+1) p.cells)
        host code src dst (seed x) (cutoffTreeBudget A R p.cutoff (p.depth-p.path.length) p.node+10*p.cells.size+22) := by
  obtain ⟨q,child⟩ := recursiveBandRecords U 10
  obtain ⟨r,parent⟩ := recursiveBandPackedParent (U := U) 10
  refine ⟨max q r,?_⟩
  intro Q room
  obtain ⟨_,_,_,_,_,family⟩ := child ((le_max_left ..).trans room)
  obtain ⟨T,P,host,code,src,dst,initial,A,R,loader,run⟩ := parent ((le_max_right ..).trans room) family
  let job x := RecursiveBandNode.ofBand (input x) (blocks x) (positive x) (rows x) (label x) (active x) (band x)
  refine ⟨T,P,host,code,src,dst,initial ∘ job,A,R,?_,fun x => run (job x)⟩
  obtain ⟨rate,load⟩ := loader
  refine ⟨rate,?_⟩
  intro L V H K table place source apart
  obtain ⟨program,prepare⟩ := load table place source apart
  exact ⟨program,fun x => prepare (job x)⟩

/-- A single installed machine executes all active records in the first
recursive band, including every recursive remainder call. -/
theorem recursiveBandTree (U : Type) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type) (body : P → Pr P N Q prime U) (dst : Fin (142081+2) ↪ Fin N) (rate : ℝ),
    ∀ {Config : Type} (input : Config → CutoffNodeInput) (blocks : Config → ℕ),
      (∀ x, (input x).root.Positive) → (∀ x, 142080^((input x).depth+1) ∣ (input x).root.rows) →
      (∀ x, (input x).root.beforeH = blocks x*prime^(64*(input x).root.width)) →
      (∀ x, (input x).cutoff < (input x).node.width) → (∀ x, 49*((input x).w+1) ≤ 64*(input x).cutoff) →
      RecordTreeFamily input body dst rate (fun _ _ _ => True) := by
  obtain ⟨q,build⟩ := recursiveBandRecords U 11
  refine ⟨q,?_⟩
  intro Q room
  obtain ⟨N,P,body,dst,rate,minimum,nonneg,install⟩ := build room
  refine ⟨N,P,body,dst,rate,?_⟩
  intro Config input blocks positive rows label active band
  refine ⟨minimum,nonneg,?_⟩
  intro T live record apart H
  obtain ⟨bank,host,code,placed,frame,exec⟩ := install live record apart
  refine ⟨bank,host,code,placed,frame,?_⟩
  intro D enough x p running fuel _
  let y := RecursiveBandNode.ofBand p (blocks x) (positive x) (rows x) (label x) (active x) (band x)
  exact exec D enough y running (fun _ _ => trivial)

/-- Install one entry for the whole band. Its charged execution satisfies
the selected moment estimate at the width of the actual call. -/
theorem recursiveBandExecution_closed (U : Type) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type) (body : P → Pr P N Q prime U) (dst : Fin (142081+2) ↪ Fin N)
      (D R : ℝ), ∀ {T : ℕ} (live : Fin (142080+2) ↪ Fin T) (record : Fin 34 ↪ Fin T),
      (∀ i j, 8 ≤ j.val → record j ≠ live i) →
      let H := 142082+T+N
      ∃ (bank : Fin N ↪ Fin H) (host : Empty ⊕ P → Pr (Empty ⊕ P) H Q prime U)
        (code : Pr (Empty ⊕ P) H Q prime U), (∀ f, host (.inr f) = embProg bank Sum.inr (body f)) ∧
        ChildBankFrame live bank ∧ ∀ (p : CutoffNodeInput) blocks,
        p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
        p.root.beforeH = blocks*prime^(64*p.root.width) → p.cutoff < p.node.width →
        49*(p.w+1) ≤ 64*p.cutoff → ∀ lam : ℝ, M8.Machine.BudgetBound.tau ≤ lam →
        1-Layer.SelectedMoments.bitSaving < lam →
        InstalledRecordChildExec p live record dst bank host code
          ⌊(2*D/(1-((42 : ℝ)/64)^(lam-(1-Layer.SelectedMoments.bitSaving)))*(p.node.width : ℝ)^lam+
            R*(p.node.width : ℝ)^(1-Layer.SelectedMoments.bitSaving)*
              (p.cutoff : ℝ)^(1-(1-Layer.SelectedMoments.bitSaving)))*volume prime p.node⌋₊ := by
  obtain ⟨q,build⟩ := recursiveBandRecords U 11
  refine ⟨q,?_⟩
  intro Q room
  obtain ⟨N,P,body,dst,rate,D,nonneg,install⟩ := build room
  refine ⟨N,P,body,dst,D,max 0 rate,?_⟩
  intro T live record apart H
  obtain ⟨bank,host,code,placed,frame,run⟩ := install live record apart
  refine ⟨bank,host,code,placed,frame,?_⟩
  intro p blocks positive rows label active band lam exponent gap
  let x := RecursiveBandNode.ofBand p blocks positive rows label active band
  have fits := (cutoffTreeBudget_leaf_mono D (le_max_right 0 rate) p.cutoff _ p.node).trans
    (Nat.le_floor (cutoffNodeBudget_closed p active rows D (max 0 rate) lam nonneg (le_max_left ..) exponent gap))
  intro A K place label outer entry dispatch installed data u S fan fields cut len scratch bridge vacant
  obtain ⟨z,F,t,y,exec,user,paid,result⟩ :=
    (run D le_rfl x active (fun _ _ => trivial)).2 place label outer entry dispatch installed data u S fan fields cut len scratch bridge vacant
  exact ⟨z,F,t,y,exec,user,fun js nd => (paid js nd).trans (Nat.add_le_add_left fits _),result⟩

noncomputable def recursiveBandDispatch {T Q : ℕ} {P U : Type} (cmp : Fin 10 ↪ Fin T)
    (wide band : Pr P T Q prime U) : Pr P T Q prime U :=
  (shiftedCutoffTest cmp 49 6).seq (.cond (fun z => symBit (z.scan (cmp 7))) wide band)

/-- Dispatch from the node clock and cutoff word. The test restores every
stack before entering either continuation, with a uniform charge per cell. -/
theorem dispatchRecursiveBand {T Q : ℕ} {P U : Type} (host : P → Pr P T Q prime U)
    (cmp : Fin 10 ↪ Fin T) (wide band : Pr P T Q prime U) :
    ∀ (p : CutoffNodeInput) (u : HS T Q prime U) (S : Stacks T prime),
      (S.R (cmp 0)).length = p.w → S.R (cmp 1) = binSyms p.root.width.size p.cutoff →
      (∀ j : Fin 10, 2 ≤ j.val → S.R (cmp j) = []) →
      ∀ (result : Stacks T prime → Prop) price,
      (∀ v : HS T Q prime U, v.user = u.user →
        ∃ z F n, Exec host (if 49*(p.w+1) ≤ 64*p.cutoff then band else wide) (mk v S) n (mk z F) ∧
          z.user = u.user ∧ CleanupBound S F n price ∧ result F) →
      ∃ z F n, Exec host (recursiveBandDispatch cmp wide band) (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (price+10000*p.cells) ∧ result F := by
  intro p u S clock word empty result price branch
  have inherited := directoryDigits_bound prime p.root p.path
  have width : p.node.width ≤ p.root.width := by unfold CutoffNodeInput.node; omega
  have fits := Nat.size_le_size (show p.w+1 ≤ p.root.width by rw [p.width] at width; omega)
  have cut := (p.active.trans width).trans_lt (Nat.lt_size_self p.root.width)
  obtain ⟨v,t,user,flag,cost,test⟩ := recursiveBandTest_exec host cmp _ _ _ fits cut u S clock word empty
  obtain ⟨z,F,n,run,same,paid,post⟩ := branch v user
  have select : Exec host (.cond (fun z => symBit (z.scan (cmp 7))) wide band) (mk v S) (n+1) (mk z F) := by
    by_cases outside : 64*p.cutoff < 49*(p.w+1)
    · exact Exec.cond_true (by simp [mk_var,flag,outside]) (by simpa [Nat.not_le_of_gt outside] using run)
    · exact Exec.cond_false (by simp [mk_var,flag,outside]) (by simpa [Nat.le_of_not_gt outside] using run)
  refine ⟨z,F,_,test.seq select,same,?_,post⟩
  intro js nd
  have h := paid js nd
  have setup := p.remainderSetup_le 1
  omega

/-- The test and procedure call together fit one unit of the parent-local
coefficient, since the parent volume contains 142080 packed lanes. -/
theorem recursiveDispatchFee_le (p : CutoffNodeInput) :
    10000*p.cells+2 ≤ ⌊(volume prime p.node : ℝ)*(p.node.width : ℝ)^M8.Machine.BudgetBound.tau⌋₊ := by
  have cells : 0 < p.cells := Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _)
    (Nat.mul_pos p.idlePositive (by decide))
  have small : 10000*p.cells+2 ≤ volume prime p.node := by rw [← p.cells_share]; omega
  apply small.trans
  apply Nat.le_floor
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ p.node.width by rw [p.width]; omega)) M8.Machine.BudgetBound.exponent_range.1.le)

/-- Install a single recursive entry. A wide worker may call it on any scheduled
child using the same tape bank and procedure table at every depth. -/
theorem recursiveDispatchCalls {T Q : ℕ} {P U X : Type} (cmp : Fin 10 ↪ Fin T)
    (host : P → Pr P T Q prime U) (entry : P) (wide band : Pr P T Q prime U)
    (installed : host entry = recursiveBandDispatch cmp wide band)
    (input : X → CutoffNodeInput) (ready : X → Stacks T prime → Prop)
    (result : X → Stacks T prime → Stacks T prime → Prop) (price : X → ℕ) :
    let runs := fun (code : Pr P T Q prime U) x budget => ∀ u S, ready x S →
      ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n budget ∧ result x S F
    let call := fun x => runs (.call entry) x (price x)
    let work := fun x => price x-(10000*(input x).cells+2)
    (∀ x, 10000*(input x).cells+2 ≤ price x) →
    (∀ x S, ready x S → (S.R (cmp 0)).length = (input x).w ∧
      S.R (cmp 1) = binSyms (input x).root.width.size (input x).cutoff ∧
      ∀ j : Fin 10, 2 ≤ j.val → S.R (cmp j) = []) →
    (∀ x, 49*((input x).w+1) ≤ 64*(input x).cutoff → runs band x (work x)) →
    (∀ x, 64*(input x).cutoff < 49*((input x).w+1) →
      (∀ i : Fin nodeChildren5.length, ∀ y, (input y).node = scheduledChild prime (input x).node i → call y) →
      runs wide x (work x)) →
    ∀ x, call x := by
  intro runs call work room headers base step x
  generalize eq : (input x).node.width = width
  induction width using Nat.strong_induction_on generalizing x with
  | h width ih =>
    intro u S valid
    obtain ⟨clock,word,empty⟩ := headers x S valid
    obtain ⟨z,F,n,exec,user,bill,out⟩ := dispatchRecursiveBand host cmp wide band (input x) u S
      clock word empty (result x S) (work x) (by
        intro v same
        split
        · rename_i fits
          obtain ⟨z,F,n,exec,user,bill,out⟩ := base x fits v S valid
          exact ⟨z,F,n,exec,user.trans same,bill,out⟩
        · rename_i above
          have run := step x (Nat.lt_of_not_ge above) (by
            intro i y child
            have shrink := scheduledPath_width_le prime (input x).node [i]
            change (scheduledChild prime (input x).node i).width*64 ≤ (input x).node.width*42 at shrink
            have positive : (input x).node.width = 64*((input x).w+1) := (input x).width
            exact ih (input y).node.width (by rw [child]; omega) y rfl)
          obtain ⟨z,F,n,exec,user,bill,out⟩ := run v S valid
          exact ⟨z,F,n,exec,user.trans same,bill,out⟩)
    refine ⟨z,F,n+2,Exec.call (installed ▸ exec),user,?_,out⟩
    intro js nd
    have paid := bill js nd
    dsimp only [work] at paid
    have enough := room x
    omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
