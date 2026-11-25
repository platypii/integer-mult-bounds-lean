module

public import IntegerMultBounds.MathlibTM2.M6.BitInvocationTapeLayout

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

private theorem ScalarWindowReturn.restart {T V fan work data growth} {S F : Stacks T prime}
    (done : ScalarWindowReturn (V := V) fan work data growth S F) : ScalarWindowReturn fan [] data 0 F F :=
  ⟨done.fanData,done.words,fun _ => by simp,by simp,fun _ _ _ => ⟨rfl,rfl⟩⟩

/-- A list of window prices separates into the exact child sum and one
volume charge, even when the row-swap counts differ between windows. -/
private theorem windowPriceSum {n : ℕ} (child localRate swaps : Fin n → ℕ) (tariff volume : ℕ) :
    (List.ofFn (fun i => child i+(localRate i+swaps i*tariff)*volume)).sum ≤
      (List.ofFn child).sum+(List.ofFn (fun i => localRate i+swaps i)).sum*((1+tariff)*volume) := by
  rw [List.sum_ofFn,List.sum_ofFn,List.sum_ofFn,Finset.sum_mul,Finset.sum_add_distrib]
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro j _
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

/-- The invocation pays for one child at every COPY and MOVE directory
position. Its remaining cost has a coefficient fixed before the node input. -/
theorem invocationPrices_bound {T : ℕ} (stage : Fin 9) (phase : StageRun)
    (work : ∀ b, Fin (selectedPhaseSchedule b).1.length → List (Fin T)) (core : CopyIndex → List (Fin T))
    (basis scalar : ∀ b, Fin (selectedPhaseSchedule b).1.length → ℕ) (copyBasis : CopyIndex → ℕ)
    (setup : NodeIntervalSite → ℕ → ℕ) (swaps : NodeIntervalSite → ℕ) (rate : ℕ) :
    let growth := fun b => (List.ofFn (scalar b)).sum
    let next := rate+growth false
    ∃ C : ℕ, ∀ (p : CutoffNodeInput) (D R : ℝ),
    let child := fun j => cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1))
      (scheduledChild prime p.node ((basisOccurrence j).child stage phase))
    let fee := fun n => 178*n*p.cells+n*(8*(binSyms (A := prime) p.root.width.size p.cutoff).length+6)+2
    let mBill := fun b limit => fee (selectedPhaseSchedule b).1.length+
      ((List.ofFn (installedMoveWindowPrice stage phase b (work b) (basis b) (scalar b) setup swaps limit p D R)).sum+1)
    let cBill := fee Copy.lifecycles.length+
      ((List.ofFn (installedCopyWindowPrice stage phase core copyBasis setup swaps next p D R)).sum+1)
    mBill false next+(cBill+mBill true (next+growth true)) ≤
      (List.ofFn (fun j : CopyIndex => child (.inl j))).sum+(List.ofFn (fun j : MoveIndex => child (.inr j))).sum+
      C*((1+swapVolumeRate p.w)*p.cells) := by
  intro growth next
  let site := fun j => (Sum.inl (stage,phase,j) : NodeIntervalSite)
  let move (b : Bool) j := site (.inr (selectedPhaseIndex b j))
  let limit (b : Bool) := if b then next+growth true else next
  let localMove b j := setup (move b j) (limit b+scalar b j+(basis b j+78))+basis b j+390+
    3*(limit b+scalar b j)+scalar b j+142081*(limit b+33)+(work b j).length*limit b+2
  let loadRate := 13*(75*142088+6)
  let localCopy (j : CopyIndex) := setup (site (.inl j)) (next+loadRate+(copyBasis j+78))+
    copyBasis j+390+3*(next+loadRate)+13*(76*(Copy.lifecycles[j.val].targets.length+2)*142088+12)+
    142081*(next+33)+(core j).length*next+46
  let headerRate n := 178*n+n*(8*142+6)+3
  let mRate b := headerRate (selectedPhaseSchedule b).1.length+
    (List.ofFn (fun j => localMove b j+swaps (move b j))).sum
  let cRate := headerRate Copy.lifecycles.length+(List.ofFn (fun j => localCopy j+swaps (site (.inl j)))).sum
  refine ⟨mRate false+cRate+mRate true,?_⟩
  intro p D R child fee mBill cBill
  let scale := (1+swapVolumeRate p.w)*p.cells
  have room := p.remainderSetup_le 1
  have positive : 0 < p.cells := by omega
  have vol : p.cells ≤ scale := Nat.le_mul_of_pos_left _ (by omega)
  have header n : fee n+1 ≤ headerRate n*scale := by
    have digits : p.root.width.size ≤ 142*p.cells := by omega
    have overhead : 8*p.root.width.size+6 ≤ (8*142+6)*p.cells := by omega
    have h := Nat.mul_le_mul_left n overhead
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ vol)
    simp only [fee,headerRate,length_binSyms,Nat.add_mul,Nat.mul_assoc] at h ⊢
    omega
  have combine {a b c d e : ℕ} (h₁ : a+1 ≤ b) (h₂ : c ≤ d+e) :
      a+(c+1) ≤ d+(b+e) := by omega
  have moveBound b : mBill b (limit b) ≤ (List.ofFn (fun j => child (.inr (selectedPhaseIndex b j)))).sum+mRate b*scale := by
    have h := windowPriceSum (fun j => child (.inr (selectedPhaseIndex b j))) (localMove b)
      (fun j => swaps (move b j)) (swapVolumeRate p.w) p.cells
    have prices : installedMoveWindowPrice stage phase b (work b) (basis b) (scalar b) setup swaps (limit b) p D R =
        fun j => child (.inr (selectedPhaseIndex b j))+(localMove b j+swaps (move b j)*swapVolumeRate p.w)*p.cells := by
      funext j
      dsimp only [installedMoveWindowPrice,localMove,child,move,site]
      ac_rfl
    simp only [mBill,prices,mRate]
    rw [Nat.add_mul (headerRate _) _ scale]
    exact combine (header _) h
  have copyBound : cBill ≤ (List.ofFn (fun j : CopyIndex => child (.inl j))).sum+cRate*scale := by
    have h := windowPriceSum (fun j : CopyIndex => child (.inl j)) localCopy
      (fun j => swaps (site (.inl j))) (swapVolumeRate p.w) p.cells
    have prices : installedCopyWindowPrice stage phase core copyBasis setup swaps next p D R =
        fun j => child (.inl j)+(localCopy j+swaps (site (.inl j))*swapVolumeRate p.w)*p.cells := by
      funext j
      dsimp only [installedCopyWindowPrice,localCopy,child,site,loadRate]
      ac_rfl
    simp only [cBill,prices,cRate]
    rw [Nat.add_mul (headerRate _) _ scale]
    exact combine (header _) h
  have partition := selectedMovePrice_sum (fun j => child (.inr j))
  have before := moveBound false
  have after := moveBound true
  change mBill false next ≤ _ at before
  change mBill true (next+growth true) ≤ _ at after
  change _ ≤ _+_*scale
  rw [Nat.add_mul,Nat.add_mul]
  omega

/-- The per-directory sums in an invocation are the contiguous portion of
the node child list that is billed by the stage sweep. -/
theorem invocationDirectoryBill (stage : Fin 9) (phase : StageRun) (time : ℕ → ℕ) :
    let price := fun j => time ((basisOccurrence j).child stage phase).val
    (List.ofFn (fun j : CopyIndex => price (.inl j))).sum+(List.ofFn (fun j : MoveIndex => price (.inr j))).sum =
      ((List.range' (stageChildStart stage+runChildStart phase) Geometry.Moves.localPaid.length).map time).sum := by
  intro price
  rw [← selectedMovePrice_sum (fun j => price (.inr j))]
  rw [Nat.add_left_comm]
  exact compactInvocation_bill stage phase time

/-- Run the installed MOVE, COPY and MOVE programs at their actual entry rates.
All source words and blank inputs are required only at invocation entry. -/
theorem runInvocationPhases {P U : Type} {T Q : ℕ} (stage : Fin 9) (phase : StageRun)
    (intervals : NodeIntervalSite → Pr P T Q prime U) (entry : P)
    (ports : NodeIntervalSite → Fin (rowSwapBlock.tapes+35) ↪ Fin T)
    (base : NodeIntervalSite → Fin rowT ↪ Fin T) (fixed : Fin rowT ↪ Fin T)
    (out : NodeIntervalSite → Fin (142081+2) ↪ Fin T) (returned fan : Fin (142081+2) ↪ Fin T)
    (aux : Fin 2 ↪ Fin T) (slots : List (Fin T)) (source : Fin 6 ↪ Fin T) (cut : Fin T) :
    let J := fun b => Fin (selectedPhaseSchedule b).1.length
    let site := fun j => (Sum.inl (stage,phase,j) : NodeIntervalSite)
    ∀ (work : ∀ b, J b → List (Fin T)) (core copyWork : CopyIndex → List (Fin T))
      (basis scalar : ∀ b, J b → ℕ) (copyBasis : CopyIndex → ℕ) (ctr : CopyIndex → Fin 2 ↪ Fin T)
      (header : Fin 3 → PhaseHeaderDestinations fan) (move : Bool → Pr P T Q prime U) (copy : Pr P T Q prime U),
    let blank := fun h => (header h).Blank
    let before := (List.finRange _).flatMap (work false)
    let mid := (List.finRange _).flatMap copyWork
    let after := (List.finRange _).flatMap (work true)
    let outside := fun (past : List (Fin T)) k => k ∉ Set.range fan ∧ k ∉ past
    (∀ b, InstalledScalarPhaseExecution stage phase b intervals entry ports base fixed out returned fan aux slots source cut
      (work b) (basis b) (scalar b) (blank (if b then 2 else 0)) (move b)) →
    CopyPhaseExecution stage phase intervals entry ports base fixed out returned fan aux slots source cut ctr core copyWork
      copyBasis (blank 1) copy →
    ∀ {L : ℕ} (bank : Fin L ↪ Fin T),
    let copyCore := (List.finRange Copy.lifecycles.length).flatMap core
    (∀ j, copyWork j = core j++(List.finRange 2).map (ctr j)) →
    before.Disjoint copyCore → (before++copyCore).Disjoint after →
    (∀ k ∈ before++copyCore++after, k ∉ Set.range fan ∧ k ∈ Set.range bank) →
    (∀ j i, ctr j i ∉ Set.range bank) → (∀ i, fan i ∈ Set.range bank) →
    (∀ k, k = cut ∨ k ∈ Set.range source ∨ k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux →
      k ∉ before++copyCore ∧ k ∉ Set.range fan ∧ ∀ j i, ctr j i ≠ k) →
    (∀ j, (∀ k, k ≠ rowSource → base (site (.inl j)) k ∈ copyCore) ∧ ∀ k, out (site (.inl j)) k ∈ copyCore) →
    (∀ j, let ix := site (.inr (selectedPhaseIndex true j))
      (∀ k, k ≠ rowSource → base ix k ∈ after) ∧ ∀ k, out ix k ∈ after) →
    ∀ (setup : NodeIntervalSite → ℕ → ℕ) (swaps : NodeIntervalSite → ℕ) (rate : ℕ),
    ∃ C : ℕ, ∀ host : P → Pr P T Q prime U,
    ScheduledIntervalsRun host intervals entry ports base fixed out returned aux slots setup swaps →
    600 ≤ rate →
    ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width → c.root.Positive →
      142080^(c.depth+1) ∣ c.root.rows → c.root.beforeH = blocks*prime^(64*c.root.width) →
      c.cutoff < c.node.width → MoveRowRun host (.call entry) fixed returned c
        (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let growth := fun b => (List.ofFn (scalar b)).sum
    let time := fun i : ℕ => if h : i < nodeChildren5.length then
      cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ⟨i,h⟩) else 0
    ∀ x u (S : Stacks T prime) (parent : NodeIntervalSite → Stacks rowT prime),
    PhaseHeaderSource source cut p S → 0 < p.stageWidth → (∀ h, blank h S) →
    ScalarWindowReturn fan [] x 0 S S → S.L (aux 0) = [] →
    (∀ j i, S.L (ctr j i) = [] ∧ S.R (ctr j i) = []) →
    (∀ j, SiteMoveReady (base (site j)) fixed (out (site j)) returned aux slots p rate S (parent (site j))) →
    ∃ z F t y, Exec host ((move false).seq (copy.seq (move true))) (mk u S) t (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F t (((List.range' (stageChildStart stage+runChildStart phase) Geometry.Moves.localPaid.length).map time).sum+C*((1+swapVolumeRate p.w)*p.cells)) ∧
      ScalarWindowReturn fan ((before++mid)++after) y ((growth false+growth true)*p.cells) S F ∧
      BorrowedStep stage (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor phase x y := by
  intro J site work core copyWork basis scalar copyBasis ctr header move copy blank before mid after outside
    moves sweep L bank copyCore workEq left right privateTape controls owners sharedPorts copyIn afterIn setup swaps rate
  have midEq : mid = (List.finRange Copy.lifecycles.length).flatMap (fun j => core j++(List.finRange 2).map (ctr j)) :=
    congrArg (List.flatMap · (List.finRange Copy.lifecycles.length)) (funext workEq)
  obtain ⟨off,copyFree,afterFree,unused⟩ := invocationHandoffSeparation bank fan before copyCore after core ctr rfl
    left right privateTape controls owners
  rw [← midEq] at off afterFree unused
  have controlsOff j i : ctr j i ∉ Set.range fan := fun ⟨k,eq⟩ => controls j i (eq ▸ owners k)
  have shared k (h : k = cut ∨ k ∈ Set.range source ∨ k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux) : outside (before++mid) k := by
    obtain ⟨free,fanOff,ctrlOff⟩ := sharedPorts k h
    exact ⟨fanOff,unused k free ctrlOff⟩
  have copyOff j := And.intro (fun k hk => copyFree _ ((copyIn j).1 k hk)) (fun k => copyFree _ ((copyIn j).2 k))
  have afterOff j := And.intro (fun k hk => afterFree _ ((afterIn j).1 k hk)) (fun k => afterFree _ ((afterIn j).2 k))
  obtain ⟨C,bound⟩ := invocationPrices_bound stage phase work core basis scalar copyBasis setup swaps rate
  refine ⟨C,?_⟩
  intro host table large p blocks pos rows label wide D R smaller growth time x u S parent src posW initial compact tmp fresh ready
  let next := rate+growth false
  let fee := fun (n : ℕ) => 178*n*p.cells+n*(8*(binSyms (A := prime) p.root.width.size p.cutoff).length+6)+2
  let mBill := fun b limit => fee (selectedPhaseSchedule b).1.length+
      ((List.ofFn (installedMoveWindowPrice stage phase b (work b) (basis b) (scalar b) setup swaps limit p D R)).sum+1)
  let cBill := fee Copy.lifecycles.length+
      ((List.ofFn (installedCopyWindowPrice stage phase core copyBasis setup swaps next p D R)).sum+1)
  suffices exactBill : ∃ z F t y, Exec host ((move false).seq (copy.seq (move true))) (mk u S) t (mk z F) ∧
      z.user = u.user ∧ CleanupBound S F t (mBill false next+(cBill+mBill true (next+growth true))) ∧
      ScalarWindowReturn fan ((before++mid)++after) y ((growth false+growth true)*p.cells) S F ∧
      BorrowedStep stage (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor phase x y by
    obtain ⟨z,F,t,y,exec,user,paid,done,effect⟩ := exactBill
    have rangeBill := invocationDirectoryBill stage phase time
    have atSite (i : Fin nodeChildren5.length) : time i.val =
        cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node i) := by
      simp only [time,dite_eq_left i.isLt]
    refine ⟨z,F,t,y,exec,user,?_,done,effect⟩
    intro js nd
    rw [← rangeBill]
    simp only [atSite]
    exact (paid js nd).trans (Nat.add_le_add_left (bound p D R) _)
  have early k (h : outside (before++mid) k) : outside before k :=
    ⟨h.1,fun mem => h.2 (List.mem_append_left _ mem)⟩
  have enough : 600 ≤ next := by dsimp [next]; omega
  rw [Nat.add_mul (growth false) (growth true) p.cells]
  apply installedInvocationRun (w := p.w+1) (B := (prime^(p.w+1))^112*p.B) (K := p.stageFactor) stage phase host (move false) copy (move true) fan before mid after
    (fun k hk => off k (List.mem_append_left _ hk)) (fun k hk => off k (List.mem_append_right _ hk))
    (mBill false next) cBill (mBill true (next+growth true)) _ _ x u S
  · simpa only [CutoffNodeInput.stageWidth,J,mBill,fee,next,growth,before,after,List.length_finRange] using moves false host setup swaps table rate large p blocks pos rows label wide
      D R smaller x u S _ src posW (initial 0) compact tmp (fun j => ready (.inr (selectedPhaseIndex false j)))
  · intro v E done
    have held k h := early k (shared k h)
    have sourceAt := src.afterPhase done (fun k hk => held k (hk.imp_right Or.inl))
    apply sweep host setup swaps table next enough p blocks pos rows label wide D R smaller _ v E _ sourceAt posW
      ((header 1).blankAfter done (initial 1)) done.restart
      (fun j i => done.preservesBlank (controlsOff j i) (fresh j i))
    · intro j
      exact done.nextReady p.stageCells (ready (.inl j)) (by omega) (copyOff j).1
        (fun k => held _ (Or.inr (Or.inr (Or.inl ⟨k,rfl⟩))))
        (fun k => held _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨k,rfl⟩))))) (copyOff j).2
        (fun k => held _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨k,rfl⟩)))))
    · have h := held _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨0,rfl⟩))))
      exact (done.frame _ h.1 h.2).1.trans tmp
  · intro y v E done
    have sourceAt := src.afterPhase done (fun k hk => shared k (hk.imp_right Or.inl))
    have h := shared _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨0,rfl⟩))))
    have run := moves true host setup swaps table next enough p blocks pos rows label wide D R smaller y v E
      (fun j => parent (site (.inr (selectedPhaseIndex true j)))) sourceAt posW
      ((header 2).blankAfter done (initial 2)) done.restart ((done.frame _ h.1 h.2).1.trans tmp)
      (fun j => done.nextReady p.stageCells (ready (.inr (selectedPhaseIndex true j))) (by omega) (afterOff j).1
        (fun k => shared _ (Or.inr (Or.inr (Or.inl ⟨k,rfl⟩))))
        (fun k => shared _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨k,rfl⟩))))) (afterOff j).2
        (fun k => shared _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨k,rfl⟩))))))
    simpa only [CutoffNodeInput.stageWidth,J,mBill,fee,next,growth,before,after,List.length_finRange] using run

end IntegerMultBounds.MathlibTM2.M6.BitNode
