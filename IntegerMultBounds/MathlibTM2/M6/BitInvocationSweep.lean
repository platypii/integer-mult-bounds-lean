module

public import IntegerMultBounds.MathlibTM2.M6.BitInvocationPrograms

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

/-- Row readiness at stage entry suffices for an invocation whose private
rows and results are outside each other invocation's workspace. -/
theorem ScalarWindowReturn.stageRowReady {T V : ℕ} {fan : Fin (142081+2) ↪ Fin T}
    {work : StageRun → List (Fin T)} {growth : StageRun → ℕ} {pre tail : List StageRun} {i : StageRun}
    (split : stageRuns = pre++i::tail) {p : CutoffNodeInput} (cells : V = p.cells)
    {data S D} (prior : ScalarWindowReturn (V := V) fan (pre.flatMap work) data
      ((pre.map (fun j => growth j*p.cells)).sum) S D)
    {base fixed out returned aux slots rate parent}
    (initial : SiteMoveReady base fixed out returned aux slots p rate S parent) (large : 6 ≤ rate)
    (privateTape : ∀ k, (∃ l, l ≠ rowSource ∧ base l = k) ∨ k ∈ Set.range out ∨
      k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux →
      k ∉ Set.range fan ∧ ∀ j, j ≠ i → k ∉ work j) :
    SiteMoveReady base fixed out returned aux slots p (rate+(pre.map growth).sum) D parent := by
  have sum (ls : List StageRun) :
      (ls.map (fun j => growth j*p.cells)).sum = (ls.map growth).sum*p.cells := by
    induction ls with
    | nil => simp
    | cons j rest ih => simp only [List.map_cons,List.sum_cons,ih,Nat.add_mul]
  rw [sum] at prior
  have distinct := List.nodup_append.mp (split ▸ stageRuns_nodup : (pre++i::tail).Nodup)
  have held k (h : (∃ l, l ≠ rowSource ∧ base l = k) ∨ k ∈ Set.range out ∨
      k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux) : k ∉ Set.range fan ∧ k ∉ pre.flatMap work := by
    obtain ⟨off,unused⟩ := privateTape k h
    refine ⟨off,?_⟩
    rintro used
    obtain ⟨j,member,hit⟩ := List.mem_flatMap.mp used
    exact unused j (distinct.2.2 j member i List.mem_cons_self) hit
  exact prior.nextReady cells initial large
    (fun k hk => held _ (Or.inl ⟨k,hk,rfl⟩))
    (fun k => held _ (Or.inr (Or.inr (Or.inl ⟨k,rfl⟩))))
    (fun k => held _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨k,rfl⟩)))))
    (fun k => held _ (Or.inr (Or.inl ⟨k,rfl⟩)))
    (fun k => held _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨k,rfl⟩)))))

/-- Sequence the stage invocations on their common procedure table. The
prefix return supplies the exact workspace and growth at the next call. -/
theorem invocationSweep {P U : Type} {T Q w B K : ℕ} (stage : Fin 9)
    (host : P → Pr P T Q prime U) (code : StageRun → Pr P T Q prime U)
    (fan : Fin (142081+2) ↪ Fin T) (work : StageRun → List (Fin T)) (growth coeff : StageRun → ℕ)
    (time : ℕ → ℕ) (volume : ℕ)
    (off : ∀ i k, k ∈ work i → k ∉ Set.range fan) :
    let V := (prime^w)^16*(B*prime^(64*(w*64))*K)
    let children := fun i => ((List.range' (stageChildStart stage+runChildStart i) Geometry.Moves.localPaid.length).map time).sum
    let price := fun i => children i+coeff i*volume
    ∀ x u S, ScalarWindowReturn (V := V) fan [] x 0 S S →
    (∀ pre i tail, stageRuns = pre++i::tail → ∀ a v D,
      ScalarWindowReturn fan (pre.flatMap work) a ((pre.map growth).sum) S D →
      ∃ z F n b, Exec host (code i) (mk v D) n (mk z F) ∧ z.user = v.user ∧
        CleanupBound D F n (price i) ∧ ScalarWindowReturn fan (work i) b (growth i) D F ∧
        BorrowedStep stage w B K i a b) →
    ∃ z F n y, Exec host (Prog.seqList (stageRuns.map code)) (mk u S) n (mk z F) ∧
      z.user = u.user ∧ CleanupBound S F n ((((List.range' (stageChildStart stage) (stageRuns.flatMap (fun _ => Geometry.Moves.localPaid)).length).map time).sum+
        (stageRuns.map coeff).sum*volume)+1) ∧
      ScalarWindowReturn fan (stageRuns.flatMap work) y ((stageRuns.map growth).sum) S F ∧
      stageRuns.foldr (fun i next a => ∃ b, BorrowedStep stage w B K i a b ∧ next b) (fun a => a = y) x := by
  intro V children price x u S initial step
  have run (rest pre : List StageRun) (split : stageRuns = pre++rest) (a : Fin 142081 → Fin V → ZMod 2)
      (v : HS T Q prime U) (D : Stacks T prime)
      (ready : ScalarWindowReturn fan (pre.flatMap work) a ((pre.map growth).sum) S D) :
      ∃ z F n y, Exec host (Prog.seqList (rest.map code)) (mk v D) n (mk z F) ∧
        z.user = v.user ∧ CleanupBound D F n ((rest.map price).sum+1) ∧
        ScalarWindowReturn fan (stageRuns.flatMap work) y ((stageRuns.map growth).sum) S F ∧
        rest.foldr (fun i next a => ∃ b, BorrowedStep stage w B K i a b ∧ next b) (fun a => a = y) a := by
    induction rest generalizing pre a v D with
    | nil =>
      simp only [List.append_nil] at split
      exact ⟨v,D,1,a,Exec.act ..,rfl,fun _ _ => by simp; omega,split ▸ ready,rfl⟩
    | cons i tail ih =>
      obtain ⟨z,F,n,b,exec,user,paid,result,effect⟩ := step pre i tail split a v D ready
      have next := ready.seq result (by
        intro k used
        obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp used
        exact off j k hj)
      obtain ⟨last,G,t,y,finish,same,bill,done,acts⟩ := ih (pre++[i]) (by simpa using split) b z F
        (by simpa [List.flatMap_append] using next)
      exact ⟨last,G,_,y,exec.seq finish,same.trans user,by
        simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using paid.seq bill,done,b,effect,acts⟩
  obtain ⟨z,F,n,y,exec,user,paid,done,effect⟩ := run stageRuns [] (by simp) x u S initial
  have fees (ls : List StageRun) : (ls.map price).sum = (ls.map children).sum+(ls.map coeff).sum*volume := by
    induction ls with
    | nil => simp
    | cons i rest ih => simp only [List.map_cons,List.sum_cons,ih,price,Nat.add_mul]; omega
  have bill := scheduledChildBill (fun _ => Geometry.Moves.localPaid) time stageRuns stageRuns_nodup (stageChildStart stage)
  rw [fees,show (stageRuns.map children).sum = _ from bill] at paid
  exact ⟨z,F,n,y,exec,user,paid,done,effect⟩

def StageExecution {T Q : ℕ} {P U : Type} (stage : Fin 9)
    (intervals : NodeIntervalSite → Pr P T Q prime U) (entry : P)
    (regs : NodeIntervalSite → Fin (rowSwapBlock.tapes+35) ↪ Fin T)
    (rows : NodeIntervalSite → Fin rowT ↪ Fin T) (fixed : Fin rowT ↪ Fin T)
    (results : NodeIntervalSite → Fin (142081+2) ↪ Fin T) (returned full : Fin (142081+2) ↪ Fin T)
    (aux : Fin 2 ↪ Fin T) (slots : List (Fin T)) (source : Fin 6 ↪ Fin T) (cut : Fin T)
    (ctr : StageRun → CopyIndex → Fin 2 ↪ Fin T) (work : StageRun → List (Fin T)) (growth : StageRun → ℕ)
    (headers : StageRun → Fin 3 → PhaseHeaderDestinations full) (code : StageRun → Pr P T Q prime U) : Prop :=
    let site := fun i j => (Sum.inl (stage,i,j) : NodeIntervalSite)
    ∀ (setup : NodeIntervalSite → ℕ → ℕ) (swaps : NodeIntervalSite → ℕ) (rate : ℕ),
    ∃ C : ℕ, ∀ host : P → Pr P T Q prime U,
    ScheduledIntervalsRun host intervals entry regs rows fixed results returned aux slots setup swaps →
    600 ≤ rate →
    ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width → c.root.Positive →
      142080^(c.depth+1) ∣ c.root.rows → c.root.beforeH = blocks*prime^(64*c.root.width) →
      c.cutoff < c.node.width → MoveRowRun host (.call entry) fixed returned c
        (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let time := fun i : ℕ => if h : i < nodeChildren5.length then
      cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ⟨i,h⟩) else 0
    ∀ x u (S : Stacks T prime) (parent : NodeIntervalSite → Stacks rowT prime),
    PhaseHeaderSource source cut p S → 0 < p.stageWidth → (∀ i h, (headers i h).Blank S) →
    ScalarWindowReturn full [] x 0 S S → S.L (aux 0) = [] →
    (∀ m j i, S.L (ctr m j i) = [] ∧ S.R (ctr m j i) = []) →
    (∀ i j, SiteMoveReady (rows (site i j)) fixed (results (site i j)) returned aux slots p rate S (parent (site i j))) →
    ∃ z F t y, Exec host (Prog.seqList (stageRuns.map code)) (mk u S) t (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F t ((((List.range' (stageChildStart stage)
        (stageRuns.flatMap (fun _ => Geometry.Moves.localPaid)).length).map time).sum+C*((1+swapVolumeRate p.w)*p.cells))+1) ∧
      ScalarWindowReturn full (stageRuns.flatMap work) y ((stageRuns.map (fun i => growth i*p.cells)).sum) S F ∧
      stageRuns.foldr (fun i next a => ∃ b, BorrowedStep stage (p.w+1) ((prime^(p.w+1))^112*p.B)
        p.stageFactor i a b ∧ next b) (fun a => a = y) x

theorem runInvocationStage {T Q : ℕ} {P U : Type} (stage : Fin 9)
    (intervals : NodeIntervalSite → Pr P T Q prime U) (entry : P)
    (regs : NodeIntervalSite → Fin (rowSwapBlock.tapes+35) ↪ Fin T)
    (rows : NodeIntervalSite → Fin rowT ↪ Fin T) (fixed : Fin rowT ↪ Fin T)
    (results : NodeIntervalSite → Fin (142081+2) ↪ Fin T) (returned full : Fin (142081+2) ↪ Fin T)
    (aux : Fin 2 ↪ Fin T) (slots : List (Fin T)) (source : Fin 6 ↪ Fin T) (cut : Fin T)
    (ctr : StageRun → CopyIndex → Fin 2 ↪ Fin T) (work : StageRun → List (Fin T)) (growth : StageRun → ℕ)
    (headers : StageRun → Fin 3 → PhaseHeaderDestinations full) (code : StageRun → Pr P T Q prime U)
    (installed : ∀ i, InvocationExecution stage i intervals entry regs rows fixed results returned full aux slots
      source cut (ctr i) (work i) (growth i) (headers i) (code i))
    (off : ∀ i k, k ∈ work i → k ∉ Set.range full)
    (controls : ∀ i j l, ctr i j l ∉ Set.range full)
    (shared : ∀ k, k = cut ∨ k ∈ Set.range source ∨ k = aux 0 →
      k ∉ Set.range full ∧ ∀ i, k ∉ work i) :
    let site := fun i j => (Sum.inl (stage,i,j) : NodeIntervalSite)
    (∀ i j k, (∃ l, l ≠ rowSource ∧ rows (site i j) l = k) ∨ k ∈ Set.range (results (site i j)) ∨
      k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux →
      k ∉ Set.range full ∧ ∀ m, m ≠ i → k ∉ work m) →
    StageExecution stage intervals entry regs rows fixed results returned full aux slots source cut ctr work growth headers code := by
  intro site privateRows setup swaps rate
  let limit i := rate+((stageRuns.take (stageRuns.idxOf i)).map growth).sum
  choose coeff charge using fun i => installed i setup swaps (limit i)
  refine ⟨(stageRuns.map coeff).sum,?_⟩
  intro host table large p blocks pos rowsDiv label wide D R smaller time x u S parent src width blank initial tmp fresh ready
  apply invocationSweep stage host code full work (fun i => growth i*p.cells) coeff time _ off x u S initial
  intro pre i tail split a v E prior
  have nd := List.nodup_append.mp (split ▸ stageRuns_nodup : (pre++i::tail).Nodup)
  have unused : i ∉ pre := fun h => nd.2.2 i h i List.mem_cons_self rfl
  have atRate : limit i = rate+(pre.map growth).sum := by
    simp only [limit,split,List.idxOf_append_of_notMem unused,List.idxOf_cons_self,Nat.add_zero,
      List.take_left]
  have held k (h : k = cut ∨ k ∈ Set.range source ∨ k = aux 0) :
      k ∉ Set.range full ∧ k ∉ pre.flatMap work :=
    ⟨(shared k h).1,fun mem => by
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp mem
      exact (shared k h).2 j hj⟩
  have auxOff := held (aux 0) (Or.inr (Or.inr rfl))
  apply charge i host table (by rw [atRate]; omega) p blocks pos rowsDiv label wide D R smaller a v E parent
    (src.afterPhase prior (fun k hk => held k (hk.imp_right Or.inl))) width
    (fun h => (headers i h).blankAfter prior (blank i h))
    ⟨prior.fanData,prior.words,fun _ => by simp,by simp,fun _ _ _ => ⟨rfl,rfl⟩⟩
    ((prior.frame _ auxOff.1 auxOff.2).1.trans tmp)
    (fun j l => prior.preservesBlank (controls i j l) (fresh i j l))
  intro j
  rw [atRate]
  exact prior.stageRowReady split p.stageCells (ready i j) (by omega) (privateRows i j)

end IntegerMultBounds.MathlibTM2.M6.BitNode
