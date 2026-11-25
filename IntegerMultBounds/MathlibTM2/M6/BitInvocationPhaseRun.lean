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
      (header : Fin 3 → Fin T → Prop) (move : Bool → Pr P T Q prime U) (copy : Pr P T Q prime U),
    let blank := fun (h : Fin 3) (S : Stacks T prime) => ∀ k, header h k → S.L k = [] ∧ S.R k = []
    let before := (List.finRange _).flatMap (work false)
    let mid := (List.finRange _).flatMap copyWork
    let after := (List.finRange _).flatMap (work true)
    let outside := fun (past : List (Fin T)) k => k ∉ Set.range fan ∧ k ∉ past
    (∀ b, InstalledScalarPhaseExecution stage phase b intervals entry ports base fixed out returned fan aux slots source cut
      (work b) (basis b) (scalar b) (blank (if b then 2 else 0)) (move b)) →
    CopyPhaseExecution stage phase intervals entry ports base fixed out returned fan aux slots source cut ctr core copyWork
      copyBasis (blank 1) copy →
    (∀ k ∈ before++mid, k ∉ Set.range fan) →
    (∀ h k, header h k → k ∉ Set.range fan) → (∀ j i, ctr j i ∉ Set.range fan) →
    (∀ k, k = cut ∨ k ∈ Set.range source ∨ k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux →
      outside (before++mid) k) →
    (∀ j, (∀ k, k ≠ rowSource → outside before (base (site (.inl j)) k)) ∧
      ∀ k, outside before (out (site (.inl j)) k)) →
    (∀ j, let ix := site (.inr (selectedPhaseIndex true j))
      (∀ k, k ≠ rowSource → outside (before++mid) (base ix k)) ∧ ∀ k, outside (before++mid) (out ix k)) →
    ∀ (host : P → Pr P T Q prime U) setup swaps,
    ScheduledIntervalsRun host intervals entry ports base fixed out returned aux slots setup swaps →
    ∀ rate : ℕ, 600 ≤ rate →
    ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width → c.root.Positive →
      142080^(c.depth+1) ∣ c.root.rows → c.root.beforeH = blocks*prime^(64*c.root.width) →
      c.cutoff < c.node.width → MoveRowRun host (.call entry) fixed returned c
        (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let growth := fun b => (List.ofFn (scalar b)).sum
    let next := rate+growth false
    let fee := fun (n : ℕ) => 178*n*p.cells+n*(8*(binSyms (A := prime) p.root.width.size p.cutoff).length+6)+2
    let mBill := fun b limit => fee (selectedPhaseSchedule b).1.length+
      ((List.ofFn (installedMoveWindowPrice stage phase b (work b) (basis b) (scalar b) setup swaps limit p D R)).sum+1)
    let cBill := fee Copy.lifecycles.length+
      ((List.ofFn (installedCopyWindowPrice stage phase core copyBasis setup swaps next p D R)).sum+1)
    ∀ x u (S : Stacks T prime) (parent : NodeIntervalSite → Stacks rowT prime),
    PhaseHeaderSource source cut p S → 0 < p.stageWidth → (∀ h, blank h S) →
    ScalarWindowReturn fan [] x 0 S S → S.L (aux 0) = [] →
    (∀ j i, S.L (ctr j i) = [] ∧ S.R (ctr j i) = []) →
    (∀ j, SiteMoveReady (base (site j)) fixed (out (site j)) returned aux slots p rate S (parent (site j))) →
    ∃ z F t y, Exec host ((move false).seq (copy.seq (move true))) (mk u S) t (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F t (mBill false next+(cBill+mBill true (next+growth true))) ∧
      ScalarWindowReturn fan ((before++mid)++after) y ((growth false+growth true)*p.cells) S F ∧
      BorrowedStep stage (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor phase x y := by
  intro J site work core copyWork basis scalar copyBasis ctr header move copy blank before mid after outside
    moves sweep off headersOff controlsOff shared copyOff afterOff host setup swaps table rate large p blocks pos rows
    label wide D R smaller growth next fee mBill cBill x u S parent src posW initial compact tmp fresh ready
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
      (fun k hk => done.preservesBlank (headersOff 1 k hk) (initial 1 k hk)) done.restart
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
      (fun k hk => done.preservesBlank (headersOff 2 k hk) (initial 2 k hk)) done.restart ((done.frame _ h.1 h.2).1.trans tmp)
      (fun j => done.nextReady p.stageCells (ready (.inr (selectedPhaseIndex true j))) (by omega) (afterOff j).1
        (fun k => shared _ (Or.inr (Or.inr (Or.inl ⟨k,rfl⟩))))
        (fun k => shared _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨k,rfl⟩))))) (afterOff j).2
        (fun k => shared _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨k,rfl⟩))))))
    simpa only [CutoffNodeInput.stageWidth,J,mBill,fee,next,growth,before,after,List.length_finRange] using run

end IntegerMultBounds.MathlibTM2.M6.BitNode
