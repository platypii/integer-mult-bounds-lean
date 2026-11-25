module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledWideStage
public import IntegerMultBounds.MathlibTM2.M6.BitPlacedWideStageControls

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance recordWideStageNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- Run the installed wide stage from the recursive caller's twelve header words.
The archive and all stage controls are initialized within the execution. -/
theorem WideStageOn.fromRecord {U K : Type} {T : ℕ} (blocks : ℕ) (stage : Fin 9)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (source : Fin 12 → Fin (T+N))
    (installed : WideStageOn blocks stage registers directory counters split temp buffer D R dst host)
    (capacity : (fun {q : ℕ} (_ : Program 38 q prime) => q) (RecursiveRowsNodeHeaders.program 142080) ≤ Q) :
    let caller := Fin.castAddEmb N (n := T)
    let regs := registers.trans caller
    let fields := caller ∘ directory
    let count := counters.trans caller
    let bank := split.trans caller
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    ∃ (Z : ℕ) (fan : Fin (142081+2) ↪ Fin Z) (external : Fin 7 ↪ Fin Z) (parent : Fin (T+N) ↪ Fin Z)
      (F : Type) (body : F → Pr F Z Q prime U) (code : Pr F (6+(80+((Z+273)+LeafCore.small))) Q prime U) (work : CutoffNodeInput → ℕ) (setupRate : ℕ),
    let pad := Fin.castAddEmb LeafCore.small (n := Z+273)
    let place := (Fin.castAddEmb 273 (n := Z)).trans pad
    let H := 80+((Z+273)+LeafCore.small)
    let worker := (Fin.natAddEmb 80 (m := (Z+273)+LeafCore.small)).trans (Fin.natAddEmb 6)
    let archive := (archiveSetupPlacement 80 Z LeafCore.small).trans (Fin.natAddEmb 6)
    let full := fan.trans place
    (∃ C : ℝ, ∀ p, (work p : ℝ) ≤ C*((p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)) ∧
    (∀ i j, fan i ≠ parent j) ∧ (∀ i j, fan i ≠ external j) ∧ (∀ i j, external i ≠ parent j) ∧
    ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      let child := fun phase j => stagePhaseChild stage phase (invocationPart j)
      p.cutoff < p.w+1 →
      (∀ phase j i, 4096*p.cutoff < 49*(nodeChildren5[(child phase j i).val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
          D R p (child phase j i)) →
      let V := (prime^(p.w+1))^16*p.stageWidth
      let time := fun i : ℕ => if h : i < nodeChildren5.length then
        cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ⟨i,h⟩) else 0
      let bounded := fun S : Stacks Z prime => ∀ i : Fin 142081, let k := fan (i.castAdd 2)
        cleanupWeight (S.L k) (S.R k) ≤ 2*V+4
      let base := place.trans worker
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S,
        HelperFan full x (embStk worker S) → bounded (embStk base S) →
        MoveControls p r fields cut count (caller temp) (caller buffer) (embStk (parent.trans base) S) →
        (∀ i, S.R (base (parent (source i))) = nodeSeedWords p i) →
        (∀ i, S.L (archive i) = [] ∧ S.R (archive i) = []) →
        (∀ i : Fin 6, S.R (i.castAdd H) = []) → (∀ i, S.R (base (external i)) = []) →
        S.L (base (external 4)) = [] →
        (∀ i : Fin LeafCore.small, S.L (worker (i.natAdd (Z+273))) = [] ∧ S.R (worker (i.natAdd (Z+273))) = []) →
        (∀ k, (∀ i, fan i ≠ k) → (∀ i, parent i ≠ k) → (∀ i, external i ≠ k) → S.L (base k) = [] ∧ S.R (base k) = []) →
        ∃ z G t y, Exec (fun f => embProg worker id (embProg place id (body f))) code (mk u S) t (mk z G) ∧
          z.user = u.user ∧ CleanupBound S G t (setupRate*p.cells+(work p+
            ((List.range' (stageChildStart stage) (stageRuns.flatMap (fun _ => Geometry.Moves.localPaid)).length).map time).sum)) ∧
          HelperFan full y (embStk worker G) ∧ bounded (embStk base G) ∧ RestoredBorrowedStage stage (p.w+1) p.B p.stageFactor x y ∧
          ∀ j, G.L (base (parent j)) = S.L (base (parent j)) ∧ G.R (base (parent j)) = S.R (base (parent j)) := by
  intro caller regs fields count bank r cut
  obtain ⟨Z,fan,external,parent,F,body,inner,work,bound,fp,fe,ep,execute⟩ := installed
  specialize execute D R (le_refl _) (le_refl _)
  let pad := Fin.castAddEmb LeafCore.small (n := Z+273)
  let place := (Fin.castAddEmb 273 (n := Z)).trans pad
  obtain ⟨code,rate,go⟩ := runWithWideStageControls parent external ep r fields cut count (caller temp) (caller buffer)
    source capacity (fun f => embProg place id (body f)) inner
  refine ⟨Z,fan,external,parent,F,body,code,work,rate,?_⟩
  intro _pad _place H worker archive full
  refine ⟨bound,fp,fe,ep,?_⟩
  intro p pos rows label hdr child wide recur V time bounded base x u S live stock controls words free outer dims scratch leaf vacant
  let result := fun G => ∃ y, HelperFan full y G ∧ bounded (embStk place G) ∧ RestoredBorrowedStage stage (p.w+1) p.B p.stageFactor x y ∧
        ∀ j, G.L (place (parent j)) = S.L (base (parent j)) ∧ G.R (place (parent j)) = S.R (base (parent j))
  obtain ⟨z,G,t,exec,user,paid,y,done,compact,effect,frame⟩ := go p u S controls words free outer dims scratch leaf _ result (by
    intro v D ready headers tmp leafFree kept
    have fanEq i := kept (fan i) (fun j => (fe i j).symm)
    have inFan := helperFan_of_agree live fanEq
    have inStock : bounded (embStk place D) := by
      intro i
      exact (congrArg₂ cleanupWeight (fanEq (i.castAdd 2)).1 (fanEq (i.castAdd 2)).2).le.trans (stock i)
    obtain ⟨q,E,b,y,run,same,bill,⟨out,weight⟩,off,effect⟩ :=
      execute p pos rows label hdr wide recur x v D inFan inStock headers leafFree ready tmp
        (fun k a h e => ⟨(kept k e).1.trans (vacant k a h e).1,(kept k e).2.trans (vacant k a h e).2⟩)
    refine ⟨q,E,b,run,same,bill,y,out,weight,effect,?_⟩
    intro j
    have saved := off (place (parent j)) (fun i => place.injective.ne (fp i j))
    have original := kept (parent j) (fun i => ep i j)
    exact ⟨saved.1.trans original.1,saved.2.trans original.2⟩)
  exact ⟨z,G,t,y,exec,user,paid,done,compact,effect,frame⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
