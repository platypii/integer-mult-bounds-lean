module

public import IntegerMultBounds.MathlibTM2.M6.BitFramedInvocation
public import IntegerMultBounds.MathlibTM2.M6.BitInstalledWideStage

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance framedWideStageNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- A whole wide stage over the framed recursive row entry. -/
theorem framedWideStage :
    ∃ need : ℕ, ∀ {P U : Type} {T Q : ℕ}, need ≤ Q → ∀ (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (stage : Fin 9),
    ∃ (Z : ℕ) (fan : Fin (142081+2) ↪ Fin Z) (external : Fin 7 ↪ Fin Z) (parent : Fin rowT ↪ Fin Z)
      (F : Type) (body : F → Pr F Z Q prime U) (code : Pr F ((Z+273)+LeafCore.small) Q prime U) (work : CutoffNodeInput → ℕ),
    let pad := Fin.castAddEmb LeafCore.small (n := Z+273)
    let place := (Fin.castAddEmb 273 (n := Z)).trans pad
    let full := fan.trans place
    (∃ C : ℝ, ∀ p, (work p : ℝ) ≤ C*((p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)) ∧
    (∀ i j, fan i ≠ parent j) ∧ (∀ i j, fan i ≠ external j) ∧ (∀ i j, external i ≠ parent j) ∧
    ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width →
      c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → c.cutoff < c.node.width →
      MoveRowRun host entry base out c (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters
      let V := (prime^(p.w+1))^16*p.stageWidth
      let time := fun i : ℕ => if h : i < nodeChildren5.length then
        cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ⟨i,h⟩) else 0
      let bounded := fun S : Stacks Z prime => ∀ i : Fin 142081, let k := fan (i.castAdd 2)
        cleanupWeight (S.L k) (S.R k) ≤ 2*V+4
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan full x S → bounded (embStk place S) →
        (∀ i j, S.R (pad (borrowedHeaders Z i j)) = (Routines.hdr
          (helperAdjacentView (p.w+1) 1 (p.B*prime^(64*((p.w+1)*64))*p.stageFactor) i) j).map bitSymbol) →
        (∀ j : Fin LeafCore.small, S.L (j.natAdd (Z+273)) = [] ∧ S.R (j.natAdd (Z+273)) = []) →
        StagePhaseControls p r rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer parent external (embStk place S) →
        S.L (place (external 4)) = [] →
        (∀ k, (∀ i, fan i ≠ k) → (∀ i, parent i ≠ k) → (∀ i, external i ≠ k) → S.L (place k) = [] ∧ S.R (place k) = []) →
        ∃ z G t y, Exec (fun f => embProg place id (body f)) code (mk u S) t (mk z G) ∧ z.user = u.user ∧
          CleanupBound S G t (work p+
            ((List.range' (stageChildStart stage) (stageRuns.flatMap (fun _ => Geometry.Moves.localPaid)).length).map time).sum) ∧
          (HelperFan full y G ∧ bounded (embStk place G)) ∧
          (∀ k, (∀ i, full i ≠ k) → G.L k = S.L k ∧ G.R k = S.R k) ∧
          RestoredBorrowedStage stage (p.w+1) p.B p.stageFactor x y := by
  classical
  obtain ⟨need,make⟩ := framedWideInvocation
  refine ⟨max need columnCapacity,?_⟩
  intro P U T Q room host base out apart ports baseOff outOff entry framed chain stage
  have capacity := (Nat.le_max_right need columnCapacity).trans room
  choose tapes owners words controls F body program work costs op ow wp run using fun phase =>
    make ((Nat.le_max_left need columnCapacity).trans room) host base out apart ports baseOff outOff entry framed chain stage phase
  choose coeff bound using costs
  obtain ⟨Z,embed,fan,external,parent,fanAt,wordAt,parentAt⟩ := invocationBanks tapes owners words controls op ow wp
  let machine := fun f : Sigma F => embProg (embed f.1) (Sigma.mk f.1) (body f.1 f.2)
  let placed := fun j => embProg (embed j) (Sigma.mk j) (program j)
  obtain ⟨rate,code,sweep⟩ := packedWideSweep stage fan capacity machine placed
  let owner := (Fin.castAddEmb 273 (n := Z)).trans (Fin.castAddEmb LeafCore.small)
  obtain ⟨restoreRate,restore,finish⟩ := compactWideChanges (restoreSlotChanges (stageFinalSlot stage)) fan capacity
    (fun j => embProg owner id (machine j))
  let localCost := fun p => (stageRuns.map (fun j => chartCost (rate j) p+work j p)).sum+1+chartCost restoreRate p
  refine ⟨Z,fan,external,parent,Sigma F,machine,code.seq restore,localCost,?_⟩
  intro pad place full
  refine ⟨?_,?_,?_,?_,?_⟩
  · let C := fun j => (|rate j|+142081*39+2)+coeff j
    refine ⟨(stageRuns.map C).sum+1+(|restoreRate|+142081*39+2),?_⟩
    intro p
    let scale := (p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau
    have summed (xs : List StageRun) : (((xs.map (fun j => chartCost (rate j) p+work j p)).sum : ℕ) : ℝ) ≤ (xs.map C).sum*scale := by
      induction xs with
      | nil => simp
      | cons j xs ih =>
        simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_mul]
        exact add_le_add (by simpa only [C,add_mul] using add_le_add (chartCost_bound (rate j) p) (bound j p)) ih
    have pos : 0 < p.cells := by have := p.remainderSetup_le 1; omega
    have one : 1 ≤ scale := one_le_mul_of_one_le_of_one_le (by exact_mod_cast pos)
      (Real.one_le_rpow (by exact_mod_cast Nat.le_add_left 1 p.w) M8.Machine.BudgetBound.exponent_range.1.le)
    simpa only [scale,localCost,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using add_le_add (add_le_add (summed stageRuns) one) (chartCost_bound restoreRate p)
  · intro i h
    rw [← fanAt (0,0) i,← parentAt (0,0) h]
    exact (embed _).injective.ne (op _ i h)
  · intro i h
    rw [← fanAt (0,0) i,← wordAt (0,0) h]
    exact (embed _).injective.ne (ow _ i h)
  · intro i h
    rw [← wordAt (0,0) i,← parentAt (0,0) h]
    exact (embed _).injective.ne (wp _ i h)
  intro p blocks pos rows label wide D R smaller r V time bounded x u initial live stock headers free ctrl scratch vacant
  let effect := BorrowedStep stage (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor
  let price := fun j => work j p+((List.range' (stageChildStart stage+runChildStart j) Geometry.Moves.localPaid.length).map time).sum
  let frame := fun (S G : Stacks Z prime) => ∀ k, (∀ i, fan i ≠ k) → G.L k = S.L k ∧ G.R k = S.R k
  have step j a v S (ready : HelperFan fan a S) (compact : bounded S) (saved : frame (embStk place initial) S) :
      ∃ z G t y, Exec machine (placed j) (mk v S) t (mk z G) ∧ z.user = v.user ∧
        CleanupBound S G t (price j) ∧ (HelperFan fan y G ∧ bounded G) ∧ frame S G ∧ effect j a y := by
    have awayParent h i : fan i ≠ parent h := by
      rw [← fanAt j i,← parentAt j h]; exact (embed j).injective.ne (op j i h)
    have awayWord h i : fan i ≠ external h := by
      rw [← fanAt j i,← wordAt j h]; exact (embed j).injective.ne (ow j i h)
    let localS := embStk (embed j) S
    have ownersView (D : Stacks Z prime) : embStk (owners j) (embStk (embed j) D) = embStk fan D := by
      simp only [embStk,Function.comp_def,fanAt]
    have parentView : embStk (controls j) localS = embStk parent S := by
      simp only [localS,embStk,Function.comp_def,parentAt]
    have current := ctrl.restore (fun h => saved _ (awayParent h)) (fun h => (saved _ (awayWord h)).2)
    have input : StagePhaseControls p r rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer (controls j) (words j) localS := by
      obtain ⟨h,a,b,c,d,e,f,g⟩ := current
      constructor
      · exact parentView ▸ h
      all_goals simp only [localS,embStk,Function.comp_apply,wordAt]; assumption
    have fresh k (ho : ∀ i, owners j i ≠ k) (hp : ∀ i, controls j i ≠ k) (hw : ∀ i, words j i ≠ k) : localS.L k = [] ∧ localS.R k = [] := by
      have miss i : fan i ≠ embed j k := by rw [← fanAt j i]; exact (embed j).injective.ne (ho i)
      obtain ⟨l,r⟩ := saved _ miss
      obtain ⟨ll,rr⟩ := vacant _ miss (fun h => by rw [← parentAt j h]; exact (embed j).injective.ne (hp h))
        (fun h => by rw [← wordAt j h]; exact (embed j).injective.ne (hw h))
      exact ⟨l.trans ll,r.trans rr⟩
    obtain ⟨q,D,t,y,exec,user,paid,⟨out,weight⟩,off,e⟩ :=
      run j p blocks pos rows label wide D R smaller a (embDn (embed j) v) localS
        (by simpa only [localS,HelperFan,ownersView,CutoffNodeInput.stageWidth] using ready)
        (fun i => by simpa only [localS,embStk,Function.comp_apply,fanAt] using compact i) input
        (by simpa only [localS,embStk,Function.comp_apply,wordAt] using (saved _ (awayWord 4)).1.trans scratch) fresh
    obtain ⟨z,G,placedRun,_,same,view,exterior⟩ := exec_emb (body' := machine) (ι := Sigma.mk j)
      (embed j).injective (fun _ => rfl) exec v rfl S rfl
    subst D
    refine ⟨z,G,t,y,placedRun,same.trans user,CleanupBound.place (embed j) exterior paid,⟨?_,?_⟩,?_,e⟩
    · simpa only [HelperFan,ownersView,CutoffNodeInput.stageWidth] using out
    · intro i
      simpa only [embStk,Function.comp_apply,fanAt] using weight i
    · intro k miss
      by_cases inside : ∃ l, embed j l = k
      · obtain ⟨l,rfl⟩ := inside
        exact off l (fun i eq => miss i (by rw [← fanAt j i,eq]))
      · exact exterior k (fun l eq => inside ⟨l,eq⟩)
  have positive : 0 < V := by rw [show V = p.cells from p.stageCells]; have := p.remainderSetup_le 1; omega
  obtain ⟨z,G,t,y,exec,user,paid,done,trace,bound,kept⟩ := sweep (p.w+1) p.B p.stageFactor positive price x u initial
    headers live free stock (fun j a v S ready compact saved => by
      obtain ⟨q,E,t,b,run,same,paid,⟨out,weight⟩,off,act⟩ := step j a v S ready compact saved
      exact ⟨q,E,t,b,run,same,paid,out,weight,off,act⟩)
  have headerOff i j h : full h ≠ pad (borrowedHeaders Z i j) :=
    pad.injective.ne (borrowedHeaders_apart i j (fan h)).symm
  have scratchOff (j : Fin LeafCore.small) h : full h ≠ j.natAdd (Z+273) := by
    intro eq
    have v := congrArg Fin.val eq
    change ((fan h).castAdd 273).val = Z+273+j.val at v
    omega
  obtain ⟨q,E,m,b,same,rest,bill,rep,restored,compact,frame,empty⟩ := finish (p.w+1) p.B p.stageFactor
    positive y z G (fun i j => (kept _ (headerOff i j)).2.trans (headers i j)) done
    (fun j => ⟨(kept _ (scratchOff j)).1.trans (free j).1,(kept _ (scratchOff j)).2.trans (free j).2⟩) bound
  refine ⟨q,E,t+m,b,exec.seq rest,same.trans user,?_,⟨rep,fun i => (compact i).le⟩,?_,
    restoredBorrowedStage_of_trace trace restored⟩
  swap
  · intro j
    refine Fin.addCases (fun l off => ?_) (fun l _ => ?_) j
    · have h := frame l (fun i eq => off (i.castAdd 2) (congrArg pad eq.symm))
      exact ⟨h.1.trans (kept _ off).1,h.2.trans (kept _ off).2⟩
    · exact ⟨(empty l).1.trans (free l).1.symm,(empty l).2.trans (free l).2.symm⟩
  have children := scheduledChildBill (fun _ => Geometry.Moves.localPaid) time stageRuns stageRuns_nodup (stageChildStart stage)
  have volume : V = p.cells := p.stageCells
  have total := paid.seq bill
  change CleanupBound initial E (t+m)
    (((stageRuns.map (fun j => (⌈rate j*((V : ℝ)*((max 1 (p.w+1) : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)⌉₊+
      142081*(2*V+4+14*V+19)+1)+price j)).sum+1)+
      (⌈restoreRate*((V : ℝ)*((max 1 (p.w+1) : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)⌉₊+
        142081*(2*V+4+14*V+19)+1)) at total
  rw [volume,max_eq_right (by omega : 1 ≤ p.w+1)] at total
  change CleanupBound initial E (t+m) (((stageRuns.map (fun j => chartCost (rate j) p+price j)).sum+1)+chartCost restoreRate p) at total
  dsimp only [price] at total
  simp only [← Nat.add_assoc (chartCost _ p),List.sum_map_add (f := fun j => chartCost (rate j) p+work j p)] at total
  rw [← children]
  dsimp only [localCost]
  convert total using 1
  exact (show ∀ a b c : ℕ, a+1+b+c = (a+c+1)+b from fun a b c => by omega) _ _ _

end IntegerMultBounds.MathlibTM2.M6.BitNode
