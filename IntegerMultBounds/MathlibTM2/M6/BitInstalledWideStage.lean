module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledInvocation
public import IntegerMultBounds.MathlibTM2.M6.BitCompactWidePacking
public import IntegerMultBounds.MathlibTM2.M6.BitInstalledIdlePack

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance installedWideStageNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- Place all invocation machines on the same owners, external words, and parent controls. -/
private theorem invocationBanks {T k : ℕ} (tapes : StageRun → ℕ)
    (owners : ∀ j, Fin k ↪ Fin (tapes j)) (words : ∀ j, Fin 7 ↪ Fin (tapes j))
    (controls : ∀ j, Fin T ↪ Fin (tapes j))
    (op : ∀ j i h, owners j i ≠ controls j h) (ow : ∀ j i h, owners j i ≠ words j h)
    (wp : ∀ j i h, words j i ≠ controls j h) :
    ∃ (Z : ℕ) (embed : ∀ j, Fin (tapes j) ↪ Fin Z)
      (fan : Fin k ↪ Fin Z) (external : Fin 7 ↪ Fin Z) (parent : Fin T ↪ Fin Z),
      (∀ j i, embed j (owners j i) = fan i) ∧ (∀ j i, embed j (words j i) = external i) ∧
      ∀ j i, embed j (controls j i) = parent i := by
  let io j := appendPorts (owners j) (words j) (ow j)
  have off j (i : Fin (k+7)) h : io j i ≠ controls j h := by
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · simpa only [io,appendPorts,Function.Embedding.coeFn_mk,Fin.addCases_left] using op j l h
    · simpa only [io,appendPorts,Function.Embedding.coeFn_mk,Fin.addCases_right] using wp j l h
  let ports j := appendPorts (io j) (controls j) (off j)
  obtain ⟨Z,shared,embed,atPort,_⟩ := copyWindowBanks tapes ports
  let front := (Fin.castAddEmb T).trans shared
  refine ⟨Z,embed,(Fin.castAddEmb 7).trans front,(Fin.natAddEmb k).trans front,(Fin.natAddEmb (k+7)).trans shared,?_,?_,?_⟩
  · intro j i
    simpa only [ports,io,front,appendPorts,Function.Embedding.coeFn_mk,Fin.addCases_left,
      Function.Embedding.trans_apply,Fin.castAddEmb_apply] using atPort j ((i.castAdd 7).castAdd T)
  · intro j i
    simpa only [ports,io,front,appendPorts,Function.Embedding.coeFn_mk,Fin.addCases_left,Fin.addCases_right,
      Function.Embedding.trans_apply,Fin.castAddEmb_apply,Fin.natAddEmb_apply] using atPort j ((i.natAdd k).castAdd T)
  · intro j i
    simpa only [ports,appendPorts,Function.Embedding.coeFn_mk,Fin.addCases_right,
      Function.Embedding.trans_apply,Fin.natAddEmb_apply] using atPort j (i.natAdd (k+7))

private noncomputable def chartCost (rate : ℝ) (p : CutoffNodeInput) : ℕ :=
  ⌈rate*((p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)⌉₊+
    142081*(2*p.cells+4+14*p.cells+19)+1

private theorem chartCost_bound (rate : ℝ) (p : CutoffNodeInput) :
    (chartCost rate p : ℝ) ≤ (|rate|+142081*39+2)*
      ((p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau) := by
  let scale := (p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau
  have volume : (p.cells : ℝ) ≤ scale := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast Nat.le_add_left 1 p.w) M8.Machine.BudgetBound.exponent_range.1.le)
  have pos : 0 < p.cells := by have := p.remainderSetup_le 1; omega
  have one : 1 ≤ scale := (show (1 : ℝ) ≤ p.cells by exact_mod_cast pos).trans volume
  have ceil := Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_abs_self rate) (zero_le_one.trans one))
  have rounded := (Nat.cast_le.mpr ceil : (⌈rate*scale⌉₊ : ℝ) ≤ _).trans
    (Nat.ceil_lt_add_one (mul_nonneg (abs_nonneg rate) (zero_le_one.trans one))).le
  change ((⌈rate*scale⌉₊+142081*(2*p.cells+4+14*p.cells+19)+1 : ℕ) : ℝ) ≤ _*scale
  push_cast
  linarith only [volume,one,rounded]

/-- Execution and cost of a wide stage on a fixed recursive dispatcher. -/
def WideStageOn {U K : Type} {T : ℕ} (blocks : ℕ) (stage : Fin 9)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (minLocal minLeaf : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U) : Prop :=
    let caller := Fin.castAddEmb N (n := T)
    let regs := registers.trans caller
    let fields := caller ∘ directory
    let count := counters.trans caller
    let bank := split.trans caller
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    ∃ (Z : ℕ) (fan : Fin (142081+2) ↪ Fin Z) (external : Fin 7 ↪ Fin Z) (parent : Fin (T+N) ↪ Fin Z)
      (F : Type) (body : F → Pr F Z Q prime U) (code : Pr F ((Z+273)+LeafCore.small) Q prime U) (work : CutoffNodeInput → ℕ),
    let pad := Fin.castAddEmb LeafCore.small (n := Z+273)
    let place := (Fin.castAddEmb 273 (n := Z)).trans pad
    let full := fan.trans place
    (∃ C : ℝ, ∀ p, (work p : ℝ) ≤ C*((p.cells : ℝ)*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau)) ∧
    (∀ i j, fan i ≠ parent j) ∧ (∀ i j, fan i ≠ external j) ∧ (∀ i j, external i ≠ parent j) ∧
    ∀ D R : ℝ, minLocal ≤ D → minLeaf ≤ R → ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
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
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan full x S → bounded (embStk place S) →
        (∀ i j, S.R (pad (borrowedHeaders Z i j)) = (Routines.hdr
          (helperAdjacentView (p.w+1) 1 (p.B*prime^(64*((p.w+1)*64))*p.stageFactor) i) j).map bitSymbol) →
        (∀ j : Fin LeafCore.small, S.L (j.natAdd (Z+273)) = [] ∧ S.R (j.natAdd (Z+273)) = []) →
        StagePhaseControls p r fields cut count (caller temp) (caller buffer) parent external (embStk place S) →
        S.L (place (external 4)) = [] →
        (∀ k, (∀ i, fan i ≠ k) → (∀ i, parent i ≠ k) → (∀ i, external i ≠ k) → S.L (place k) = [] ∧ S.R (place k) = []) →
        ∃ z G t y, Exec (fun f => embProg place id (body f)) code (mk u S) t (mk z G) ∧ z.user = u.user ∧
          CleanupBound S G t (work p+
            ((List.range' (stageChildStart stage) (stageRuns.flatMap (fun _ => Geometry.Moves.localPaid)).length).map time).sum) ∧
          (HelperFan full y G ∧ bounded (embStk place G)) ∧
          (∀ k, (∀ i, full i ≠ k) → G.L k = S.L k ∧ G.R k = S.R k) ∧
          RestoredBorrowedStage stage (p.w+1) p.B p.stageFactor x y

/-- The complete wide stage executes its borrowed invocations in directory order. -/
theorem installedWideStage {U K : Type} {T : ℕ} (blocks : ℕ) (stage : Fin 9)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    (unique : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer).Nodup)
    (sourceOff : source ∉ parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer)
    {N Q : ℕ} {P : Type} {minLocal minLeaf : ℝ} {dst : Fin (142081+2) ↪ Fin (T+N)}
    {host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U}
    (copy : CopyFanoutsOn blocks registers directory counters split source temp buffer minLocal minLeaf dst host)
    (scalar : ∀ phase b, ScalarMoveBlocksOn blocks stage phase b registers directory counters split source temp buffer minLocal minLeaf dst host) :
    let caller := Fin.castAddEmb N (n := T)
    let regs := registers.trans caller
    let fields := caller ∘ directory
    let count := counters.trans caller
    let bank := split.trans caller
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    (∀ j k, bank j ≠ regs k) → (∀ j, caller source ≠ bank j) → columnCapacity ≤ Q →
    WideStageOn blocks stage registers directory counters split temp buffer minLocal minLeaf dst host := by
  classical
  intro caller regs fields count bank r cut bankOff payloadOff capacity
  unfold WideStageOn
  intro _caller _regs _fields _count _bank _r _cut
  choose tapes owners words controls F body program work costs op ow wp run using fun phase =>
    installedWideInvocation blocks stage phase registers directory counters split source temp buffer unique sourceOff
      copy (scalar phase) bankOff payloadOff
  choose coeff bound using costs
  obtain ⟨Z,embed,fan,external,parent,fanAt,wordAt,parentAt⟩ := invocationBanks tapes owners words controls op ow wp
  let host := fun f : Sigma F => embProg (embed f.1) (Sigma.mk f.1) (body f.1 f.2)
  let placed := fun j => embProg (embed j) (Sigma.mk j) (program j)
  obtain ⟨rate,code,sweep⟩ := packedWideSweep stage fan capacity host placed
  let owner := (Fin.castAddEmb 273 (n := Z)).trans (Fin.castAddEmb LeafCore.small)
  obtain ⟨restoreRate,restore,finish⟩ := compactWideChanges (restoreSlotChanges (stageFinalSlot stage)) fan capacity
    (fun j => embProg owner id (host j))
  let localCost := fun p => (stageRuns.map (fun j => chartCost (rate j) p+work j p)).sum+1+chartCost restoreRate p
  refine ⟨Z,fan,external,parent,Sigma F,host,code.seq restore,localCost,?_⟩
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
  intro D R localRoom leafRoom p pos rows label hdr child wide recur V time bounded x u initial live stock headers free ctrl scratch vacant
  have active (i : Fin nodeChildren5.length) : p.cutoff < (scheduledChild prime p.node i).width := by
    change p.cutoff < nodeChildren5[i.val]*(p.node.width/64)
    rw [p.width,Nat.mul_div_cancel_left _ (by decide)]
    exact wide.trans_le (Nat.le_mul_of_pos_left _ (nodeChildren5_bounds i).1)
  let effect := BorrowedStep stage (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor
  let price := fun j => work j p+((List.range' (stageChildStart stage+runChildStart j) Geometry.Moves.localPaid.length).map time).sum
  let frame := fun (S G : Stacks Z prime) => ∀ k, (∀ i, fan i ≠ k) → G.L k = S.L k ∧ G.R k = S.R k
  have step j a v S (ready : HelperFan fan a S) (compact : bounded S) (saved : frame (embStk place initial) S) :
      ∃ z G t y, Exec host (placed j) (mk v S) t (mk z G) ∧ z.user = v.user ∧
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
    have input : StagePhaseControls p r fields cut count (caller temp) (caller buffer) (controls j) (words j) localS := by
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
      run j D R localRoom leafRoom p pos rows label hdr (fun h i => active (child j h i)) (recur j) a (embDn (embed j) v) localS
        (by simpa only [localS,HelperFan,ownersView,CutoffNodeInput.stageWidth] using ready)
        (fun i => by simpa only [localS,embStk,Function.comp_apply,fanAt] using compact i) input
        (by simpa only [localS,embStk,Function.comp_apply,wordAt] using (saved _ (awayWord 4)).1.trans scratch) fresh
    obtain ⟨z,G,placedRun,_,same,view,exterior⟩ := exec_emb (body' := host) (ι := Sigma.mk j)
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

/-- All nine wide stages use a single installed dispatcher and a common recursive budget. -/
theorem installedWideStages {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    (unique : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer).Nodup)
    (sourceOff : source ∉ parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type) (minLocal minLeaf : ℝ),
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
    let Label := Option (P ⊕ K)
    let Prog := Pr Label (T+N) Q prime U
    (∀ j k, fields j ≠ r k) → (∀ k, count 2 ≠ regs k) → (∀ j, fields j ≠ count 2) →
    (∀ j k, bank j ≠ regs k) → (∀ j, bank j ≠ count 2) →
    (∀ j, bank j ≠ tmp) → (∀ j, bank j ≠ buf) → tmp ≠ buf →
    (∀ k, tmp ≠ regs k ∧ buf ≠ regs k) → tmp ≠ count 2 → buf ≠ count 2 →
    (∀ j, payload ≠ bank j) → payload ≠ count 2 → (∀ k, payload ≠ regs k) →
    [payload,tmp,count 0].Nodup → [payload,tmp,bank (Fin.succ 0)].Nodup →
    (let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) →
    rowSwapBlock.states ≤ Q → columnCapacity ≤ Q →
    ∃ (dst : Fin (142081+2) ↪ Fin (T+N))
      (band : Prog) (procedures : P → Prog), ∀ (host : Label → Prog) (wide : Prog),
    host none = recursiveBandDispatch (moveComparePorts.trans regs) wide band →
    (∀ f, host (some (.inl f)) = procedures f) →
    ∀ D R : ℝ, minLocal ≤ D → minLeaf ≤ R →
    HeaderRowClosure host none wide (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
      dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))
      blocks D R ∧
    (∀ stage (j : Fin idleCopies.length), IdlePackOn blocks registers directory counters split source temp buffer D R dst host stage idleCopies[j.val].2 (idleDirectoryIndex (stage,j))) ∧
    ∀ stage, WideStageOn blocks stage registers directory counters split temp buffer D R dst host := by
  obtain ⟨states,build⟩ := installedStageBlocks (U := U) (K := K) blocks registers directory counters split source temp buffer unique sourceOff
  refine ⟨states,?_⟩
  intro Q room
  obtain ⟨N,P,minLocal,minLeaf,install⟩ := build room
  refine ⟨N,P,minLocal,minLeaf,?_⟩
  intro caller regs fields count bank payload tmp buf r cut Label Prog fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity swapCapacity columnCap
  obtain ⟨dst,program,band,procedures,table⟩ := install fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity swapCapacity
  refine ⟨dst,band,procedures,?_⟩
  intro host wide dispatch installed
  have rates := table host wide dispatch installed
  intro D R localRoom leafRoom
  obtain ⟨closure,children,copy,scalar⟩ := rates D R localRoom leafRoom
  refine ⟨closure,?_,fun stage => ?_⟩
  · intro stage j
    exact installedIdlePack blocks registers directory counters split source temp buffer sourceOff D R dst host
      program (fun d l hd hl => (rates d l (localRoom.trans hd) (leafRoom.trans hl)).2.1) swapCapacity stage idleCopies[j.val].2 (idleDirectoryIndex (stage,j)) (idleDirectoryIndex_rank stage j) payloadBank
  · exact installedWideStage blocks stage registers directory counters split source temp buffer unique sourceOff
      copy (scalar stage) bankOff payloadBank columnCap

end IntegerMultBounds.MathlibTM2.M6.BitNode
