module

public import IntegerMultBounds.MathlibTM2.M6.BitCompactInvocation
public import IntegerMultBounds.MathlibTM2.M6.BitInstalledScalarPhase
public import IntegerMultBounds.MathlibTM2.M6.BitInstalledCopySweep

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance installedStageBlocksNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

local notation "B" => rowSwapBlock.tapes+35

/-- Install one dispatcher for COPY and both scalar phases of every selected stage. -/
theorem installedStageBlocks {U K : Type} {T : ℕ} (blocks : ℕ)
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
    rowSwapBlock.states ≤ Q →
    ∃ (dst : Fin (142081+2) ↪ Fin (T+N)) (code : Fin nodeChildren5.length → Pr Label ((T+N)+10) Q prime U)
      (band : Prog) (procedures : P → Prog), ∀ (host : Label → Prog) (wide : Prog),
    host none = recursiveBandDispatch (moveComparePorts.trans regs) wide band →
    (∀ f, host (some (.inl f)) = procedures f) →
    ∀ D R : ℝ, minLocal ≤ D → minLeaf ≤ R →
    RecursiveRowClosure
      (ScheduledMoveEntry host split caller dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs))
      (ScheduledMoveRun host wide split caller dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs)) blocks D R ∧
    RestoredChildPrograms blocks registers directory counters split source temp buffer D R dst host code ∧
    CopyFanoutsOn blocks registers directory counters split source temp buffer D R dst host ∧
    ∀ stage phase afterCopy, ScalarMoveBlocksOn blocks stage phase afterCopy registers directory counters split source temp buffer D R dst host := by
  classical
  obtain ⟨core,build⟩ := installedBasisInterval (U := U) (K := K) blocks registers directory counters split source temp buffer unique sourceOff
  obtain ⟨copyStates,copy⟩ := BasisIntervalsOn.copyFanouts (U := U) (K := K) blocks registers directory counters split source temp buffer
  let I := Fin 9 × StageRun × Bool
  choose scalarStates scalar using fun i : I =>
    BasisIntervalsOn.scalarMoveBlocks (U := U) (K := K) blocks i.1 i.2.1 i.2.2 registers directory counters split source temp buffer
  refine ⟨max core (max copyStates (Finset.univ.sup scalarStates)),?_⟩
  intro Q room
  obtain ⟨N,P,minLocal,minLeaf,install⟩ := build ((le_max_left ..).trans room)
  refine ⟨N,P,minLocal,minLeaf,?_⟩
  intro caller regs fields count bank payload tmp buf r cut place Label Prog fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity swapCapacity
  obtain ⟨dst,code,band,procedures,table⟩ := install fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity swapCapacity
  refine ⟨dst,code,band,procedures,?_⟩
  intro host wide dispatch installed
  obtain ⟨make,rates⟩ := table host wide dispatch installed
  intro D R localRoom leafRoom
  obtain ⟨closure,children⟩ := rates D R localRoom leafRoom
  refine ⟨closure,children,?_⟩
  obtain ⟨copyRoom,scalarRoom⟩ := max_le_iff.mp ((le_max_right ..).trans room)
  refine ⟨copy copyRoom make localRoom leafRoom,?_⟩
  intro stage phase afterCopy
  let i : I := (stage,phase,afterCopy)
  exact scalar i ((Finset.le_sup (f := scalarStates) (Finset.mem_univ i)).trans scalarRoom) make localRoom leafRoom

/-- All three phases see the same owner tapes, dimension words and live parent.
The header copy uses two distinct scratch tapes outside every phase arena. -/
theorem stagePhasePlacement {k T : ℕ} (tapes : Fin 3 → ℕ)
    (owner : ∀ j, Fin k ↪ Fin (tapes j)) :
    ∃ (Z : ℕ) (outer : ∀ j, Fin (tapes j+7) ↪ Fin Z) (fan : Fin k ↪ Fin Z)
      (external : Fin 7 ↪ Fin Z) (parent : Fin T ↪ Fin Z),
      (∀ j i, outer j ((owner j i).castAdd 7) = fan i) ∧
      (∀ j i, outer j (i.natAdd (tapes j)) = external i) ∧
      (∀ j i h, outer j i ≠ parent h) ∧
      ∀ j (h : Fin T) (target : Fin (tapes j)),
        [parent h,outer j (target.castAdd 7),external 4,external 5].Nodup := by
  let ports (j : Fin 3) : Fin (k+7) ↪ Fin (tapes j+7) :=
    appendPorts ((owner j).trans (Fin.castAddEmb 7)) (Fin.natAddEmb (tapes j)) (by
      intro i h eq
      have e := congrArg Fin.val eq
      change (owner j i).val = tapes j+h.val at e
      omega)
  obtain ⟨G,shared,bank,atPort,_⟩ := copyWindowBanks (fun j => tapes j+7) ports
  let arena := Fin.castAddEmb T (n := G)
  let outer := fun j => (bank j).trans arena
  let external := ((Fin.natAddEmb k (m := 7)).trans shared).trans arena
  let parent := Fin.natAddEmb G (m := T)
  have ext j (i : Fin 7) : outer j (i.natAdd (tapes j)) = external i := by
    simpa only [outer,external,ports,appendPorts,Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk,Fin.addCases_right,Fin.natAddEmb_apply]
      using congrArg arena (atPort j (i.natAdd k))
  have apart j (i : Fin (tapes j+7)) (h : Fin T) : outer j i ≠ parent h := by
    intro eq
    have e := congrArg Fin.val eq
    change (bank j i).val = G+h.val at e
    omega
  refine ⟨G+T,outer,((Fin.castAddEmb 7).trans shared).trans arena,external,parent,?_,ext,apart,?_⟩
  · intro j i
    simpa only [outer,ports,appendPorts,Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk,Fin.addCases_left,Fin.castAddEmb_apply]
      using congrArg arena (atPort j (i.castAdd 7))
  · intro j h target
    rw [← ext j 4,← ext j 5]
    have off (i : Fin 7) : target.castAdd 7 ≠ i.natAdd (tapes j) := by
      intro eq
      have e := congrArg Fin.val eq
      change target.val = tapes j+i.val at e
      omega
    simp [Ne.symm (apart j _ h), (outer j).injective.eq_iff, off,
      Fin.natAdd_inj]


/-- The exterior frame from one phase recovers the inputs to the next phase
on its own arena, including empty private tapes and the COPY scratch stack. -/
theorem stagePhaseInputs_of_frame {T Z L k : ℕ} {p r fields cut count tmp buf}
    (outer : Fin (L+7) ↪ Fin Z) (parent : Fin T ↪ Fin Z) (fan : Fin k ↪ Fin L)
    (S F : Stacks Z prime) :
    let arena := (Fin.castAddEmb 7).trans outer
    let external := (Fin.natAddEmb L).trans outer
    (∀ i j, arena i ≠ parent j) →
    StagePhaseControls p r fields cut count tmp buf parent external S →
    S.L (external 4) = [] →
    (∀ l, (∀ i, fan i ≠ l) → S.L (arena l) = [] ∧ S.R (arena l) = []) →
    (∀ z, (∀ i, arena (fan i) ≠ z) → F.L z = S.L z ∧ F.R z = S.R z) →
    StagePhaseControls p r fields cut count tmp buf parent external F ∧ F.L (external 4) = [] ∧
    ∀ l, (∀ i, fan i ≠ l) → F.L (arena l) = [] ∧ F.R (arena l) = [] := by
  intro arena external apart controls scratch empty frame
  have externalKept j := frame (external j) (fun i => outer.injective.ne (by
    intro eq
    have e := congrArg Fin.val eq
    change (fan i).val = L+j.val at e
    omega))
  refine ⟨controls.restore (fun j => frame _ (fun i => apart (fan i) j)) (fun j => (externalKept j).2),
    (externalKept 4).1.trans scratch,?_⟩
  intro l away
  obtain ⟨left,right⟩ := frame (arena l) (fun i => arena.injective.ne (away i))
  exact ⟨left.trans (empty l away).1,right.trans (empty l away).2⟩

/-- Run the two scalar phases around COPY in the common arena. The phase
invariant carries the compact owner stock and the unchanged parent tapes. -/
theorem runInstalledStagePhases {Z Q : ℕ} {U : Type} {P : Fin 3 → Type}
    (body : ∀ j, P j → Pr (P j) Z Q prime U) (phaseCode : ∀ j, Pr (P j) Z Q prime U) :
    let host := fun f : Σ j, P j => embProg id (Sigma.mk f.1) (body f.1 f.2)
    ∃ code : Pr (Σ j, P j) Z Q prime U, ∀ (stage : Fin 9) (phase : StageRun) (w B' K : ℕ),
      let V := (prime^w)^16*(B'*prime^(64*(w*64))*K)
      ∀ (fan : Fin (142081+2) ↪ Fin Z) (localCost : Fin 3 → ℕ) (time : ℕ → ℕ) (initial : Stacks Z prime),
      let moves := fun b => (List.ofFn (fun j =>
        time (phaseChildPositions.choose (stage,phase,selectedPhaseIndex b j)).val)).sum
      let copies := (List.ofFn (fun j : CopyIndex => time (copyChildPosition (stage,phase,j)).val)).sum
      let price := fun j : Fin 3 => localCost j + (if j = 1 then copies else moves (j == 2))
      let ready := fun (x : Fin 142081 → Fin V → ZMod 2) (S : Stacks Z prime) =>
        HelperFan fan x S ∧ ∀ i : Fin 142081, let k := fan (i.castAdd 2)
          cleanupWeight (S.L k) (S.R k) ≤ 2*V+4
      let frame := fun (S F : Stacks Z prime) => ∀ k, (∀ i, fan i ≠ k) →
        F.L k = S.L k ∧ F.R k = S.R k
      (∀ j x u S, ready x S → frame initial S →
        ∃ z F t y, Exec (body j) (phaseCode j) (mk u S) t (mk z F) ∧ z.user = u.user ∧
          CleanupBound S F t (price j) ∧ ready y F ∧ frame S F ∧ InvocationComponentEffect stage phase w B' K j x y) →
      ∀ x u, ready x initial →
        ∃ z F t y, Exec host code (mk u initial) t (mk z F) ∧ z.user = u.user ∧
          CleanupBound initial F t (localCost 0+(localCost 1+localCost 2)+
            ((List.range' (stageChildStart stage+runChildStart phase) Geometry.Moves.localPaid.length).map time).sum) ∧ ready y F ∧ frame initial F ∧
          BorrowedStep stage w B' K phase x y := by
  intro host
  let part := fun j => embProg id (Sigma.mk j) (phaseCode j)
  refine ⟨(part 0).seq ((part 1).seq (part 2)),?_⟩
  intro stage phase w B' K V fan localCost time initial moves copies price ready frame run
  have step (j : Fin 3) x u S (start : ready x S) (saved : frame initial S) :
      ∃ v F t y, Exec host (part j) (mk u S) t (mk v F) ∧ v.user = u.user ∧
      CleanupBound S F t (price j) ∧ ready y F ∧ frame initial F ∧ InvocationComponentEffect stage phase w B' K j x y := by
    obtain ⟨z,F,t,y,exec,user,paid,next,kept,effect⟩ := run j x (embDn id u) S start saved
    obtain ⟨v,G,placed,_,same,view,_⟩ := exec_emb (body' := host) (ι := Sigma.mk j)
      Function.injective_id (fun _ => rfl) exec u rfl S rfl
    change G = F at view
    subst G
    refine ⟨v,F,t,y,placed,same.trans user,paid,next,?_,effect⟩
    intro k away
    exact ⟨(kept k away).1.trans (saved k away).1,(kept k away).2.trans (saved k away).2⟩
  intro x u start
  obtain ⟨a,A,l,x₁,left,userA,billA,readyA,frameA,effectA⟩ := step 0 x u initial start (fun _ _ => ⟨rfl,rfl⟩)
  obtain ⟨b,D,m,x₂,copy,userB,billB,readyB,frameB,effectB⟩ := step 1 x₁ a A readyA frameA
  obtain ⟨c,F,t,y,right,userC,billC,done,frameC,effectC⟩ := step 2 x₂ b D readyB frameB
  refine ⟨c,F,_,y,left.seq (copy.seq right),userC.trans (userB.trans userA),
    ?_,done,frameC,invocationComponentEffects stage phase x x₁ x₂ y effectA effectB effectC⟩
  have children : moves false+(copies+moves true) = _ := compactInvocation_bill stage phase time
  have cost := billA.seq (billB.seq billC)
  change CleanupBound _ _ _ ((localCost 0+moves false)+((localCost 1+copies)+(localCost 2+moves true))) at cost
  rw [← children]
  convert cost using 1 <;> omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
