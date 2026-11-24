module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledStageBlocks

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance installedInvocationNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- COPY uses its lifecycle index. Each outer phase uses its scheduled MOVE index. -/
abbrev StagePhaseIndex (part : Option Bool) := Fin (match part with
  | none => Copy.lifecycles.length
  | some b => (selectedPhaseSchedule b).1.length)

noncomputable def stagePhaseChild (stage : Fin 9) (phase : StageRun) :
    (part : Option Bool) → StagePhaseIndex part → Fin nodeChildren5.length
  | none, j => copyChildPosition (stage,phase,j)
  | some b, j => phaseChildPositions.choose (stage,phase,selectedPhaseIndex b j)

def stagePhaseNumber : Option Bool → Fin 3
  | some false => 0
  | none => 1
  | some true => 2

/-- Local work of an installed phase, including its shared-owner compaction. -/
noncomputable def installedPhaseWork (N L : ℕ) (p : CutoffNodeInput) (part : Option Bool)
    (setup swaps rate basisRate : StagePhaseIndex part → ℕ) : ℕ :=
  let V := (prime^(p.w+1))^16*p.stageWidth
  let stock := 2*V+4
  let base := fun j => 2000001100*p.cells+4*(N+intervalSplitTapes+1)+2+
    rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells)
  match part, base, basisRate with
  | some b, base, basisRate =>
    let k := (selectedPhaseSchedule b).1.length
    178*k*p.cells+k*(8*p.root.width.size+6)+2+max 1 k*(300*p.cells)+
      ((List.ofFn (fun j => base j+3*stock+basisRate j*V+390+142081*(stock+14*V+19)+1)).sum+1)+4*L+1
  | none, base, basisRate =>
    let windows := List.ofFn (fun j : CopyIndex => base j+basisRate j*V+390+
      39*(75*V*142088+6)+13*(76*(Copy.lifecycles[j.val].targets.length+2)*V*142088+12)+22*V+35)
    (178*9*p.cells+9*(8*p.root.width.size+6)+2)+(2700*p.cells+(windows.sum+1))+4*L+1+
      142081*(stock+14*V+19)+1

/-- Each of the three installed programs returns the same owner and frame
invariants and charges its selected recursive children once. -/
theorem installedInvocationPhase {U K : Type} {T : ℕ} (blocks : ℕ) (stage : Fin 9) (phase : StageRun)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    (unique : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer).Nodup)
    (sourceOff : source ∉ parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer)
    {N Q : ℕ} {P : Type} {D R : ℝ} {dst : Fin (142081+2) ↪ Fin (T+N)}
    {host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U}
    (copy : CopyFanoutsOn blocks registers directory counters split source temp buffer D R dst host)
    (scalar : ∀ b, ScalarMoveBlocksOn blocks stage phase b registers directory counters split source temp buffer D R dst host)
    (part : Option Bool) :
    let caller := Fin.castAddEmb N (n := T)
    let regs := registers.trans caller
    let fields := caller ∘ directory
    let count := counters.trans caller
    let bank := split.trans caller
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    (∀ j k, bank j ≠ regs k) → (∀ j, caller source ≠ bank j) →
    ∃ (L : ℕ) (fan : Fin (142081+2) ↪ Fin L) (F : Type) (body : F → Pr F L Q prime U)
      (setup swaps rate basisRate : StagePhaseIndex part → ℕ),
    ∀ {Z : ℕ} (outer : Fin (L+7) ↪ Fin Z) (parent : Fin (T+N) ↪ Fin Z),
    let arena := (Fin.castAddEmb 7).trans outer
    let external := (Fin.natAddEmb L).trans outer
    (∀ i j, arena i ≠ parent j) →
    (∀ h l, [parent h,arena l,external 4,external 5].Nodup) →
    ∃ code : Pr F Z Q prime U,
    ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      let child := stagePhaseChild stage phase part
      (∀ j, p.cutoff < (scheduledChild prime p.node (child j)).width) →
      (∀ j, 4096*p.cutoff < 49*(nodeChildren5[(child j).val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
          D R p (child j)) →
      let V := (prime^(p.w+1))^16*p.stageWidth
      let tree := fun j => cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (child j))
      let full := fan.trans arena
      let bounded := fun S : Stacks Z prime => ∀ i : Fin 142081, let k := full (i.castAdd 2)
        cleanupWeight (S.L k) (S.R k) ≤ 2*V+4
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan full x S → bounded S →
        StagePhaseControls p r fields cut count (caller temp) (caller buffer) parent external S →
        S.L (external 4) = [] → (∀ l, (∀ i, fan i ≠ l) → S.L (arena l) = [] ∧ S.R (arena l) = []) →
        ∃ z G t y, Exec (fun j => embProg arena id (body j)) code (mk u S) t (mk z G) ∧ z.user = u.user ∧
          CleanupBound S G t (installedPhaseWork N L p part setup swaps rate basisRate+(List.ofFn tree).sum) ∧
          (HelperFan full y G ∧ bounded G) ∧
          (∀ k, (∀ i, full i ≠ k) → G.L k = S.L k ∧ G.R k = S.R k) ∧
          InvocationComponentEffect stage phase (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor (stagePhaseNumber part) x y := by
  intro caller regs fields count bank r cut bankOff payloadOff
  cases part with
  | none =>
    obtain ⟨L,fan,F,body,_,setup,swaps,rate,basisRate,target,_,build⟩ :=
      installedCopySweep blocks registers directory counters split source temp buffer unique sourceOff copy
        bankOff payloadOff stage phase
    refine ⟨L,fan,F,body,setup,swaps,rate,basisRate,?_⟩
    intro Z outer parent arena external apart distinct
    obtain ⟨code,run⟩ := build outer parent apart (fun i => distinct _ _)
    refine ⟨code,?_⟩
    intro p pos rows label hdr child active recur V tree full bounded x u S live stock controls tmp empty
    obtain ⟨z,G,t,y,exec,user,paid,out,compact,_,frame,effect⟩ :=
      run p pos rows label hdr active (fun j h => recur j (by
        change _ < 49*(nodeChildren5[(copyChildPosition (stage,phase,j)).val]*(p.w+1))
        rwa [copyChildPosition_rank stage phase.1 phase.2 j])) x u S (2*V+4) live stock controls tmp empty (stock _)
    exact ⟨z,G,t,y,exec,user,paid,⟨out,fun i => (compact i).le⟩,frame,effect⟩
  | some b =>
    obtain ⟨L,fan,F,body,target,setup,swaps,rate,basisRate,build⟩ :=
      installedScalarPhase blocks stage phase b registers directory counters split source temp buffer unique sourceOff
        (scalar b) bankOff payloadOff
    refine ⟨L,fan,F,body,setup,swaps,rate,basisRate,?_⟩
    intro Z outer parent arena external apart distinct
    obtain ⟨code,run⟩ := build outer parent apart (fun i => distinct _ _)
    refine ⟨code,?_⟩
    intro p pos rows label hdr child active recur V tree full bounded x u S live stock controls tmp empty
    obtain ⟨z,G,t,exec,user,paid,out,compact,frame⟩ :=
      run p pos rows label hdr active recur x u S live stock controls empty
    refine ⟨z,G,t,_,exec,user,paid,⟨out,compact⟩,frame,?_⟩
    cases b <;> rfl

def invocationPart (j : Fin 3) : Option Bool := if j = 1 then none else some (j == 2)

/-- Run one wide invocation from live parent controls on a single installed
dispatcher, charging the exact interval of the parent child directory. -/
theorem installedWideInvocation {U K : Type} {T : ℕ} (blocks : ℕ) (stage : Fin 9) (phase : StageRun)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    (unique : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer).Nodup)
    (sourceOff : source ∉ parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer)
    {N Q : ℕ} {P : Type} {D R : ℝ} {dst : Fin (142081+2) ↪ Fin (T+N)}
    {host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U}
    (copy : CopyFanoutsOn blocks registers directory counters split source temp buffer D R dst host)
    (scalar : ∀ b, ScalarMoveBlocksOn blocks stage phase b registers directory counters split source temp buffer D R dst host) :
    let caller := Fin.castAddEmb N (n := T)
    let regs := registers.trans caller
    let fields := caller ∘ directory
    let count := counters.trans caller
    let bank := split.trans caller
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    (∀ j k, bank j ≠ regs k) → (∀ j, caller source ≠ bank j) →
    ∃ (Z : ℕ) (fan : Fin (142081+2) ↪ Fin Z) (external : Fin 7 ↪ Fin Z) (parent : Fin (T+N) ↪ Fin Z)
      (F : Type) (body : F → Pr F Z Q prime U) (code : Pr F Z Q prime U) (L : Fin 3 → ℕ)
      (setup swaps rate basisRate : ∀ j, StagePhaseIndex (invocationPart j) → ℕ),
    (∀ i j, fan i ≠ parent j) ∧ (∀ i j, fan i ≠ external j) ∧ (∀ i j, external i ≠ parent j) ∧
    ∀ (p : CutoffNodeInput), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
      p.root.beforeH = blocks*prime^(64*p.root.width) →
      (∀ k j, bank k ≠ moveSeedHeaders r fields cut j) →
      let child := fun j => stagePhaseChild stage phase (invocationPart j)
      (∀ j i, p.cutoff < (scheduledChild prime p.node (child j i)).width) →
      (∀ j i, 4096*p.cutoff < 49*(nodeChildren5[(child j i).val]*(p.w+1)) →
        ScheduledChildCall (HeaderRowRun host (.call none) (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
          dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N))))
          D R p (child j i)) →
      let V := (prime^(p.w+1))^16*p.stageWidth
      let localCost := fun j => installedPhaseWork N (L j) p (invocationPart j) (setup j) (swaps j) (rate j) (basisRate j)
      let time := fun i : ℕ => if h : i < nodeChildren5.length then
        cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ⟨i,h⟩) else 0
      let bounded := fun S : Stacks Z prime => ∀ i : Fin 142081, let k := fan (i.castAdd 2)
        cleanupWeight (S.L k) (S.R k) ≤ 2*V+4
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan fan x S → bounded S →
        StagePhaseControls p r fields cut count (caller temp) (caller buffer) parent external S →
        S.L (external 4) = [] →
        (∀ k, (∀ i, fan i ≠ k) → (∀ i, parent i ≠ k) → (∀ i, external i ≠ k) → S.L k = [] ∧ S.R k = []) →
        ∃ z G t y, Exec body code (mk u S) t (mk z G) ∧ z.user = u.user ∧
          CleanupBound S G t (localCost 0+(localCost 1+localCost 2)+
            ((List.range' (stageChildStart stage+runChildStart phase) Geometry.Moves.localPaid.length).map time).sum) ∧
          (HelperFan fan y G ∧ bounded G) ∧
          (∀ k, (∀ i, fan i ≠ k) → G.L k = S.L k ∧ G.R k = S.R k) ∧
          BorrowedStep stage (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor phase x y := by
  classical
  intro caller regs fields count bank r cut bankOff payloadOff
  choose L owners F body setup swaps rate basisRate build using fun j =>
    installedInvocationPhase blocks stage phase registers directory counters split source temp buffer unique sourceOff
      copy scalar (invocationPart j) bankOff payloadOff
  obtain ⟨Z,outer,fan,external,parent,ownerAt,externalAt,apart,distinct⟩ :=
    stagePhasePlacement (T := T+N) L owners
  let arena := fun j => (Fin.castAddEmb 7).trans (outer j)
  have full j : (owners j).trans (arena j) = fan := Function.Embedding.ext (ownerAt j)
  have extPorts j : (Fin.natAddEmb (L j)).trans (outer j) = external := Function.Embedding.ext (externalAt j)
  have separate j i h : arena j i ≠ parent h := apart j _ h
  choose program run using fun j => build j (outer j) parent (separate j)
    (fun h l => by rw [extPorts]; exact distinct j h l)
  let placed := fun j k => embProg (arena j) id (body j k)
  obtain ⟨code,execute⟩ := runInstalledStagePhases placed program
  refine ⟨Z,fan,external,parent,Sigma F,(fun f => embProg id (Sigma.mk f.1) (placed f.1 f.2)),code,L,setup,swaps,rate,basisRate,?_,?_,?_,?_⟩
  · intro i j
    rw [← ownerAt 0 i]
    exact apart 0 _ j
  · intro i j
    rw [← ownerAt 0 i,← externalAt 0 j]
    apply (outer 0).injective.ne
    intro eq
    have e := congrArg Fin.val eq
    change (owners 0 i).val = L 0+j.val at e
    omega
  · intro i j
    rw [← externalAt 0 i]
    exact apart 0 _ j
  intro p pos rows label hdr child active recur V localCost time bounded x u initial live stock controls scratch vacant
  apply execute stage phase (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor fan localCost time initial _ x u ⟨live,stock⟩
  intro j a v S ready saved
  have empty l (off : ∀ i, owners j i ≠ l) : initial.L (arena j l) = [] ∧ initial.R (arena j l) = [] := by
    apply vacant
    · intro i
      rw [← ownerAt j i]
      exact (arena j).injective.ne (off i)
    · exact fun i => (separate j l i).symm
    · intro i
      rw [← externalAt j i]
      apply (outer j).injective.ne
      intro eq
      have e := congrArg Fin.val eq
      change L j+i.val = l.val at e
      omega
  have carry := stagePhaseInputs_of_frame (p := p) (outer j) parent (owners j) initial S (separate j)
    (extPorts j ▸ controls) (extPorts j ▸ scratch) empty (by
      intro k miss
      exact saved k (fun i => by rw [← ownerAt j i]; exact miss i))
  obtain ⟨z,G,t,y,exec,user,paid,out,frame,effect⟩ :=
    run j p pos rows label hdr (active j) (recur j) a v S (full j ▸ ready.1) (full j ▸ ready.2)
      carry.1 carry.2.1 carry.2.2
  refine ⟨z,G,t,y,exec,user,?_,full j ▸ out,full j ▸ frame,?_⟩
  · have atIndex (i : Fin nodeChildren5.length) : time i.val = cutoffTreeBudget D R p.cutoff
          (p.depth-(p.path.length+1)) (scheduledChild prime p.node i) := by simp [time,i.isLt]
    simp_rw [← atIndex] at paid
    fin_cases j <;> exact paid
  · have eq : stagePhaseNumber (invocationPart j) = j := by fin_cases j <;> rfl
    exact eq ▸ effect

end IntegerMultBounds.MathlibTM2.M6.BitNode
