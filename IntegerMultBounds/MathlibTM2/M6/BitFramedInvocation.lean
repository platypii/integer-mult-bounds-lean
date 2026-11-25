module

public import IntegerMultBounds.MathlibTM2.M6.BitFramedMoveSweep
public import IntegerMultBounds.MathlibTM2.M6.BitPreparedRowCopy
public import IntegerMultBounds.MathlibTM2.M6.BitInstalledInvocation

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable def framedCopyWork (T G : ℕ) (setup swaps rate basisRate : CopyIndex → ℕ) (p : CutoffNodeInput) :=
  let V := (prime^(p.w+1))^16*p.stageWidth
  let stockLimit := 2*V+4
  let overhead := fun j : CopyIndex => (prime+9)*(600*p.cells)+2000001100*p.cells+3*(1192*p.cells+4)+4*T+2+rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells)+
      basisRate j*V+390+39*(75*V*142088+6)+13*(76*(Copy.lifecycles[j.val].targets.length+2)*V*142088+12)+22*V+35
  (((178*9*p.cells+9*(8*p.root.width.size+6)+2)+2700*p.cells)+((List.ofFn overhead).sum+1)+4*G+1+142081*(stockLimit+14*V+19)+1)

noncomputable def framedMoveWork (T G : ℕ) (b : Bool) (setup swaps rate basisRate scalarRate : Fin (selectedPhaseSchedule b).1.length → ℕ) (p : CutoffNodeInput) :=
  let V := (prime^(p.w+1))^16*p.stageWidth
  let stock := 2*V+4
  let count := (selectedPhaseSchedule b).1.length
  let overhead := fun j => (prime+9)*(600*p.cells)+2000001100*p.cells+3*(1192*p.cells+4)+4*T+2+rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells)+
      3*(stock+scalarRate j*V)+basisRate j*V+390+scalarRate j*V+142081*(stock+14*V+19)+1
  ((178*count*p.cells+count*(8*p.root.width.size+6)+2)+max 1 count*(300*p.cells)+
        ((List.ofFn overhead).sum+1)+4*G+1)

/-- All three framed components preserve the same compact owner invariant. -/
theorem framedInvocationPhase :
    ∃ need : ℕ, ∀ {P U : Type} {T Q : ℕ}, need ≤ Q → ∀ (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (stage : Fin 9) (phase : StageRun) (part : Option Bool),
    ∃ (L : ℕ) (fan : Fin (142081+2) ↪ Fin L) (F : Type) (body : F → Pr F L Q prime U)
      (work : CutoffNodeInput → ℕ),
    ∀ {Z : ℕ} (outer : Fin (L+7) ↪ Fin Z) (parent : Fin rowT ↪ Fin Z),
    let arena := (Fin.castAddEmb 7).trans outer
    let external := (Fin.natAddEmb L).trans outer
    (∀ i j, arena i ≠ parent j) →
    (∀ h l, [parent h,arena l,external 4,external 5].Nodup) →
    ∃ code : Pr F Z Q prime U,
    ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width →
      c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → c.cutoff < c.node.width →
      MoveRowRun host entry base out c (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters
    let child := stagePhaseChild stage phase part
      let V := (prime^(p.w+1))^16*p.stageWidth
      let tree := fun j => cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (child j))
      let full := fan.trans arena
      let bounded := fun S : Stacks Z prime => ∀ i : Fin 142081, let k := full (i.castAdd 2)
        cleanupWeight (S.L k) (S.R k) ≤ 2*V+4
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan full x S → bounded S →
        StagePhaseControls p r rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer parent external S →
        S.L (external 4) = [] → (∀ l, (∀ i, fan i ≠ l) → S.L (arena l) = [] ∧ S.R (arena l) = []) →
        ∃ z G t y, Exec (fun j => embProg arena id (body j)) code (mk u S) t (mk z G) ∧ z.user = u.user ∧
          CleanupBound S G t (work p+(List.ofFn tree).sum) ∧
          (HelperFan full y G ∧ bounded G) ∧
          (∀ k, (∀ i, full i ≠ k) → G.L k = S.L k ∧ G.R k = S.R k) ∧
          InvocationComponentEffect stage phase (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor (stagePhaseNumber part) x y := by
  obtain ⟨copyNeed,copy⟩ := initializedRowCopySweep
  obtain ⟨moveNeed,move⟩ := initializedFramedMoveSweep
  refine ⟨max copyNeed moveNeed,?_⟩
  intro P U T Q enough host base out apart archive baseOff outOff entry framed chain stage phase part
  cases part with
  | none =>
    obtain ⟨L,fan,F,body,a,b,c,d,build⟩ := copy ((le_max_left ..).trans enough)
      host base out apart archive baseOff outOff entry framed chain stage phase
    refine ⟨L,fan,F,body,framedCopyWork T L a b c d,?_⟩
    intro Z outer parent arena ext separate regs
    obtain ⟨code,run⟩ := build outer parent separate (fun j h => regs _ j)
    refine ⟨code,?_⟩
    intro p blocks pos rows label wide D R smaller r child V tree full bounded x u S live stock controls tmp empty
    obtain ⟨z,G,t,y,exec,user,paid,result,words,frame,effect⟩ := run p blocks pos rows label wide D R smaller
      x u S (2*V+4) stock tmp controls empty live (stock _)
    refine ⟨z,G,t,y,exec,user,paid,⟨result,?_⟩,frame,effect⟩
    intro i
    obtain ⟨hl,hr⟩ := words i
    change cleanupWeight (G.L (arena (fan (i.castAdd 2)))) (G.R (arena (fan (i.castAdd 2)))) ≤ _
    change G.L (arena (fan (i.castAdd 2))) = [] at hl
    change G.R (arena (fan (i.castAdd 2))) = List.ofFn _ at hr
    rw [hl,hr]
    simp [cleanupWeight,V,CutoffNodeInput.stageWidth]
  | some b =>
    obtain ⟨L,fan,F,body,a,c,d,e,f,build⟩ := move ((le_max_right ..).trans enough)
      host base out apart archive baseOff outOff entry framed chain stage phase b
    refine ⟨L,fan,F,body,framedMoveWork T L b a c d e f,?_⟩
    intro Z outer parent arena ext separate regs
    obtain ⟨code,run⟩ := build outer parent separate (fun j h => regs _ j)
    refine ⟨code,?_⟩
    intro p blocks pos rows label wide D R smaller r child V tree full bounded x u S live stock controls tmp empty
    obtain ⟨z,G,t,exec,user,paid,result,weight,frame⟩ := run p blocks pos rows label wide D R smaller
      (2*V+4) (Nat.le_refl _) x u S controls empty live stock
    refine ⟨z,G,t,_,exec,user,paid,⟨result,fun i => (weight i).trans (Nat.min_le_left _ _)⟩,frame,?_⟩
    cases b <;> rfl

/-- Execute the framed MOVE/COPY/MOVE invocation on its shared owner bank. -/
theorem framedWideInvocation :
    ∃ need : ℕ, ∀ {P U : Type} {T Q : ℕ}, need ≤ Q → ∀ (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (stage : Fin 9) (phase : StageRun),
    ∃ (Z : ℕ) (fan : Fin (142081+2) ↪ Fin Z) (external : Fin 7 ↪ Fin Z) (parent : Fin rowT ↪ Fin Z)
      (F : Type) (body : F → Pr F Z Q prime U) (code : Pr F Z Q prime U) (work : CutoffNodeInput → ℕ),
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
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan fan x S → bounded S →
        StagePhaseControls p r rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer parent external S →
        S.L (external 4) = [] →
        (∀ k, (∀ i, fan i ≠ k) → (∀ i, parent i ≠ k) → (∀ i, external i ≠ k) → S.L k = [] ∧ S.R k = []) →
        ∃ z G t y, Exec body code (mk u S) t (mk z G) ∧ z.user = u.user ∧
          CleanupBound S G t (work p+
            ((List.range' (stageChildStart stage+runChildStart phase) Geometry.Moves.localPaid.length).map time).sum) ∧
          (HelperFan fan y G ∧ bounded G) ∧
          (∀ k, (∀ i, fan i ≠ k) → G.L k = S.L k ∧ G.R k = S.R k) ∧
          BorrowedStep stage (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor phase x y := by
  classical
  obtain ⟨need,make⟩ := framedInvocationPhase
  refine ⟨need,?_⟩
  intro P U T Q enough host base out disjoint archive baseOff outOff entry framed chain stage phase
  choose L owners F body workPart build using fun j =>
    make enough host base out disjoint archive baseOff outOff entry framed chain stage phase (invocationPart j)
  obtain ⟨Z,outer,fan,external,parent,ownerAt,externalAt,apart,distinct⟩ :=
    stagePhasePlacement (T := rowT) L owners
  let arena := fun j => (Fin.castAddEmb 7).trans (outer j)
  have full j : (owners j).trans (arena j) = fan := Function.Embedding.ext (ownerAt j)
  have extPorts j : (Fin.natAddEmb (L j)).trans (outer j) = external := Function.Embedding.ext (externalAt j)
  have separate j i h : arena j i ≠ parent h := apart j _ h
  choose program run using fun j => build j (outer j) parent (separate j)
    (fun h l => by rw [extPorts]; exact distinct j h l)
  let placed := fun j k => embProg (arena j) id (body j k)
  obtain ⟨code,execute⟩ := runInstalledStagePhases placed program
  let localCost (p : CutoffNodeInput) j := workPart j p
  let work := fun p => localCost p 0+(localCost p 1+localCost p 2)
  refine ⟨Z,fan,external,parent,Sigma F,(fun f => embProg id (Sigma.mk f.1) (placed f.1 f.2)),code,work,
    ?_,?_,?_,?_⟩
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
  intro p blocks pos rows label wide D R smaller r V time bounded x u initial live stock controls scratch vacant
  apply execute stage phase (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor fan (localCost p) time initial _ x u ⟨live,stock⟩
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
    run j p blocks pos rows label wide D R smaller a v S (full j ▸ ready.1) (full j ▸ ready.2)
      carry.1 carry.2.1 carry.2.2
  refine ⟨z,G,t,y,exec,user,?_,full j ▸ out,full j ▸ frame,?_⟩
  · have atIndex (i : Fin nodeChildren5.length) : time i.val = cutoffTreeBudget D R p.cutoff
          (p.depth-(p.path.length+1)) (scheduledChild prime p.node i) := by simp [time,i.isLt]
    simp_rw [← atIndex] at paid
    fin_cases j <;> exact paid
  · have eq : stagePhaseNumber (invocationPart j) = j := by fin_cases j <;> rfl
    exact eq ▸ effect

end IntegerMultBounds.MathlibTM2.M6.BitNode
