module

public import IntegerMultBounds.MathlibTM2.M6.BitScalarMoveSequence
public import IntegerMultBounds.MathlibTM2.M6.BitInstalledCopyInterval
public import IntegerMultBounds.MathlibTM2.M6.BitFramedWorkerSeed
public import IntegerMultBounds.MathlibTM2.M6.BitFramedScalarMove

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout M8.Machine.Segments
open Certificates.PR589 Certificates.PR589.Nine
open Shared50ModularControl (prime)

/-- A block may start with a looser stock allowance, while an already compact
owner retains the compact bound at the interval boundary, even for an empty interval. -/
def returnedOwnerStock (limit volume initial : ℕ) := min limit (max initial (2*volume+4))

/-- Execute the framed MOVE blocks in order, retaining compact owner stock between blocks. -/
theorem sharedFramedMoveWindows {Q : ℕ} {U : Type} (stage : Fin 9) (run : StageRun) (afterCopy : Bool) :
    let J := Fin (selectedPhaseSchedule afterCopy).1.length
    ∀ (H : J → ℕ) (owners : ∀ j, Fin (142081+2) ↪ Fin (H j)) (P : J → Type)
      (body : ∀ j, P j → Pr (P j) (H j) Q prime U) (window : ∀ j, Pr (P j) (H j) Q prime U),
    ∃ (N : ℕ) (fan : Fin (142081+2) ↪ Fin N) (R : Type) (host : R → Pr R N Q prime U)
      (code : Pr R N Q prime U) (place : ∀ j, Fin (H j) ↪ Fin N),
    (∀ j i, place j (owners j i) = fan i) ∧
    (∀ k, (∀ i, fan i ≠ k) → ∃ j l, (∀ i, owners j i ≠ l) ∧ place j l = k) ∧
    (∀ j l, (∀ i, owners j i ≠ l) →
      (∀ i, fan i ≠ place j l) ∧ ∀ m, m ≠ j → ∀ k, place m k ≠ place j l) ∧
    ∀ (seed : ∀ j, Stacks (H j) prime) (ownersIn : Stacks (142081+2) prime),
    ∃ prepared : Stacks N prime, embStk fan prepared = ownersIn ∧
    (∀ j l, (∀ i, owners j i ≠ l) → prepared.L (place j l) = (seed j).L l ∧ prepared.R (place j l) = (seed j).R l) ∧
    ∀ w W stock, 2*((prime^w)^16*W)+4 ≤ stock → ∀ (price : J → ℕ),
    let V := (prime^w)^16*W
    let X := Fin 142081 → Fin V → ZMod 2
    (∀ j (x : X) u S, HelperFan (owners j) x S →
      (∀ l, (∀ i, owners j i ≠ l) → S.L l = (seed j).L l ∧ S.R l = (seed j).R l) →
      (∀ i : Fin 142081, cleanupWeight (S.L (owners j (i.castAdd 2))) (S.R (owners j (i.castAdd 2))) ≤ stock) →
      ∃ z F t y, Exec (body j) (window j) (mk u S) t (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F t (price j) ∧ HelperFan (owners j) y F ∧
        (∀ i : Fin 142081, F.L (owners j (i.castAdd 2)) = [] ∧
          F.R (owners j (i.castAdd 2)) = List.ofFn (fun h => SparseRoleCircuit.encode (y i h))) ∧
        y = selectedMoveOutput (w := w) (W := W) stage run afterCopy j x) →
    ∀ (x : X) u S, HelperFan fan x S →
      (∀ l, (∀ i, fan i ≠ l) → S.L l = prepared.L l ∧ S.R l = prepared.R l) →
      (∀ i : Fin 142081, cleanupWeight (S.L (fan (i.castAdd 2))) (S.R (fan (i.castAdd 2))) ≤ stock) →
      ∃ z F t y, Exec host code (mk u S) t (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F t ((List.ofFn price).sum+1) ∧ HelperFan fan y F ∧
        (∀ i : Fin 142081, cleanupWeight (F.L (fan (i.castAdd 2))) (F.R (fan (i.castAdd 2))) ≤ returnedOwnerStock stock V (cleanupWeight (S.L (fan (i.castAdd 2))) (S.R (fan (i.castAdd 2))))) ∧
        y = invocationPhaseOutput (w := w) (W := W) stage run afterCopy x := by
  intro J H owners P body window
  classical
  obtain ⟨N,fan,bank,atOwner,cover,prepare,apart⟩ := copyWindowBanks H owners
  let host := fun g : (j : J) × P j => embProg (bank g.1) (Sigma.mk g.1) (body g.1 g.2)
  let placed := fun j => embProg (bank j) (Sigma.mk j) (window j)
  refine ⟨N,fan,_,host,(List.finRange _).foldr (fun j tail => (placed j).seq tail) (.act .done),bank,atOwner,cover,apart,?_⟩
  intro seed ownersIn
  obtain ⟨prepared,view,privateSeed⟩ := prepare ownersIn seed
  refine ⟨prepared,view,privateSeed,?_⟩
  intro w W stock fits price V X work x u S live fresh compact
  let saved := fun j (E : Stacks N prime) => ∀ l, (∀ i, owners j i ≠ l) →
    E.L (bank j l) = (seed j).L l ∧ E.R (bank j l) = (seed j).R l
  let ready := fun (x : X) (E : Stacks N prime) => HelperFan fan x E ∧
    (∀ i : Fin 142081, cleanupWeight (E.L (fan (i.castAdd 2))) (E.R (fan (i.castAdd 2))) ≤ returnedOwnerStock stock V (cleanupWeight (S.L (fan (i.castAdd 2))) (S.R (fan (i.castAdd 2)))))
  let effect := fun (j : J) (x y : X) => y = selectedMoveOutput (w := w) (W := W) stage run afterCopy j x
  let trace := fun (ls : List J) (x y : X) => ls.foldr (fun i next a =>
    ∃ b, effect i a b ∧ next b) (fun a => a = y) x
  have project j (E : Stacks N prime) : embStk (owners j) (embStk (bank j) E) = embStk fan E := by
    simp only [embStk,Function.comp_def,atOwner]
  have sweep := scheduledWindows_exec true host effect trace (fun _ => rfl)
    (fun _ _ _ y _ e tail => ⟨y,e,tail⟩) ready saved price placed (fun _ => 0) (by
      intro j data v E ok initial
      obtain ⟨q,G,m,y,runW,same,paid,out,stock,act⟩ := work j data (embDn (bank j) v) (embStk (bank j) E)
        (by simpa only [HelperFan,project] using ok.1) initial
        (fun i => by simpa only [embStk,Function.comp_apply,atOwner] using (ok.2 i).trans (Nat.min_le_left _ _))
      obtain ⟨z,F,exec,_,user,projection,off⟩ := exec_emb (body' := host) (ι := Sigma.mk j)
        (bank j).injective (fun _ => rfl) runW v rfl E rfl
      subst G
      refine ⟨z,F,m,y,exec,CleanupBound.place (bank j) off paid,user.trans same,⟨?_,?_⟩,act,?_⟩
      · simpa only [HelperFan,project] using out
      · intro i
        obtain ⟨hl,hr⟩ := stock i
        simp only [embStk,Function.comp_apply,atOwner] at hl hr
        rw [hl,hr]
        rw [show cleanupWeight [] (List.ofFn (fun h => SparseRoleCircuit.encode (a := prime) (y i h))) = 2*V+4 by simp [cleanupWeight,V]]
        exact le_min fits (Nat.le_max_right _ _)
      · intro i ne old l outside
        obtain ⟨l₁,r₁⟩ := off _ ((apart i l outside).2 j ne.symm)
        exact ⟨l₁.trans (old l outside).1,r₁.trans (old l outside).2⟩)
    (List.finRange _) (List.nodup_finRange _)
  obtain ⟨z,F,t,y,exec,paid,same,done,steps⟩ := sweep x u S ⟨live,fun i => le_min (compact i) (Nat.le_max_left _ _)⟩ (fun j _ l outside => by
    obtain ⟨l₁,r₁⟩ := fresh _ (apart j l outside).1
    exact ⟨l₁.trans (privateSeed j l outside).1,r₁.trans (privateSeed j l outside).2⟩)
  exact ⟨z,F,t,y,exec,same,by simpa only [List.ofFn_eq_map,Nat.add_zero,workerCost,ite_true] using paid,done.1,done.2,
    ((invocationPhaseOutput_fold stage run afterCopy x (fun a => a = y)).mp (by simpa only [InvocationPhaseTrace] using steps)).symm⟩

/-- Execute the selected interval using the framed recursive workers and a common record seed. -/
theorem preparedFramedMoveSweep :
    ∃ need : ℕ, ∀ {P U : Type} {T Q : ℕ}, need ≤ Q → ∀ (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (stage : Fin 9) (phase : StageRun) (afterCopy : Bool),
    let J := Fin (selectedPhaseSchedule afterCopy).1.length
    ∃ (G : ℕ) (fan : Fin (142081+2) ↪ Fin G) (R : Type) (body : R → Pr R G Q prime U)
      (program : Pr R G Q prime U) (loader : Pr Empty (G+7) Q prime U) (target : J × Fin 8 ↪ Fin G) (setup swaps rate basisRate scalarRate : J → ℕ),
    (∀ i h, fan h ≠ target i) ∧
    ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width →
      c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → c.cutoff < c.node.width →
      MoveRowRun host entry base out c (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let price := fun j : J => cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ((basisOccurrence (.inr (selectedPhaseIndex afterCopy j))).child stage phase))+
      (prime+9)*(600*p.cells)+2000001100*p.cells+3*(1192*p.cells+4)+4*T+2
    let W := p.stageWidth
    let M := prime^(p.w+1)
    let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
    let V := M^16*W
    ∀ caller : Stacks rowT prime, MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
      rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer caller →
    ∀ ownersIn, ∃ prepared image : Stacks G prime, PhaseSeedExec loader fan (selectedPhaseSchedule afterCopy).1.length p image ∧
    embStk fan prepared = ownersIn ∧
    (∀ i, image.R (target i) = [] ∧ prepared.R (target i) = caller.R
      (parentMoveHeaders ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters) rowDirectory (rowRegisters 38) i.2)) ∧
    (∀ k, (∀ h, fan h ≠ k) → image.L k = prepared.L k ∧ ((∀ i, target i ≠ k) → image.R k = prepared.R k)) ∧
    ∀ stock, 2*V+4 ≤ stock →
    let bill := fun j => price j+rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells)+
      3*(stock+scalarRate j*V)+basisRate j*V+390+scalarRate j*V+142081*(stock+14*V+19)+1
    ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan fan x S →
    (∀ l, (∀ i, fan i ≠ l) → S.L l = prepared.L l ∧ S.R l = prepared.R l) →
    (∀ i : Fin 142081, cleanupWeight (S.L (fan (i.castAdd 2))) (S.R (fan (i.castAdd 2))) ≤ stock) →
    ∃ z F t, Exec body program (mk u S) t (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F t ((List.ofFn bill).sum+1) ∧
      HelperFan fan (invocationPhaseOutput (w := p.w+1) (W := W) stage phase afterCopy x) F ∧
      ∀ i : Fin 142081, cleanupWeight (F.L (fan (i.castAdd 2))) (F.R (fan (i.castAdd 2))) ≤ returnedOwnerStock stock V (cleanupWeight (S.L (fan (i.castAdd 2))) (S.R (fan (i.castAdd 2)))) := by
  classical
  obtain ⟨need,make⟩ := scheduledFramedScalarMove
  refine ⟨need,?_⟩
  intro P U T Q room host base out apart archive baseOff outOff entry framed chain stage phase afterCopy J
  let N := rowSwapBlock.tapes+35
  let share := Record.payloadBank ((scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24) (base rowSource)
  choose A B L embed owners a b shared privateBank privateA privateB layout build using
    make room host base out apart archive baseOff outOff entry framed chain stage phase afterCopy
  choose writer owned compile using build
  choose code setup swaps rate basisRate scalarRate execute using compile
  let ext j := Fin.castAddEmb 2 (n := L j)
  let full j := (owners j).trans (ext j)
  let table := fun l => embProg share id (host l)
  obtain ⟨G,fan,R,body,program,place,_,cover,apartWindows,sweep⟩ := sharedFramedMoveWindows stage phase afterCopy
    (fun j => L j+2) full (fun _ => P) (fun j l => embProg (ext j) id (embProg (embed j) id (table l))) code
  obtain ⟨loader,load⟩ := allocatedPhaseSeed (Q := Q) (U := U) (fun j => L j+2)
    (fun j => (((Fin.castAddEmb T (n := N)).trans (embed j)).trans (ext j))) writer full owned fan place cover apartWindows
  let header := parentMoveHeaders ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters) rowDirectory (rowRegisters 38)
  let localHeader (j : J) h := ext j (embed j ((base (header h)).natAdd N))
  have privateHeader (j : J) h (k : Fin (142081+2)) : full j k ≠ localHeader j h := by
    apply (ext j).injective.ne
    apply privateBank j
    intro eq
    have e := congrArg Fin.val eq
    change rowSwapBlock.tapes+35+_ = 24 at e
    omega
  have inject : Function.Injective header := List.nodup_ofFn.mp (by decide : (List.ofFn header).Nodup)
  let target : J × Fin 8 ↪ Fin G := ⟨fun i => place i.1 (localHeader i.1 i.2),by
    rintro ⟨j,h⟩ ⟨m,l⟩ eq
    by_cases same : j = m
    · subst m
      exact congrArg (Prod.mk j) (inject (base.injective ((Fin.natAddEmb N).injective
        ((embed j).injective ((ext j).injective ((place j).injective eq)))) ))
    · exact ((apartWindows m _ (privateHeader m l)).2 j same _ eq).elim⟩
  refine ⟨G,fan,R,body,program,loader,target,setup,swaps,rate,basisRate,scalarRate,
    fun i => (apartWindows i.1 _ (privateHeader i.1 i.2)).1,?_⟩
  intro p blocks pos rows label wide D R smaller price W M inst V caller callerReady ownersIn
  obtain ⟨parent,clockEq,parentReady,onRecord,_,stored,free,controls⟩ := framedRowWorkerSeed base p caller callerReady
  let record := binSyms (A := prime) p.root.width.size p.cutoff
  let X := moveRecordSeed p.w W record [] []
  let seed : Stacks (N+T) prime := ⟨parent.inp,parent.out,Fin.addCases X.L parent.L,Fin.addCases X.R parent.R⟩
  choose localSeed view matchSeed run using fun j => execute j p blocks pos rows label wide D R smaller seed
  obtain ⟨prepared,shared,atPrepared,windows⟩ := sweep localSeed ownersIn
  let written := fun j => (writer j).seed p.w W record
  obtain ⟨image,_,atSeed,_⟩ := sweep written ownersIn
  let extra := fun k : Fin (N+T) => ∃ h, (base (header h)).natAdd N = k
  have unused (k : Fin (N+T)) (off : ∀ i : Fin N, i.castAdd T ≠ k) :
      seed.L k = [] ∧ (¬extra k → seed.R k = []) := by
    revert off
    refine Fin.addCases (fun i off => (off i rfl).elim) (fun l _ => ?_) k
    have free (miss : ∀ h, base (header h) ≠ l) := parentReady.2 l miss
    have left : parent.L l = [] := by
      by_cases hit : ∃ h, base (header h) = l
      · obtain ⟨h,rfl⟩ := hit
        exact parentReady.1.left h
      · exact (free (fun h eq => hit ⟨h,eq⟩)).1
    refine ⟨by simpa [seed] using left,fun miss => ?_⟩
    simpa [seed] using (free (fun h eq => miss ⟨h,congrArg (Fin.natAdd N) eq⟩)).2
  have agrees j := matchSeed j record extra onRecord unused
  refine ⟨prepared,image,load p image atSeed,shared,?_,?_,?_⟩
  · rintro ⟨j,h⟩
    refine ⟨(atSeed j _ (privateHeader j h)).2.trans ?_,(atPrepared j _ (privateHeader j h)).2.trans ?_⟩
    · apply (agrees j _).2.2 ⟨_,⟨h,rfl⟩,rfl⟩
      intro k eq
      have e := congrArg Fin.val ((embed j).injective ((ext j).injective eq))
      change k.val = N+_ at e
      omega
    · apply (congrArg (fun E : Stacks (N+T) prime => E.R ((base (header h)).natAdd N)) (view j)).trans
      simp only [seed,Fin.addCases_right]
      fin_cases h
      · exact clockEq
      · exact parentReady.1.radix.trans callerReady.radix.symm
      · exact parentReady.1.middle.trans callerReady.middle.symm
      · exact parentReady.1.stop.trans callerReady.stop.symm
      · exact (parentReady.1.inherited 0 (by decide) (by decide)).trans (callerReady.inherited 0 (by decide) (by decide)).symm
      · exact (parentReady.1.inherited 1 (by decide) (by decide)).trans (callerReady.inherited 1 (by decide) (by decide)).symm
      · exact (parentReady.1.inherited 2 (by decide) (by decide)).trans (callerReady.inherited 2 (by decide) (by decide)).symm
      · exact (parentReady.1.inherited 5 (by decide) (by decide)).trans (callerReady.inherited 5 (by decide) (by decide)).symm
  · intro k off
    obtain ⟨j,l,priv,rfl⟩ := cover k off
    obtain ⟨ll,rr⟩ := atSeed j l priv
    obtain ⟨pl,pr⟩ := atPrepared j l priv
    obtain ⟨same,diff,_⟩ := agrees j l
    refine ⟨ll.trans (same.trans pl.symm),fun miss => rr.trans ((diff ?_).trans pr.symm)⟩
    rintro _ ⟨h,rfl⟩ eq
    exact miss (j,h) (congrArg (place j) eq)
  intro stock fits bill x u S live fresh bounded
  obtain ⟨z,F,t,y,exec,user,paid,result,returned,rfl⟩ := windows (p.w+1) W stock fits bill (by
    intro j data v E liveE privateSeed weight
    obtain ⟨z,F,t,exec,user,paid,result,words⟩ := run j record (fun _ => blank) 0 (fun _ => 0) data v E stock
      privateSeed stored free controls liveE weight
    exact ⟨z,F,t,_,exec,user,paid,result,words,rfl⟩) x u S live fresh bounded
  exact ⟨z,F,t,exec,user,paid,result,returned⟩

/-- Install, execute and release either framed MOVE interval on a caller arena. -/
theorem initializedFramedMoveSweep :
    ∃ need : ℕ, ∀ {P U : Type} {T Q : ℕ}, need ≤ Q → ∀ (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (stage : Fin 9) (phase : StageRun) (afterCopy : Bool),
    let J := Fin (selectedPhaseSchedule afterCopy).1.length
    ∃ (G : ℕ) (fan : Fin (142081+2) ↪ Fin G) (R : Type) (body : R → Pr R G Q prime U)
      (setup swaps rate basisRate scalarRate : J → ℕ),
    ∀ {Z : ℕ} (outer : Fin (G+7) ↪ Fin Z) (parent : Fin rowT ↪ Fin Z),
    let arena := (Fin.castAddEmb 7).trans outer
    let ext := (Fin.natAddEmb G).trans outer
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters
    let header := parentMoveHeaders r rowDirectory (rowRegisters 38)
    (∀ l j, arena l ≠ parent j) →
    (∀ j h, [parent (header h),arena j,ext 4,ext 5].Nodup) →
    let machine := fun i => embProg arena id (body i)
    ∃ sweepCode : Pr R Z Q prime U,
    ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width →
      c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → c.cutoff < c.node.width →
      MoveRowRun host entry base out c (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let childCost := fun j : J => cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node (phaseChildPositions.choose (stage,phase,selectedPhaseIndex afterCopy j)))
    let W := p.stageWidth
    let M := prime^(p.w+1)
    let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
    let V := M^16*W
    ∀ stock, 2*V+4 ≤ stock →
    let count := (selectedPhaseSchedule afterCopy).1.length
    let overhead := fun j => (prime+9)*(600*p.cells)+2000001100*p.cells+3*(1192*p.cells+4)+4*T+2+rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells)+
      3*(stock+scalarRate j*V)+basisRate j*V+390+scalarRate j*V+142081*(stock+14*V+19)+1
    ∀ (x : Fin 142081 → Fin V → ZMod 2) u S,
    StagePhaseControls p r rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer parent ext S →
    (∀ l, (∀ h, fan h ≠ l) → S.L (arena l) = [] ∧ S.R (arena l) = []) →
    HelperFan (fan.trans arena) x S →
    (∀ i : Fin 142081, cleanupWeight (S.L (arena (fan (i.castAdd 2)))) (S.R (arena (fan (i.castAdd 2)))) ≤ stock) →
    ∃ z F t, Exec machine sweepCode (mk u S) t (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F t ((178*count*p.cells+count*(8*p.root.width.size+6)+2)+max 1 count*(300*p.cells)+
        ((List.ofFn overhead).sum+1)+4*G+1+(List.ofFn childCost).sum) ∧
      HelperFan (fan.trans arena) (invocationPhaseOutput (w := p.w+1) (W := W) stage phase afterCopy x) F ∧
      (∀ i : Fin 142081, cleanupWeight (F.L (arena (fan (i.castAdd 2)))) (F.R (arena (fan (i.castAdd 2)))) ≤ returnedOwnerStock stock V (cleanupWeight (S.L (arena (fan (i.castAdd 2)))) (S.R (arena (fan (i.castAdd 2)))))) ∧
      ∀ k, (∀ h, arena (fan h) ≠ k) → F.L k = S.L k ∧ F.R k = S.R k := by
  classical
  obtain ⟨need,make⟩ := preparedFramedMoveSweep
  refine ⟨need,?_⟩
  intro P U T Q room host base out apart archive baseOff outOff entry framed chain stage phase afterCopy J
  obtain ⟨G,fan,R,body,program,writer,target,setup,swaps,rate,basisRate,scalarRate,privateSlot,sweep⟩ :=
    make room host base out apart archive baseOff outOff entry framed chain stage phase afterCopy
  refine ⟨G,fan,R,body,setup,swaps,rate,basisRate,scalarRate,?_⟩
  intro Z outer parent arena ext r header separate regs machine
  obtain ⟨loader,load⟩ := initializeWindowBanks machine outer parent writer fan r rowDirectory
    (rowRegisters 38) rowCounters rowTemp rowBuffer target privateSlot separate (fun i => regs _ _)
  obtain ⟨release,clear⟩ := releaseWindowBank machine arena fan
  refine ⟨(loader.seq (embProg arena id program)).seq release,?_⟩
  intro p blocks pos rows label wide D R smaller childCost W M inst V stock fits count overhead x u S controls vacant live bounded
  let price := fun j : J => cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ((basisOccurrence (.inr (selectedPhaseIndex afterCopy j))).child stage phase))+
      (prime+9)*(600*p.cells)+2000001100*p.cells+3*(1192*p.cells+4)+4*T+2
  let bill := fun j => price j+rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells)+
      3*(stock+scalarRate j*V)+basisRate j*V+390+scalarRate j*V+142081*(stock+14*V+19)+1
  obtain ⟨prepared,image,init,_,headers,compatible,run⟩ := sweep p blocks pos rows label wide D R smaller
    (embStk parent S) controls.controls (embStk (fan.trans arena) S)
  obtain ⟨v,E,m,start,user,paid,loaded,held⟩ := load p image prepared init compatible (fun i => (headers i).1)
    u S controls.controls (fun i => (headers i).2) controls.modulus controls.spectator controls.unit controls.atom
    controls.temp controls.saved controls.cutoff vacant
  have kept h := held (arena (fan h)) (fun l priv => arena.injective.ne (priv h).symm)
  have data : HelperFan fan x (embStk arena E) := by
    intro h z
    obtain ⟨hl,hr⟩ := kept h
    simpa only [embStk,Function.comp_apply,Function.Embedding.trans_apply,hl,hr] using live h z
  obtain ⟨q,Y,t,core,same,cost,output,weight⟩ := run stock fits x (embDn arena v) (embStk arena E)
    data loaded (fun i => by
      change cleanupWeight (E.L _) (E.R _) ≤ _
      rw [(kept _).1,(kept _).2]
      exact bounded i)
  obtain ⟨z,F,placed,_,zu,projection,frame⟩ := exec_emb (body' := machine) (ι := id) arena.injective
    (fun _ => rfl) core v rfl E rfl
  subst Y
  rw [controls.cutoff,length_binSyms] at paid
  have outside k (off : ∀ i, arena i ≠ k) : F.L k = S.L k ∧ F.R k = S.R k := by
    obtain ⟨l,r⟩ := frame k off
    obtain ⟨ll,rr⟩ := held k (fun i _ => off i)
    exact ⟨l.trans ll,r.trans rr⟩
  obtain ⟨last,final,n,finish,lastUser,charged,owners,restored⟩ := clear z S F _ _
    (paid.seq (CleanupBound.place arena frame cost)) vacant outside
  refine ⟨last,final,_,(start.seq placed).seq finish,lastUser.trans (zu.trans (same.trans user)),?_,?_,?_,restored⟩
  · have split : (List.ofFn bill).sum = (List.ofFn childCost).sum + (List.ofFn overhead).sum := by
      simp only [List.sum_ofFn,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [bill,price,childCost,overhead,Nat.add_assoc]
      rfl
    have reorder (a b c d : ℕ) : a+(b+c+1)+d+1 = a+(c+1)+d+1+b := by omega
    change CleanupBound _ _ _ (_+((List.ofFn bill).sum+1)+4*G+1) at charged
    rw [split,reorder] at charged
    exact charged
  · intro h w
    obtain ⟨l,r⟩ := owners h
    simpa only [embStk,Function.comp_apply,Function.Embedding.trans_apply,l,r] using output h w
  · intro i
    rw [(owners _).1,(owners _).2]
    have limit := weight i
    change cleanupWeight (F.L _) (F.R _) ≤ returnedOwnerStock stock V (cleanupWeight (E.L _) (E.R _)) at limit
    rw [(kept _).1,(kept _).2] at limit
    exact limit

end IntegerMultBounds.MathlibTM2.M6.BitNode
