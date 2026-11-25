module

public import IntegerMultBounds.MathlibTM2.M6.BitScalarMoveSequence
public import IntegerMultBounds.MathlibTM2.M6.BitInstalledCopyInterval
public import IntegerMultBounds.MathlibTM2.M6.BitFramedScalarMove

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout M8.Machine.Segments
open Certificates.PR589 Certificates.PR589.Nine
open Shared50ModularControl (prime)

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
        (∀ i : Fin 142081, cleanupWeight (F.L (fan (i.castAdd 2))) (F.R (fan (i.castAdd 2))) ≤ stock) ∧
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
    (∀ i : Fin 142081, cleanupWeight (E.L (fan (i.castAdd 2))) (E.R (fan (i.castAdd 2))) ≤ stock)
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
        (by simpa only [embStk,Function.comp_apply,atOwner] using ok.2)
      obtain ⟨z,F,exec,_,user,projection,off⟩ := exec_emb (body' := host) (ι := Sigma.mk j)
        (bank j).injective (fun _ => rfl) runW v rfl E rfl
      subst G
      refine ⟨z,F,m,y,exec,CleanupBound.place (bank j) off paid,user.trans same,⟨?_,?_⟩,act,?_⟩
      · simpa only [HelperFan,project] using out
      · intro i
        obtain ⟨hl,hr⟩ := stock i
        simp only [embStk,Function.comp_apply,atOwner] at hl hr
        rw [hl,hr]
        simpa [cleanupWeight] using fits
      · intro i ne old l outside
        obtain ⟨l₁,r₁⟩ := off _ ((apart i l outside).2 j ne.symm)
        exact ⟨l₁.trans (old l outside).1,r₁.trans (old l outside).2⟩)
    (List.finRange _) (List.nodup_finRange _)
  obtain ⟨z,F,t,y,exec,paid,same,done,steps⟩ := sweep x u S ⟨live,compact⟩ (fun j _ l outside => by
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
    let N := rowSwapBlock.tapes+35
    let ports := Fin.castAddEmb T (n := N)
    let share := Record.payloadBank ((scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24) (base rowSource)
    ∃ (G : ℕ) (fan : Fin (142081+2) ↪ Fin G) (R : Type) (body : R → Pr R G Q prime U)
      (program : Pr R G Q prime U) (setup swaps rate basisRate scalarRate : J → ℕ),
    ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
    p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
    ∀ D R : ℝ, (∀ c : CutoffNodeInput, c.node.width < p.node.width →
      c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
      c.root.beforeH = blocks*prime^(64*c.root.width) → c.cutoff < c.node.width →
      MoveRowRun host entry base out c (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
    let available := fun S : Stacks T prime =>
      MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
        rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer (embStk base S) ∧
      ∀ j, j ∉ Set.range (rowSmall.trans base) → S.L j = [] ∧ S.R j = []
    let price := fun j : J => cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node ((basisOccurrence (.inr (selectedPhaseIndex afterCopy j))).child stage phase))+
      (prime+9)*(600*p.cells)+2000001100*p.cells+3*(1192*p.cells+4)+4*T+2
    let W := p.stageWidth
    let M := prime^(p.w+1)
    let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
    let ready := fun (record : List (Fin (prime+4))) (dest : ℤ → Fin 4) (q : ℤ) => RecordReady (A := prime) (b := prime) (w := p.w) (W := W) (d := 16)
      (scheduledRecordPorts ports) M.size W.size record SparseRoleCircuit.encode (fun _ => blank) dest 0 q
    let clean := fun S : Stacks (((rowSwapBlock.tapes+35)+T)) prime => ∀ k : Fin (rowSwapBlock.tapes+35), 35 ≤ k.val → S.L (ports k) = [] ∧ S.R (ports k) = []
    let V := M^16*W
    ∀ seed record dest q initial, ready record dest q initial seed → clean seed → available (embStk share seed) →
    ∀ ownersIn, ∃ prepared : Stacks G prime, embStk fan prepared = ownersIn ∧
    ∀ stock, 2*V+4 ≤ stock →
    let bill := fun j => price j+rate j*(1+(setup j+swaps j*swapVolumeRate p.w)*p.cells)+
      3*(stock+scalarRate j*V)+basisRate j*V+390+scalarRate j*V+142081*(stock+14*V+19)+1
    ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan fan x S →
    (∀ l, (∀ i, fan i ≠ l) → S.L l = prepared.L l ∧ S.R l = prepared.R l) →
    (∀ i : Fin 142081, cleanupWeight (S.L (fan (i.castAdd 2))) (S.R (fan (i.castAdd 2))) ≤ stock) →
    ∃ z F t, Exec body program (mk u S) t (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F t ((List.ofFn bill).sum+1) ∧
      HelperFan fan (invocationPhaseOutput (w := p.w+1) (W := W) stage phase afterCopy x) F ∧
      ∀ i : Fin 142081, cleanupWeight (F.L (fan (i.castAdd 2))) (F.R (fan (i.castAdd 2))) ≤ stock := by
  classical
  obtain ⟨need,make⟩ := scheduledFramedScalarMove
  refine ⟨need,?_⟩
  intro P U T Q room host base out apart archive baseOff outOff entry framed chain stage phase afterCopy J N ports share
  choose A B L embed owners a b shared privateBank privateA privateB layout build using
    make room host base out apart archive baseOff outOff entry framed chain stage phase afterCopy
  choose code setup swaps rate basisRate scalarRate execute using build
  let ext j := Fin.castAddEmb 2 (n := L j)
  let full j := (owners j).trans (ext j)
  let table := fun l => embProg share id (host l)
  obtain ⟨G,fan,R,body,program,_,_,_,_,sweep⟩ := sharedFramedMoveWindows stage phase afterCopy
    (fun j => L j+2) full (fun _ => P) (fun j l => embProg (ext j) id (embProg (embed j) id (table l))) code
  refine ⟨G,fan,R,body,program,setup,swaps,rate,basisRate,scalarRate,?_⟩
  intro p blocks pos rows label wide D R smaller available price W M inst ready clean V seed record dest q initial stored free controls ownersIn
  choose localSeed view run using fun j => execute j p blocks pos rows label wide D R smaller seed
  obtain ⟨prepared,shared,_,windows⟩ := sweep localSeed ownersIn
  refine ⟨prepared,shared,?_⟩
  intro stock fits bill x u S live fresh bounded
  obtain ⟨z,F,t,y,exec,user,paid,result,returned,rfl⟩ := windows (p.w+1) W stock fits bill (by
    intro j data v E liveE privateSeed weight
    obtain ⟨z,F,t,exec,user,paid,result,words⟩ := run j record dest q initial data v E stock
      privateSeed stored free controls liveE weight
    exact ⟨z,F,t,_,exec,user,paid,result,words,rfl⟩) x u S live fresh bounded
  exact ⟨z,F,t,exec,user,paid,result,returned⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
