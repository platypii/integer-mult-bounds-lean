module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledWideNode
public import IntegerMultBounds.MathlibTM2.M6.BitCompactScalarMove

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open M8.RevMachine RecursiveInterchangeLayout Certificates.PR589
open Shared50ModularControl (prime)

/-- Surround the framed MOVE by exactly its scalar prefix and suffix. The prefix
preserves the worker's private seed, and the child price enters the bill once. -/
theorem framedScalarMoveBlock (stage : Fin 9) (phase : StageRun) (afterCopy : Bool)
    (j : Fin (selectedPhaseSchedule afterCopy).1.length) :
    let i := selectedPhaseIndex afterCopy j
    let spec := basisOccurrence (.inr i)
    ∃ need : ℕ, ∀ {P U : Type} {T Q : ℕ}, need ≤ Q →
    ∀ (body : P → Pr P T Q prime U) (fan : Fin (142081+2) ↪ Fin T) (move : Pr P T Q prime U),
    ∃ (code : Pr P T Q prime U) (rate : ℕ), ∀ (w W : ℕ) [NeZero (prime^w)],
    let V := (prime^w)^16*W
    ∀ (x : Fin 142081 → Fin V → ZMod 2) u S price, 0 < V → HelperFan fan x S →
    (∀ (a : Fin 142081 → Fin V → ZMod 2) v D, HelperFan fan a D →
      (∀ k, (∀ h, fan h ≠ k) → D.L k = S.L k ∧ D.R k = S.R k) →
      (∀ k, cleanupWeight (D.L k) (D.R k) ≤ cleanupWeight (S.L k) (S.R k)+rate*V) →
      ∃ z F n y, Exec body move (mk v D) n (mk z F) ∧ z.user = v.user ∧
        CleanupBound D F n price ∧ HelperFan fan (Function.update a (spec.owner stage phase) y) F ∧
        ∀ s h, y (copyAddress.symm (AffineFieldProgram.run (selectedWord w spec.edge) s,h)) =
          a (spec.owner stage phase) (copyAddress.symm (s,h))) →
    ∃ z F n, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n (price+rate*V) ∧
      HelperFan fan (selectedMoveOutput (w := w) (W := W) stage phase afterCopy j x) F := by
  intro i spec
  let owner : Fin 661 ↪ Fin 142081 := ⟨ownerTape stage phase.1 phase.2,ownerTape_injective ..⟩
  obtain ⟨need,compile⟩ := scalarOwnerLinear owner
  refine ⟨need,?_⟩
  intro P U T Q room body fan move
  obtain ⟨allowed,lastAllowed⟩ := selectedPhaseGates afterCopy j
  obtain ⟨pre,preRate,enter⟩ := compile (U := U) room _ allowed
  obtain ⟨post,postRate,leave⟩ := compile (U := U) room _ lastAllowed
  refine ⟨(embProg fan Empty.elim pre).seq (move.seq (embProg fan Empty.elim post)),preRate+postRate,?_⟩
  intro w W inst V x u S price pos live worker
  obtain ⟨v,D,l,start,paid,user,liveA⟩ := enter pos x (embDn fan u) (embStk fan S) live
  obtain ⟨q,E,first,_,same,projection,off⟩ := exec_emb (body' := body) (ι := Empty.elim)
    fan.injective (fun g => nomatch g) start u rfl S rfl
  subst D
  obtain ⟨z,F,n,y,core,coreUser,coreCost,output,reads⟩ := worker _ q E liveA off (by
    intro k
    have h := CleanupBound.place fan off paid [k] (by simp)
    change l+ (cleanupWeight (E.L k) (E.R k)+0) ≤ (cleanupWeight (S.L k) (S.R k)+0)+preRate*V at h
    rw [Nat.add_mul]
    omega)
  have checked := Geometry.Moves.phase_checked spec.edge
    (List.mem_filter.mp (List.getElem_mem (l := Geometry.Moves.phaseEdges.filter positiveMove) i.isLt)).1
  have moved := moveOwnerEffect_of_exec owner _ i.val spec.edge checked y reads
  change HelperFan fan (Function.update _ (owner (paidRegister i.val)) y) F at output
  rw [moved] at output
  obtain ⟨v',D',t,finish,paid',user',liveB⟩ := leave pos _ (embDn fan z) (embStk fan F) output
  obtain ⟨last,G,lastRun,_,same',projection',off'⟩ := exec_emb (body' := body) (ι := Empty.elim)
    fan.injective (fun g => nomatch g) finish z rfl F rfl
  subst D'
  refine ⟨last,G,_,first.seq (core.seq lastRun),same'.trans (user'.trans (coreUser.trans (same.trans user))),?_,?_⟩
  · have total := (CleanupBound.place fan off paid).seq (coreCost.seq (CleanupBound.place fan off' paid'))
    rw [Nat.add_mul, Nat.add_left_comm price]
    exact total
  · have facts := selectedPhaseIndex_spec afterCopy j
    dsimp only [selectedMoveOutput]
    rw [← facts.1,← facts.2]
    exact liveB

/-- Run the selected scalar gates with the framed recursive basis worker on the same owner bank. -/
theorem scheduledFramedScalarMove (stage : Fin 9) (phase : StageRun) (afterCopy : Bool)
    (j : Fin (selectedPhaseSchedule afterCopy).1.length) :
    ∃ (need : ℕ) (A B' : List (FlatCoordinateSchedule.Op 16)), ∀ {P U : Type} {T Q : ℕ}, need ≤ Q → ∀ (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (swapRoom : rowSwapBlock.states ≤ Q),
    let spec := basisOccurrence (.inr (selectedPhaseIndex afterCopy j))
    let index := spec.child stage phase
    let N := rowSwapBlock.tapes+35
    let ports := Fin.castAddEmb T (n := N)
    let src := (scheduledRecordPorts ports) 24
    let share := Record.payloadBank ((scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24) (base rowSource)
    let table := fun l => embProg share id (host l)
    ∃ (L : ℕ) (embed : Fin (N+T) ↪ Fin L)
      (fan : Fin (142081+2) ↪ Fin L) (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin L)
      (b : Fin (FlatCoordinateCleanSchedule.tapeCount B') ↪ Fin L),
    let helper := spec.owner stage phase
    embed src = fan (helper.castAdd 2) ∧
    (∀ k, k ≠ src → ∀ i, fan i ≠ embed k) ∧
    (∀ k, k ≠ segmentSource A → ∀ i, fan i ≠ a k) ∧
    (∀ k, k ≠ segmentSource B' → ∀ i, fan i ≠ b k) ∧ CopyBasisSeedLayout embed fan A B' a b ∧
    (stateCount (FlatCoordinateCleanSchedule.program A) ≤ Q →
     stateCount (FlatCoordinateCleanSchedule.program B') ≤ Q →
    ∃ (code : Pr P L Q prime U) (setup swaps rate basisRate scalarRate : ℕ),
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
    let price := cutoffTreeBudget D R p.cutoff (p.depth-(p.path.length+1)) (scheduledChild prime p.node index)+
      (prime+9)*(600*p.cells)+2000001100*p.cells+3*(1192*p.cells+4)+4*T+2
    let W := p.stageWidth
    let M := prime^(p.w+1)
    let _ : NeZero M := ⟨pow_ne_zero _ Shared50ModularControl.prime_prime.ne_zero⟩
    let ready := fun (record : List (Fin (prime+4))) (dest : ℤ → Fin 4) (q : ℤ) => RecordReady (A := prime) (b := prime) (w := p.w) (W := W) (d := 16)
      (scheduledRecordPorts ports) M.size W.size record SparseRoleCircuit.encode (fun _ => blank) dest 0 q
    let clean := fun S : Stacks (((rowSwapBlock.tapes+35)+T)) prime => ∀ k : Fin (rowSwapBlock.tapes+35), 35 ≤ k.val → S.L (ports k) = [] ∧ S.R (ports k) = []
    let V := M^16*W
    let work := fun (stages : List (FlatCoordinateSchedule.Op 16)) (ports : Fin (FlatCoordinateCleanSchedule.tapeCount stages) ↪ Fin L)
      (S : Stacks L prime) => ∀ i, i ≠ segmentSource stages → ∀ h,
        (phaseBasisTapes stages (fun _ => 0 : Fin V → ZMod 2)).tape i h =
          readAt blank (S.L (ports i)) (S.R (ports i))
            (h-(phaseBasisTapes stages (fun _ => 0 : Fin V → ZMod 2)).head i)
    ∀ record dest q (initial : Fin V → ZMod 2) (x : Fin 142081 → Fin V → ZMod 2) u (S : Stacks L prime) (seed : Stacks (((rowSwapBlock.tapes+35)+T)) prime),
      (∀ k, k ≠ src → S.L (embed k) = seed.L k ∧ S.R (embed k) = seed.R k) →
      ready record dest q initial seed → clean seed → available (embStk share seed) →
      HelperFan fan x S → work A a S → work B' b S →
      let stock := cleanupWeight (S.L (embed src)) (S.R (embed src))
      ∃ z F n, Exec (fun l => embProg embed id (table l)) code (mk u S) n (mk z F) ∧
        z.user = u.user ∧ CleanupBound S F n (price+rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)+
          3*(stock+scalarRate*V)+basisRate*V+390+scalarRate*V) ∧
        HelperFan fan (selectedMoveOutput (w := p.w+1) (W := W) stage phase afterCopy j x) F) := by
  obtain ⟨need,wrap⟩ := framedScalarMoveBlock stage phase afterCopy j
  obtain ⟨A,B,basis⟩ := scheduledRowBasisConversion (.inr (selectedPhaseIndex afterCopy j))
  refine ⟨need,A,B,?_⟩
  intro P U T Q room host base out apart archive baseOff outOff entry framed chain capacity swapRoom spec index N ports src share table
  obtain ⟨L,embed,fan,a,b,shared,privateBank,privateA,privateB,layout,build⟩ :=
    basis host base out apart archive baseOff outOff entry framed chain capacity swapRoom stage phase
  refine ⟨L,embed,fan,a,b,shared,privateBank,privateA,privateB,layout,?_⟩
  intro fitsA fitsB
  obtain ⟨move,setup,swaps,rate,basisRate,run⟩ := build fitsA fitsB
  obtain ⟨code,scalarRate,block⟩ := wrap room (fun l => embProg embed id (table l)) fan move
  refine ⟨code,setup,swaps,rate,basisRate,scalarRate,?_⟩
  intro p blocks pos rows before wide D R smaller available price W M inst ready clean V work record dest q initial x u S seed seeded stored free controls live pre post stock
  have positive : 0 < V := by
    change 0 < (prime^(p.w+1))^16*p.stageWidth
    rw [p.stageCells]
    exact Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _) (Nat.mul_pos p.idlePositive (by decide))
  apply block (p.w+1) W x u S _ positive live
  intro payload v E liveE unchanged growth
  have privateSeed k ne := unchanged (embed k) (privateBank k ne)
  have basisWork stages bank (off : ∀ k, k ≠ segmentSource stages → ∀ i, fan i ≠ bank k)
      (start : work stages bank S) : work stages bank E := by
    intro k ne h
    obtain ⟨left,right⟩ := unchanged (bank k) (off k ne)
    rw [left,right]
    exact start k ne h
  obtain ⟨z,F,n,y,exec,user,paid,result,action⟩ := run p blocks pos rows before wide D R smaller
    record dest q initial payload v E seed (fun k ne =>
      ⟨(privateSeed k ne).1.trans (seeded k ne).1,(privateSeed k ne).2.trans (seeded k ne).2⟩)
    stored free controls liveE (basisWork A a privateA pre) (basisWork B b privateB post)
  refine ⟨z,F,n,y,exec,user,?_,result,action⟩
  intro js nd
  apply (paid js nd).trans
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left 3 (growth (embed src))) _) _) _) _

end IntegerMultBounds.MathlibTM2.M6.BitNode
