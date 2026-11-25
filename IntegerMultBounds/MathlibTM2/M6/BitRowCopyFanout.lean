module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledWideNode
public import IntegerMultBounds.MathlibTM2.M6.BitInstalledCopyInterval

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

def RowCopyFanoutEffect {P U : Type} {T L Q : ℕ}
    (table : P → Pr P (((rowSwapBlock.tapes+35)+T)) Q prime U) (code : Pr P (L+2) Q prime U)
    (ports : Fin (rowSwapBlock.tapes+35) ↪ Fin (((rowSwapBlock.tapes+35)+T))) (src : Fin (((rowSwapBlock.tapes+35)+T))) (share : Fin T ↪ Fin (((rowSwapBlock.tapes+35)+T)))
    (embed : Fin (((rowSwapBlock.tapes+35)+T)) ↪ Fin L) (fan : Fin (142081+2) ↪ Fin L)
    (A B' : List (FlatCoordinateSchedule.Op 16)) (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin L)
    (b : Fin (FlatCoordinateCleanSchedule.tapeCount B') ↪ Fin L)
    (stage : Fin 9) (phase : StageRun) (j : CopyIndex) (available : Stacks T prime → Prop)
    (p : CutoffNodeInput) (price setup swaps rate basisRate : ℕ) : Prop :=
    let ext := Fin.castAddEmb 2 (n := L)
    let full := fan.trans ext
    let helper := Fin.last 142080
    let life := Copy.lifecycles[j.val]'j.isLt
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
    ∀ record dest q initial (x : Fin 142081 → Fin V → ZMod 2) u initialStacks (prepared : Stacks (L+2) prime),
        let S := embStk ext prepared
        let seed := embStk embed S
        (∀ j : Fin 2, prepared.L (j.natAdd L) = [] ∧ prepared.R (j.natAdd L) = []) →
        ready record dest q initial seed → clean seed → available (embStk share seed) →
        work A a S → work B' b S → HelperFan full x initialStacks →
        (∀ k, (∀ j, full j ≠ k) → initialStacks.L k = prepared.L k ∧ initialStacks.R k = prepared.R k) →
        cleanupWeight (initialStacks.L (full (helper.castAdd 2))) (initialStacks.R (full (helper.castAdd 2))) ≤ 2*V+4 →
        let loadCost := 75*V*142088+6
        let localCost := 76*(life.targets.length+2)*V*142088+12
        ∃ z F n out, Exec (fun j => embProg ext id (embProg embed id (table j))) code (mk u initialStacks) n (mk z F) ∧
          z.user = u.user ∧ CleanupBound initialStacks F n (price+rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)+
            basisRate*V+390+39*loadCost+13*localCost+22*V+35) ∧
          HelperFan full out F ∧ cleanupWeight (F.L (full (helper.castAdd 2))) (F.R (full (helper.castAdd 2))) = 2*V+4 ∧
          (∀ j : Fin 2, F.L (j.natAdd L) = [] ∧ F.R (j.natAdd L) = []) ∧ CopyFanoutEffect stage phase.1 phase.2 life (List.getElem_mem ..)
            (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor x out

/-- Execute the selected COPY lifecycle using the framed basis worker. -/
theorem scheduledRowCopyFanout :
    ∃ need : ℕ, ∀ {P U : Type} {T Q : ℕ}, need ≤ Q → ∀ (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entry framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entry.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (stage : Fin 9) (phase : StageRun)
    (j : CopyIndex),
    let spec := basisOccurrence (.inl j)
    let index := spec.child stage phase
    let N := rowSwapBlock.tapes+35
    let ports := Fin.castAddEmb T (n := N)
    let src := (scheduledRecordPorts ports) 24
    let share := Record.payloadBank ((scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24) (base rowSource)
    let table := fun l => embProg share id (host l)
    ∃ (A B' : List (FlatCoordinateSchedule.Op 16)) (L : ℕ) (embed : Fin (N+T) ↪ Fin L)
      (fan : Fin (142081+2) ↪ Fin L) (a : Fin (FlatCoordinateCleanSchedule.tapeCount A) ↪ Fin L)
      (b : Fin (FlatCoordinateCleanSchedule.tapeCount B') ↪ Fin L),
    let helper := Fin.last 142080
    embed src = fan (helper.castAdd 2) ∧
    (∀ k, k ≠ src → ∀ i, fan i ≠ embed k) ∧ CopyBasisSeedLayout embed fan A B' a b ∧
    ∃ (code : Pr P (L+2) Q prime U) (setup swaps rate basisRate : ℕ),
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
    RowCopyFanoutEffect table code ports src share embed fan A B' a b stage phase j available p price setup swaps rate basisRate := by
  classical
  choose A B' basis using fun j : CopyIndex => scheduledRowBasisConversion (.inl j)
  let I := Fin 9 × StageRun × CopyIndex
  choose ls rs load finish fanout using fun i : I => copyFanoutWithLoadBound i.1 i.2.1.1 i.2.1.2
    Copy.lifecycles[i.2.2.val] (List.getElem_mem ..)
  let states := fun i : I => max (max (stateCount (FlatCoordinateCleanSchedule.program (A i.2.2)))
    (stateCount (FlatCoordinateCleanSchedule.program (B' i.2.2)))) (max (ls i) (rs i))
  let q := 7+(CyclicRowCycle.states 142080+5)+4
  refine ⟨max (Finset.univ.sup states) (max (q+q) rowSwapBlock.states),?_⟩
  intro P U T Q enough host base out apart archive baseOff outOff entry framed chain stage phase j
  obtain ⟨allFit,coreFit⟩ := max_le_iff.mp enough
  obtain ⟨capacity,swapRoom⟩ := max_le_iff.mp coreFit
  intro spec index N ports src share table
  let life := Copy.lifecycles[j.val]'j.isLt
  let ix : I := (stage,phase,j)
  obtain ⟨L,embed,fan,a,b,shared,privateBank,privateA,privateB,seeds,wrap⟩ :=
    basis j host base out apart archive baseOff outOff entry framed chain capacity swapRoom stage phase
  have room : states ix ≤ Q := (Finset.le_sup (f := states) (Finset.mem_univ ix)).trans allFit
  obtain ⟨basisFit,fanFit⟩ := max_le_iff.mp room
  obtain ⟨left,right⟩ := max_le_iff.mp fanFit
  obtain ⟨qa,qb⟩ := max_le_iff.mp basisFit
  refine ⟨A j,B' j,L,embed,fan,a,b,shared,privateBank,seeds,?_⟩
  obtain ⟨convert,setup,swaps,rate,basisRate,run⟩ := wrap qa qb
  let ext := Fin.castAddEmb 2 (n := L)
  let helper := Fin.last 142080
  let window := (embProg fan Empty.elim (foreign (liftQ (load ix) left))).seq
    (convert.seq (embProg fan Empty.elim (foreign (liftQ (finish ix) right))))
  let hsrc := fan (helper.castAdd 2)
  refine ⟨(embProg ext id window).seq (compactOwner (ext hsrc) ((0 : Fin 2).natAdd L) ((1 : Fin 2).natAdd L)),setup,swaps,rate,basisRate,?_⟩
  intro p blocks pos rows label wide D R smaller available price
  have effect := run p blocks pos rows label wide D R smaller
  unfold RowCopyFanoutEffect
  intro _ full _ _ W M inst ready clean V work record dest head initial x u initialStacks prepared seeded seed preparedEmpty stored free privateReady pre post live samePrivate compact loadCost localCost
  let S := embStk ext initialStacks
  have privatePort k (outside : ∀ j, fan j ≠ k) : S.L k = seeded.L k ∧ S.R k = seeded.R k :=
    samePrivate _ (fun j => ext.injective.ne (outside j))
  have empty (j : Fin 2) : initialStacks.L (j.natAdd L) = [] ∧ initialStacks.R (j.natAdd L) = [] := by
    obtain ⟨l,r⟩ := samePrivate (j.natAdd L) (fun h eq => by
      have e := congrArg Fin.val eq
      change (fan h).val = L+j.val at e
      omega)
    exact ⟨l.trans (preparedEmpty j).1,r.trans (preparedEmpty j).2⟩
  have initialBound : cleanupWeight (S.L (embed src)) (S.R (embed src)) ≤ 2*V+4 := by
    rw [shared]
    exact compact
  let core := price+rate*(1+(setup+swaps*swapVolumeRate p.w)*p.cells)
  let budget := core+3*cleanupWeight (S.L (embed src)) (S.R (embed src))+basisRate*V+390+39*loadCost
  have positive : 0 < V := by
    rw [show V = p.cells from p.stageCells]
    exact Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _) (Nat.mul_pos p.idlePositive (by decide))
  obtain ⟨z,F,n,exec,paid,user,out,_⟩ := fanout ix fan [] (by simp) left right (fun j => embProg embed id (table j)) convert budget true
    (fun _ => False) x (Nat.pos_of_mul_pos_left positive) (embDn ext u) S live (by as_aux_lemma =>
      intro v E loaded frame growth
      have fromSeed k (outside : ∀ j, fan j ≠ k) :=
        And.intro ((frame k outside).1.trans (privatePort k outside).1)
          ((frame k outside).2.trans (privatePort k outside).2)
      have bankOK k (ne : k ≠ src) := fromSeed _ (privateBank k ne)
      have before : work (A j) a E := by
        intro k ne h
        obtain ⟨l,r⟩ := fromSeed _ (privateA k ne)
        rw [l,r]
        exact pre k ne h
      have after : work (B' j) b E := by
        intro k ne h
        obtain ⟨l,r⟩ := fromSeed _ (privateB k ne)
        rw [l,r]
        exact post k ne h
      obtain ⟨y,G,m,word,runW,same,cost,represented,read⟩ := effect
        record dest head initial _ v E seed bankOK stored free privateReady loaded before after
      refine ⟨y,G,m,word,runW,?_,same,by simpa only [basisOccurrence,HelperFan,Function.update_idem] using represented,
        by simpa only [basisOccurrence,Function.update_self] using read,fun _ h => h.elim⟩
      have loadBill := growth [embed src] (by simp)
      change 0+(cleanupWeight (E.L (embed src)) (E.R (embed src))+0) ≤
        (cleanupWeight (S.L (embed src)) (S.R (embed src))+0)+13*((14*V+14*(FlatCoordinateSchedule.bits V).length+33)*142088+6) at loadBill
      have width := FlatCoordinateDimensions.bits_length_le_twice (Nat.le_refl V) positive
      change CleanupBound E G (m+0) (budget+0)
      intro js nd
      apply (cost js nd).trans
      apply Nat.add_le_add_left
      change core+3*cleanupWeight (E.L (embed src)) (E.R (embed src))+basisRate*V+390 ≤ budget+0
      dsimp only [budget,loadCost]
      omega)
  let fee := core+basisRate*V+390+39*loadCost+13*localCost
  obtain ⟨v,G,m,runC,same,bill,liveC,stock,fresh⟩ := compactCopyFanout
    (fun j => embProg embed id (table j)) window fan helper u initialStacks fee _ empty (by
      refine ⟨z,F,n,exec,user,?_,out⟩
      have cost : CleanupBound S F n (budget+13*localCost) := by
        simpa only [workerCost,nativePrice,ite_true,List.isEmpty_nil,tapeCharge,List.map_nil,List.sum_nil,Nat.add_zero] using paid
      intro js nd
      apply (cost js nd).trans
      apply Nat.add_le_add_left
      change budget+13*localCost ≤ fee+3*cleanupWeight (S.L hsrc) (S.R hsrc)
      rw [show hsrc = embed src from shared.symm]
      dsimp only [budget,fee]
      exact le_of_eq (by ac_rfl))
  refine ⟨v,G,m,_,runC,same,?_,liveC,stock,fresh,copyFanout_effect stage phase.1 phase.2 life
    (List.getElem_mem ..) (p.w+1) ((prime^(p.w+1))^112*p.B) p.stageFactor x⟩
  intro js nd
  apply (bill js nd).trans
  apply Nat.add_le_add_left
  change fee+4*cleanupWeight (S.L hsrc) (S.R hsrc)+14*V+19 ≤ _
  rw [show hsrc = embed src from shared.symm]
  change fee+4*cleanupWeight (S.L (embed src)) (S.R (embed src))+14*V+19 ≤ fee+22*V+35
  omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
