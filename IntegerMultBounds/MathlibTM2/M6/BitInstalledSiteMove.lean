module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledRowSites
public import IntegerMultBounds.MathlibTM2.M6.BitParentControlSeed

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

/-- At a prepared MOVE the payload and the two variable directory words
are the only non-header tapes that can contribute more than the blank charge. -/
theorem RowMoveReady.savedStock {T p stock} {base : Fin rowT ↪ Fin T} {S : Stacks T prime}
    (ready : RowMoveReady base p stock S) (minimum : 4 ≤ stock)
    (directory : ∀ i : Fin 6, i = 3 ∨ i = 4 →
      cleanupWeight (S.L (base (rowDirectory i))) (S.R (base (rowDirectory i))) ≤ stock)
    (slots : List (Fin T)) :
    tapeCharge cleanupWeight slots S ≤ slots.length * max (600*p.cells) stock := by
  obtain ⟨controls,payload,workspace⟩ := ready
  apply controls.savedStock base slots stock
  intro k _ off
  have blank (empty : S.L k = [] ∧ S.R k = []) : cleanupWeight (S.L k) (S.R k) ≤ stock := by
    simpa [cleanupWeight,empty.1,empty.2] using minimum
  by_cases inside : k ∈ Set.range (rowSmall.trans base)
  · obtain ⟨j,rfl⟩ := inside
    have cover : ∀ j : Fin 57, (∃ i, rowParentHeaders i = rowSmall j) ∨ rowSmall j ∈ rowScratch ∨
        rowSmall j = rowSource ∨ rowSmall j = rowDirectory 3 ∨ rowSmall j = rowDirectory 4 := by decide
    rcases cover j with ⟨i,h⟩ | h | h | h | h
    · exact False.elim (off i (congrArg base h))
    · exact blank (controls.scratch _ h)
    · simpa only [Function.Embedding.trans_apply,h] using payload
    · simpa only [Function.Embedding.trans_apply,h] using directory 3 (Or.inl rfl)
    · simpa only [Function.Embedding.trans_apply,h] using directory 4 (Or.inr rfl)
  · exact blank (workspace k inside)

/-- Split a scheduled MOVE, call the fixed dispatcher, then merge its returned rows. -/
theorem installedSiteMoveSplit {U P : Type} {T Q : ℕ}
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (fixed : Fin rowT ↪ Fin T) (returned : Fin (142081+2) ↪ Fin T)
    (aux : Fin 2 ↪ Fin T) (slots : List (Fin T)) (unique : slots.Nodup) (entry route : P)
    (fixedOff : ∀ i j, fixed i ≠ base j) (returnedOff : ∀ i j, returned i ≠ base j)
    (auxOff : ∀ i j, aux i ≠ base j)
    (i : Fin nodeChildren5.length)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) :
    let regs := rowRegisters.trans base
    let fields := base ∘ rowDirectory
    let count := rowCounters.trans base
    let bank := rowSplit.trans base
    let payload := base rowSource
    let tmp := base rowTemp
    let buf := base rowBuffer
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    ∃ code : Pr P T Q prime U, ∀ host : P → Pr P T Q prime U,
      InstalledRowSite host entry route fixed returned (rowFan.trans base) out (base ∘ rowHeaders) aux slots →
      ∀ (p c : CutoffNodeInput) (child : c.node = scheduledChild prime p.node i),
      ∀ x : Fin p.cells → ZMod 2, ∀ u (S : Stacks T prime),
      RecordPayload payload (fun _ => blank) 0 x S →
      (∀ j, S.L (bank j) = []) → (∀ j, S.R (bank j) = []) →
      S.L tmp = [] → S.R tmp = [] → S.R buf = [] →
      (∀ j, S.R (count j) = []) → (S.R (r 0)).length = p.w →
      S.R (r 1) = binSyms (prime^(p.w+1)).size (prime^(p.w+1)) →
      S.R (r 2) = (Routines.hdr p.node 4).map bitSymbol →
      (∀ j : Fin 38, 3 ≤ j.val → S.R (r j) = []) →
      (∀ j, j ≠ 3 → j ≠ 4 → S.R (fields j) = (Routines.hdr (role p.node 142080) j).map bitSymbol) →
      S.R cut = binSyms c.root.width.size c.cutoff →
      let record := packedDescriptor c.node.width (CopyChildLayout.spectators c.node)
      let mass : volume prime record = p.cells := by
        rw [← scheduledChildVolume p i, ← child]
        simp only [record,volume,packedDescriptor,CopyChildLayout.spectators]
        ring
      (∀ j, S.L (fixed j) = [] ∧ S.R (fixed j) = []) → (∀ j, S.L (returned j) = [] ∧ S.R (returned j) = []) →
      (∀ j, S.L (out j) = [] ∧ S.R (out j) = []) → S.R (aux 0) = [] → S.R (aux 1) = [] →
      ∀ price, MoveRowRun host (.call entry) fixed returned c price →
      ∀ rate, tapeCharge cleanupWeight slots S ≤ rate*p.cells →
      cleanupWeight (S.L payload) (S.R payload) ≤ rate*p.cells →
      ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (price+((prime+9)*(rate+2000000000)+3*rate+2100000000+4*rowT)*p.cells) ∧
        RecordPayload payload (fun _ => blank) 0
          (Shared50RecursiveNodeRows.transpose (one_dvd record.rows) (fun j => x (j.cast mass))) F ∧
        (F.L payload).length+(F.R payload).length ≤ 298*p.cells ∧
        ∀ j, j ∉ Set.range base → j ∉ Set.range out → F.L j = S.L j ∧ F.R j = S.R j := by
  intro regs fields count bank payload tmp buf r cut
  let r₀ := Fin.castLEEmb (by decide : 38 ≤ 57)
  let f₀ := (Fin.natAddEmb 39 (m := 6)).trans (Fin.castLEEmb (by decide : 45 ≤ 57))
  let c₀ := (Fin.natAddEmb 45 (m := 9)).trans (Fin.castLEEmb (by decide : 54 ≤ 57))
  let embed := rowSmall.trans base
  have away (i j) : bank i ≠ embed j := by
    apply base.injective.ne
    intro eq
    have h := congrArg Fin.val eq
    change 57+i.val = j.val at h
    omega
  obtain ⟨prep,merge,run⟩ := scheduledMoveSplit (U := U) regs fields count bank payload tmp buf
    out (rowMergeSaved.trans base) (fun _ _ => apart _ _) i
    (fun j k => embed.injective.ne ((show ∀ j k, f₀ j ≠ r₀ k by decide) j k))
    (fun k => embed.injective.ne ((show ∀ k : Fin 39, c₀ 2 ≠ k.castLE (by decide : 39 ≤ 57) by decide) k))
    (fun j => embed.injective.ne ((show ∀ j, f₀ j ≠ c₀ 2 by decide) j))
    (fun j k => away j _) (fun j => away j _) (fun j => away j _) (fun j => away j _)
    (embed.injective.ne (by decide : (54 : Fin 57) ≠ 55))
    (fun k => ⟨embed.injective.ne ((show ∀ k : Fin 39, (54 : Fin 57) ≠ k.castLE (by decide) by decide) k),
      embed.injective.ne ((show ∀ k : Fin 39, (55 : Fin 57) ≠ k.castLE (by decide) by decide) k)⟩)
    (embed.injective.ne (by decide : (54 : Fin 57) ≠ c₀ 2)) (embed.injective.ne (by decide : (55 : Fin 57) ≠ c₀ 2))
    (embed.injective.ne (by decide : (56 : Fin 57) ≠ c₀ 2))
    (fun k => embed.injective.ne ((show ∀ k : Fin 39, (56 : Fin 57) ≠ k.castLE (by decide) by decide) k))
    ((show ([56,54,c₀ 0] : List (Fin 57)).Nodup by decide).map embed.injective)
    ((show ([rowSource,rowTemp,rowSplit (Fin.succ 0)] : List (Fin rowT)).Nodup by decide).map base.injective)
    capacity
  refine ⟨((stateMapProg id id Empty.elim prep).seq (.call route)).seq (stateMapProg id id Empty.elim merge),?_⟩
  intro host installed p c child x u S data left free tl tr br empty clock radix middle fresh inherited cutoff record mass fixedFree returnedFree outFree ht hs price worker rate savedBound payloadBound
  let copyFee := 142081*(8*c.cells+6)+1+(11+(10*c.cells.size+22))
  let fee := copyFee+(133*142080+65+142)*c.cells+(price+1+(prime+9)*(tapeCharge cleanupWeight slots S+2000000000*p.cells))+copyFee+4*(rowT+(142081+2))+1+2
  have headers : moveSeedHeaders r fields cut = base ∘ rowHeaders := by funext j; fin_cases j <;> rfl
  have headerOff k j : bank k ≠ moveSeedHeaders r fields cut j := by
    rw [headers]
    change bank k ≠ base (rowHeaders j)
    fin_cases j <;> apply away
  have stock j : cleanupWeight (S.L ((rowMergeSaved.trans base) j)) (S.R ((rowMergeSaved.trans base) j))
      ≤ cleanupWeight (S.L payload) (S.R payload) := by
    have small k : cleanupWeight (S.L (bank k)) (S.R (bank k)) ≤ cleanupWeight (S.L payload) (S.R payload) := by
      simp [cleanupWeight,left,free]
    fin_cases j <;> first | exact le_rfl | exact small _
  let privateTape := fun j => j ∉ Set.range base
  let keep := fun j => j ∉ Set.range base ∧ j ∉ Set.range out
  have split := (run host (.call route) p c child x u S data left free tl tr br empty clock radix middle fresh
    inherited cutoff headerOff privateTape
    (fun j hj => ⟨fun k eq => hj ⟨_,eq⟩,fun eq => hj ⟨_,eq.symm⟩,fun k eq => hj ⟨_,eq.symm⟩⟩)
    _ stock fee).1 keep (fun _ h => h.1)
  obtain ⟨z,F,n,exec,user,cost,result,size,restored⟩ := split (by
    intro rows a D quiet growth _ packed words clockAt cutAt clear
    have blankAt {j} (off : ∀ i, j ≠ base i) : D.L j = S.L j ∧ D.R j = S.R j :=
      quiet j (fun ⟨i,e⟩ => off i e.symm)
    have blank {j} (off : ∀ i, j ≠ base i) (h : S.L j = [] ∧ S.R j = []) :=
      And.intro ((blankAt off).1.trans h.1) ((blankAt off).2.trans h.2)
    obtain ⟨b,G,t,y,exec,user,bill,answer,effect,frame⟩ := installed c price worker rows a D packed
      (fun j => blank (fixedOff j) (fixedFree j)) (fun j => blank (returnedOff j) (returnedFree j))
      (fun j => blank (fun i => (apart i j).symm) (outFree j))
      ((blankAt (auxOff 0)).2.trans ht) ((blankAt (auxOff 1)).2.trans hs) (headers ▸ words)
    refine ⟨b,G,t,exec,user,?_,⟨y,answer,effect⟩,fun j h => frame j h.2⟩
    intro js nd
    apply (bill js nd).trans
    dsimp only [fee,copyFee]
    gcongr
    exact growth slots unique)
  have ratio : c.cells*142080 = p.cells := by rw [c.cells_share,child,scheduledChildVolume]
  have positive : 0 < p.cells := by have := p.remainderSetup_le 1; omega
  have bits : c.cells.size ≤ c.cells := Nat.size_le.mpr Nat.lt_two_pow_self
  have localBill : 2*copyFee+(133*142080+65+142)*c.cells+4*(rowT+(142081+2))+4+
      2000000000*p.cells ≤ (2100000000+4*rowT)*p.cells := by
    dsimp only [copyFee]
    have fixedCost := Nat.mul_le_mul_left (4*rowT) positive
    rw [Nat.add_mul 2100000000]
    omega
  have savedCost := Nat.mul_le_mul_left (prime+9)
    (Nat.add_le_add_right savedBound (2000000000*p.cells))
  refine ⟨z,F,n,exec,user,?_,result,size,fun j hb ho => restored j ⟨hb,ho⟩ ?_⟩
  · intro js nd
    apply (cost js nd).trans
    apply Nat.add_le_add_left
    dsimp only [fee]
    ring_nf at localBill savedCost payloadBound ⊢
    omega
  intro k eq
  have outside : ∀ l, rowMergeBank base out apart l ≠ j := by
    refine Fin.addCases (Fin.addCases (Fin.addCases ?_ ?_) ?_) ?_
    all_goals
      intro i h
      simp only [rowMergeBank,returnedMergeBank,Function.Embedding.coeFn_mk,Fin.addCases_left,
        Fin.addCases_right,childReturnFan_owner,childReturnFan_control,Function.Embedding.trans_apply] at h
      first | exact hb ⟨_,h⟩ | exact ho ⟨_,h⟩
  exact outside k eq

/-- Run the shared recursive entry from a prepared row worker. Its directory,
payload, and saved frame contribute only a fixed rate per parent cell. -/
theorem installedReadySiteMove {U P : Type} {T Q : ℕ}
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (fixed : Fin rowT ↪ Fin T) (returned : Fin (142081+2) ↪ Fin T)
    (aux : Fin 2 ↪ Fin T) (slots : List (Fin T)) (unique : slots.Nodup) (entry route : P)
    (fixedOff : ∀ i j, fixed i ≠ base j) (returnedOff : ∀ i j, returned i ≠ base j)
    (auxOff : ∀ i j, aux i ≠ base j) (i : Fin nodeChildren5.length)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) (rate : ℕ)
    (large : 600 ≤ rate) :
    ∃ code : Pr P T Q prime U, ∃ overhead : ℕ, ∀ host : P → Pr P T Q prime U,
      InstalledRowSite host entry route fixed returned (rowFan.trans base) out (base ∘ rowHeaders) aux slots →
      ∀ (p c : CutoffNodeInput) (child : c.node = scheduledChild prime p.node i),
      c.root = p.root → c.cutoff = p.cutoff →
      ∀ x : Fin p.cells → ZMod 2, ∀ u (S : Stacks T prime),
      RecordPayload (base rowSource) (fun _ => blank) 0 x S →
      RowMoveReady base p (rate*p.cells) S →
      (∀ j : Fin 6, j = 3 ∨ j = 4 →
        cleanupWeight (S.L (base (rowDirectory j))) (S.R (base (rowDirectory j))) ≤ rate*p.cells) →
      ∀ price, MoveRowRun host (.call entry) fixed returned c price →
      let record := packedDescriptor c.node.width (CopyChildLayout.spectators c.node)
      let mass : volume prime record = p.cells := by
        rw [← scheduledChildVolume p i, ← child]
        simp only [record,volume,packedDescriptor,CopyChildLayout.spectators]
        ring
      ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (price+overhead*p.cells) ∧
        RecordPayload (base rowSource) (fun _ => blank) 0
          (Shared50RecursiveNodeRows.transpose (one_dvd record.rows) (fun j => x (j.cast mass))) F ∧
        (F.L (base rowSource)).length+(F.R (base rowSource)).length ≤ 298*p.cells ∧
        ∀ j, j ∉ Set.range base → j ∉ Set.range out → F.L j = S.L j ∧ F.R j = S.R j := by
  obtain ⟨code,run⟩ := installedSiteMoveSplit (U := U) base out apart fixed returned aux slots unique
    entry route fixedOff returnedOff auxOff i capacity
  let frameRate := (slots.length+1)*rate
  refine ⟨code,(prime+9)*(frameRate+2000000000)+3*frameRate+2100000000+4*rowT,?_⟩
  intro host site p c child root cutoff x u S data ready directory price worker record mass
  obtain ⟨ctrl,stock,workspace⟩ := ready
  have outside {j} (off : ∀ k, j ≠ base k) := workspace j (fun ⟨k,e⟩ => off _ e.symm)
  have bank j : S.L (base (rowSplit j)) = [] ∧ S.R (base (rowSplit j)) = [] := by
    apply workspace
    rintro ⟨k,eq⟩
    have h := congrArg Fin.val (base.injective eq)
    change k.val = 57+j.val at h
    omega
  have scratch := ctrl.scratch
  have tmp := scratch rowTemp (by simp [parentMoveScratch])
  have buf := scratch rowBuffer (by simp [parentMoveScratch])
  have positive : 0 < p.cells := by have := p.remainderSetup_le 1; omega
  have rateBound := Nat.mul_le_mul_left rate positive
  have saved := (show RowMoveReady base p (rate*p.cells) S from ⟨ctrl,stock,workspace⟩).savedStock
    (by omega) directory slots
  rw [max_eq_right (Nat.mul_le_mul_right p.cells large)] at saved
  have scale : rate*p.cells ≤ frameRate*p.cells := by
    dsimp [frameRate]
    rw [Nat.succ_mul,Nat.add_mul]
    omega
  apply run host site p c child x u S data (fun j => (bank j).1) (fun j => (bank j).2)
    tmp.1 tmp.2 buf.2 _ ctrl.clock ctrl.radix ctrl.middle _ ctrl.inherited
    (root ▸ cutoff ▸ ctrl.stop) (fun j => outside (fixedOff j)) (fun j => outside (returnedOff j))
    (fun j => outside (fun k => (apart k j).symm)) (outside (auxOff 0)).2 (outside (auxOff 1)).2
    price worker frameRate _ (stock.trans scale)
  · intro j
    exact (scratch _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩)))).2
  · intro j hj
    let k : Fin 35 := ⟨j.val-3,by omega⟩
    have eq : k.natAdd 3 = j := Fin.ext (by change 3+(j.val-3) = j.val; omega)
    exact (scratch _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨k,congrArg _ eq⟩))).2
  · dsimp [frameRate]
    rw [Nat.succ_mul,Nat.add_mul,Nat.mul_assoc]
    omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
