module

public import IntegerMultBounds.MathlibTM2.M6.BitFramedNodeEndpoint

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

/-- Suspend every caller tape outside the recursive input and output banks.
The return needs only the output bank empty and restores the complete exterior. -/
theorem frameRecursiveRow {T Q : ℕ} {P U : Type} (base : Fin rowT ↪ Fin T)
    (out : Fin (142081+2) ↪ Fin T) (entry : P) :
    ∃ (k : ℕ) (ports : Fin k ↪ Fin T),
    let slots := frameSlots ports
    (∀ j, j ∈ slots ↔ j ∉ Set.range base ∧ j ∉ Set.range out) ∧
    ∀ label : Fin k × Bool → P,
    let child : Pr P T Q prime U := ((.call entry) : Pr P T Q prime U).seq (clearWorkTapes slots)
    ∀ host : P → Pr P T Q prime U, (∀ f, host (label f) = frameProcedure ports label child f) →
    ∀ (p : CutoffNodeInput) price, MoveRowRun host (.call entry) base out p price →
    ∀ (x : Fin 142081 → Fin p.cells → ZMod 2) u S,
    (∀ i, S.L (out i) = [] ∧ S.R (out i) = []) →
    ParentStageWords (fun i => base (rowFan (i.castAdd 2))) (rowFan.trans base) p.cells x S →
    (∀ j, S.R (base (rowHeaders j)) = nodeSeedWords p j) →
    (S.R (base (rowCompare 0))).length = p.w →
    S.R (base (rowCompare 1)) = binSyms p.root.width.size p.cutoff →
    (∀ j : Fin 10, 2 ≤ j.val → S.R (base (rowCompare j)) = []) →
    ∃ z F n, Exec host (frameEntry label child k le_rfl) (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n (price+1+(prime+9)*tapeCharge cleanupWeight slots S) ∧
      (∃ y, ParentStageWords (fun i => out (i.castAdd 2)) out p.cells y F ∧ packedChildOutput (p.w+1) p.cells x y) ∧
      ∀ j, j ∉ Set.range base → j ∉ Set.range out → F.L j = S.L j ∧ F.R j = S.R j := by
  classical
  let saved (j : Fin T) := j ∉ Set.range base ∧ j ∉ Set.range out
  let number := Fintype.equivFin {j // saved j}
  let ports := number.symm.toEmbedding.trans (Function.Embedding.subtype saved)
  refine ⟨_,ports,?_⟩
  intro slots
  have covers j : j ∈ slots ↔ saved j := by
    rw [mem_frameSlots]
    exact ⟨fun ⟨i,eq⟩ => eq ▸ (number.symm i).property,fun h => ⟨number ⟨j,h⟩,by simp [ports]⟩⟩
  refine ⟨covers,?_⟩
  intro label child host installed p price run x u S blankOut rows words clock cut clear
  have chain : SuspendedBank host child slots (frameEntry label child _ le_rfl) := by
    simpa only [slots,frameSlots,List.map_reverse,List.map_map,Function.comp_def] using
      frameProcedure_installed ports label child host installed _ le_rfl
  have baseOff i : base i ∉ slots := fun h => ((covers _).mp h).1 ⟨i,rfl⟩
  have outOff i : out i ∉ slots := fun h => ((covers _).mp h).2 ⟨i,rfl⟩
  obtain ⟨z,F,n,exec,user,bill,answer,rest⟩ := HeaderRowRunFrom.suspend (slots := slots) (frameSlots_nodup ports) chain run
    (fun i => baseOff _) outOff (fun i => baseOff _) (fun i => baseOff _) x u S (by
      intro j off
      by_cases mem : j ∈ Set.range out
      · obtain ⟨i,rfl⟩ := mem
        simpa [clearSlots,replaceBank,outOff] using blankOut i
      · simp [clearSlots,replaceBank,(covers j).mpr ⟨off,mem⟩]) rows words clock cut clear
  refine ⟨z,F,n,exec,user,?_,answer,fun j hb ho => rest j ((covers j).mpr ⟨hb,ho⟩)⟩
  intro js nd
  apply (bill js nd).trans
  apply Nat.add_le_add_left
  have charge (xs : List (Fin T)) : 4*xs.length+(prime+8)*(xs.map (fun j => (S.L j).length+(S.R j).length+2)).sum ≤
      (prime+9)*tapeCharge cleanupWeight xs S := by
    induction xs with
    | nil => simp [tapeCharge]
    | cons j xs ih =>
      have hl := Nat.mul_le_mul (show prime+8 ≤ prime+9 by omega) (show (S.L j).length ≤ 4*(S.L j).length by omega)
      have hr := Nat.mul_le_mul (show prime+8 ≤ prime+9 by omega) (show (S.R j).length ≤ 2*(S.R j).length by omega)
      simp only [List.length_cons,List.map_cons,List.sum_cons,tapeCharge,cleanupWeight,Nat.mul_add] at *
      omega
  have h := charge slots
  omega

/-- Route packed input and output between a call site and the dispatcher's fixed
banks. Header setup precedes this operation. All tapes outside the fixed banks
and the call site's result are restored. -/
theorem routeRecursiveRows {T Q : ℕ} {P U : Type} (base : Fin rowT ↪ Fin T)
    (out src dst : Fin (142081+2) ↪ Fin T) (tmp saved : Fin T) (entry : P)
    (inputApart : ∀ i j, base (rowFan i) ≠ src j)
    (outputApart : ∀ i j, dst i ≠ out j) (dstOff : ∀ i j, dst i ≠ base j)
    (banks : ∀ i j, base i ≠ out j)
    (auxBase : ∀ j, base j ≠ tmp ∧ base j ≠ saved) (auxOut : ∀ j, out j ≠ tmp ∧ out j ≠ saved)
    (auxDst : ∀ j, dst j ≠ tmp ∧ dst j ≠ saved)
    (inputPorts : ∀ i, [src i,base (rowFan i),tmp,saved].Nodup)
    (outputPorts : ∀ i, [out i,dst i,tmp,saved].Nodup) :
    ∃ (k : ℕ) (ports : Fin k ↪ Fin T), ∀ label : Fin k × Bool → P,
    let slots := frameSlots ports
    let child : Pr P T Q prime U := ((.call entry) : Pr P T Q prime U).seq (clearWorkTapes slots)
    ∀ host : P → Pr P T Q prime U, (∀ f, host (label f) = frameProcedure ports label child f) →
    ∃ code : Pr P T Q prime U, ∀ (p : CutoffNodeInput) price, MoveRowRun host (.call entry) base out p price →
    ∀ x u S, ParentStageWords (fun i => src (i.castAdd 2)) src p.cells x S →
    (∀ i, S.L (base (rowFan i)) = [] ∧ S.R (base (rowFan i)) = []) →
    (∀ i, S.L (out i) = [] ∧ S.R (out i) = []) → (∀ i, S.L (dst i) = [] ∧ S.R (dst i) = []) →
    S.R tmp = [] → S.R saved = [] →
    (∀ j, S.R (base (rowHeaders j)) = nodeSeedWords p j) →
    (S.R (base (rowCompare 0))).length = p.w → S.R (base (rowCompare 1)) = binSyms p.root.width.size p.cutoff →
    (∀ j : Fin 10, 2 ≤ j.val → S.R (base (rowCompare j)) = []) →
    let copyFee := 142081*(8*p.cells+6)+1+(11+(10*p.cells.size+22))
    ∃ z F n y, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n (copyFee+(price+1+(prime+9)*tapeCharge cleanupWeight slots S)+copyFee) ∧
      ParentStageWords (fun i => dst (i.castAdd 2)) dst p.cells y F ∧ packedChildOutput (p.w+1) p.cells x y ∧
      ∀ j, j ∉ Set.range base → j ∉ Set.range out → j ∉ Set.range dst → F.L j = S.L j ∧ F.R j = S.R j := by
  obtain ⟨k,ports,covers,frame⟩ := frameRecursiveRow (Q := Q) (U := U) base out entry
  refine ⟨k,ports,?_⟩
  intro label slots child host installed
  obtain ⟨load,copyIn⟩ := copyPackedRowsWithFrame host src (rowFan.trans base) tmp saved inputApart
    (fun i => auxBase _) inputPorts
  obtain ⟨store,copyOut⟩ := copyPackedRowsWithFrame host out dst tmp saved outputApart auxDst outputPorts
  refine ⟨(load.seq (frameEntry label child k le_rfl)).seq store,?_⟩
  intro p price run x u S rows vacant emptyOut emptyDst ht hs words clock cut clear fee
  obtain ⟨v,A,m,start,user,paid,ready,untouched⟩ := copyIn p.cells x u S rows vacant ht hs
  have fanHigh (i : Fin (142081+2)) : 57 ≤ (rowFan i).val := Nat.le_add_right _ _
  have headerOff i j : rowFan i ≠ rowHeaders j := fun eq =>
    (Nat.not_lt_of_ge (fanHigh i)) (eq ▸ (show ∀ j, (rowHeaders j).val < 57 by decide) j)
  have cmpOff i j : rowFan i ≠ rowCompare j := fun eq =>
    (Nat.not_lt_of_ge (fanHigh i)) (eq ▸ (show ∀ j, (rowCompare j).val < 57 by decide) j)
  have header j := (untouched (base (rowHeaders j)) (fun i => base.injective.ne (headerOff i j))).2
  have cmp j := (untouched (base (rowCompare j)) (fun i => base.injective.ne (cmpOff i j))).2
  obtain ⟨w,E,t,call,same,bill,⟨y,answer,effect⟩,rest⟩ :=
    frame label host installed p price run x v A (fun i => by
      obtain ⟨l,r⟩ := untouched (out i) (fun a => banks _ _)
      exact ⟨l.trans (emptyOut i).1,r.trans (emptyOut i).2⟩) ready
      (fun j => (header j).trans (words j)) (by rw [cmp]; exact clock) ((cmp 1).trans cut)
      (fun j h => (cmp j).trans (clear j h))
  have kept j (hb : ∀ i, base i ≠ j) (ho : ∀ i, out i ≠ j) : E.L j = S.L j ∧ E.R j = S.R j := by
    have a := untouched j (fun i => hb _)
    have b := rest j (fun ⟨i,e⟩ => hb i e) (fun ⟨i,e⟩ => ho i e)
    exact ⟨b.1.trans a.1,b.2.trans a.2⟩
  obtain ⟨z,F,n,finish,last,charge,result,away⟩ := copyOut p.cells y w E answer (fun i => by
    have a := kept (dst i) (fun j => (dstOff i j).symm) (fun j => (outputApart i j).symm)
    exact ⟨a.1.trans (emptyDst i).1,a.2.trans (emptyDst i).2⟩)
    ((kept tmp (fun j => (auxBase j).1) (fun j => (auxOut j).1)).2.trans ht)
    ((kept saved (fun j => (auxBase j).2) (fun j => (auxOut j).2)).2.trans hs)
  have stock : tapeCharge cleanupWeight slots A = tapeCharge cleanupWeight slots S := by
    unfold tapeCharge
    congr 1
    apply List.map_congr_left
    intro j mem
    have separate := ((covers j).mp mem).1
    have a := untouched j (fun i eq => separate ⟨rowFan i,eq⟩)
    rw [a.1,a.2]
  rw [stock] at bill
  refine ⟨z,F,_,y,(start.seq call).seq finish,last.trans (same.trans user),(paid.seq bill).seq charge,result,effect,?_⟩
  intro j hb ho hd
  have a := kept j (fun i eq => hb ⟨i,eq⟩) (fun i eq => ho ⟨i,eq⟩)
  have b := away j (fun i eq => hd ⟨i,eq⟩)
  exact ⟨b.1.trans a.1,b.2.trans a.2⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
