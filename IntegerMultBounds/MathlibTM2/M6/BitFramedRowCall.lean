module

public import IntegerMultBounds.MathlibTM2.M6.BitFramedNodeEndpoint

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

private theorem rowFramePorts {T : ℕ} (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) :
    ∃ (k : ℕ) (ports : Fin k ↪ Fin T), ∀ j, j ∈ frameSlots ports ↔ j ∉ Set.range base ∧ j ∉ Set.range out := by
  classical
  let saved (j : Fin T) := j ∉ Set.range base ∧ j ∉ Set.range out
  let number := Fintype.equivFin {j // saved j}
  let ports := number.symm.toEmbedding.trans (Function.Embedding.subtype saved)
  refine ⟨_,ports,fun j => ?_⟩
  rw [mem_frameSlots]
  exact ⟨fun ⟨i,eq⟩ => eq ▸ (number.symm i).property,fun h => ⟨number ⟨j,h⟩,by simp [ports]⟩⟩

/-- Suspend every caller tape outside the recursive input and output banks.
The return needs only the output bank empty and restores the complete exterior. -/
theorem frameRecursiveRow {T Q : ℕ} {P U : Type} (base : Fin rowT ↪ Fin T)
    (out : Fin (142081+2) ↪ Fin T) (entry : P) {k : ℕ} (ports : Fin k ↪ Fin T)
    (covers : ∀ j, j ∈ frameSlots ports ↔ j ∉ Set.range base ∧ j ∉ Set.range out) :
    let slots := frameSlots ports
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
  intro slots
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
      · have hit : j ∈ slots := (covers j).mpr ⟨off,mem⟩
        simp [clearSlots,replaceBank,hit]) rows words clock cut clear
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
banks, loading the twelve child header words before dispatch. Clearing the fixed
banks after return restores every tape outside the call site's result. -/
theorem routeRecursiveRows {T Q : ℕ} {U : Type} (base : Fin rowT ↪ Fin T)
    (out : Fin (142081+2) ↪ Fin T) :
    ∃ (k : ℕ) (ports : Fin k ↪ Fin T), (∀ j, j ∈ frameSlots ports ↔ j ∉ Set.range base ∧ j ∉ Set.range out) ∧
    ∀ {P : Type} (entry : P) (label : Fin k × Bool → P),
    let slots := frameSlots ports
    let child : Pr P T Q prime U := ((.call entry) : Pr P T Q prime U).seq (clearWorkTapes slots)
    ∀ (src dst : Fin (142081+2) ↪ Fin T) (tmp saved : Fin T)
    (inputApart : ∀ i j, base (rowFan i) ≠ src j)
    (outputApart : ∀ i j, dst i ≠ out j) (dstOff : ∀ i j, dst i ≠ base j)
    (banks : ∀ i j, base i ≠ out j)
    (auxBase : ∀ j, base j ≠ tmp ∧ base j ≠ saved) (auxOut : ∀ j, out j ≠ tmp ∧ out j ≠ saved)
    (auxDst : ∀ j, dst j ≠ tmp ∧ dst j ≠ saved)
    (inputPorts : ∀ i, [src i,base (rowFan i),tmp,saved].Nodup)
    (outputPorts : ∀ i, [out i,dst i,tmp,saved].Nodup)
    (sourceHeader : Fin 12 → Fin T)
    (headerApart : ∀ i j, base (rowHeaders i) ≠ sourceHeader j)
    (headerPorts : ∀ i, [sourceHeader i,base (rowHeaders i),tmp,saved].Nodup)
    (inputHeader : ∀ i j, base (rowFan i) ≠ sourceHeader j),
    ∃ code : Pr P T Q prime U, ∀ host : P → Pr P T Q prime U,
    (∀ f, host (label f) = frameProcedure ports label child f) →
    ∀ (p : CutoffNodeInput) price, MoveRowRun host (.call entry) base out p price →
    ∀ x u S, ParentStageWords (fun i => src (i.castAdd 2)) src p.cells x S →
    (∀ i, S.L (base i) = [] ∧ S.R (base i) = []) →
    (∀ i, S.L (out i) = [] ∧ S.R (out i) = []) → (∀ i, S.L (dst i) = [] ∧ S.R (dst i) = []) →
    S.R tmp = [] → S.R saved = [] →
    (∀ j, S.R (sourceHeader j) = nodeSeedWords p j) →
    let copyFee := 142081*(8*p.cells+6)+1+(11+(10*p.cells.size+22))
    ∃ z F n y, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n (copyFee+(133*142080+65+142)*p.cells+(price+1+(prime+9)*tapeCharge cleanupWeight slots S)+copyFee+4*(rowT+(142081+2))+1) ∧
      ParentStageWords (fun i => dst (i.castAdd 2)) dst p.cells y F ∧ packedChildOutput (p.w+1) p.cells x y ∧
      ∀ j, j ∉ Set.range dst → F.L j = S.L j ∧ F.R j = S.R j := by
  obtain ⟨k,ports,covers⟩ := rowFramePorts base out
  refine ⟨k,ports,covers,?_⟩
  intro P entry label slots child src dst tmp saved inputApart outputApart dstOff banks auxBase auxOut auxDst inputPorts outputPorts sourceHeader headerApart headerPorts inputHeader
  let closed : Empty → Pr Empty T Q prime U := Empty.elim
  obtain ⟨load,copyIn⟩ := copyPackedRowsWithFrame closed src (rowFan.trans base) tmp saved inputApart
    (fun i => auxBase _) inputPorts
  obtain ⟨store,copyOut⟩ := copyPackedRowsWithFrame closed out dst tmp saved outputApart auxDst outputPorts
  let headers : Fin 12 ↪ Fin T := (⟨rowHeaders,by decide⟩ : Fin 12 ↪ Fin rowT).trans base
  obtain ⟨prepare,copyHeaders⟩ := saveNodeRecord closed sourceHeader headers tmp saved headerApart headerPorts
  let work := (List.ofFn base) ++ (List.ofFn out)
  have mem j : j ∈ work ↔ j ∈ Set.range base ∨ j ∈ Set.range out := by simp only [work,List.mem_append,List.mem_ofFn,Set.mem_range]
  have unique : work.Nodup := List.nodup_append.mpr ⟨List.nodup_ofFn_ofInjective base.injective,
    List.nodup_ofFn_ofInjective out.injective,fun i hi j hj => by
      obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hi
      obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hj
      exact banks a b⟩
  let lift : Pr Empty T Q prime U → Pr P T Q prime U := stateMapProg id id Empty.elim
  refine ⟨((((lift load).seq (lift prepare)).seq (frameEntry label child k le_rfl)).seq (lift store)).seq (clearWorkTapes work),?_⟩
  intro host installed p price run x u S rows vacant emptyOut emptyDst ht hs words fee
  have liftRun {code : Pr Empty T Q prime U} {u v : HS T Q prime U} {S F : Stacks T prime} {n : ℕ}
      (exec : Exec closed code (mk u S) n (mk v F)) : Exec host (lift code) (mk u S) n (mk v F) :=
    stateMap_exec id id (fun _ => rfl) Empty.elim (body' := host) (fun e => nomatch e) exec
  obtain ⟨v,A,m,start,user,paid,ready,untouched⟩ := copyIn p.cells x u S rows (fun i => vacant _) ht hs
  have fanHigh (i : Fin (142081+2)) : 57 ≤ (rowFan i).val := Nat.le_add_right _ _
  have headerOff i j : rowFan i ≠ rowHeaders j := fun eq =>
    (Nat.not_lt_of_ge (fanHigh i)) (eq ▸ (show ∀ j, (rowHeaders j).val < 57 by decide) j)
  have cmpOff i j : rowFan i ≠ rowCompare j := fun eq =>
    (Nat.not_lt_of_ge (fanHigh i)) (eq ▸ (show ∀ j, (rowCompare j).val < 57 by decide) j)
  have header j := (untouched (base (rowHeaders j)) (fun i => base.injective.ne (headerOff i j))).2
  have cmp j := (untouched (base (rowCompare j)) (fun i => base.injective.ne (cmpOff i j))).2
  obtain ⟨v',B,m',prepared,vu,headerBill,left,filled,off⟩ :=
    copyHeaders p v A (fun j => (untouched _ (fun i => inputHeader i j)).2.trans (words j))
      (fun j => (header j).trans (vacant _).2)
      ((untouched _ (fun i => (auxBase _).1)).2.trans ht) ((untouched _ (fun i => (auxBase _).2)).2.trans hs)
  have fanWord i := off (base (rowFan i)) (fun j => base.injective.ne (headerOff i j).symm)
  have packed : ParentStageWords (fun i => base (rowFan (i.castAdd 2))) (rowFan.trans base) p.cells x B := by
    refine ⟨fun i => (congrFun left _).trans (ready.left i),fun i => (fanWord _).trans (ready.right i),?_⟩
    intro j z
    change _ = readAt blank (B.L (base (rowFan _))) (B.R (base (rowFan _))) _
    rw [left,fanWord]
    exact ready.controls j z
  have fixed j (hb : ∀ i, base i ≠ j) : B.L j = S.L j ∧ B.R j = S.R j := by
    have old := untouched j (fun _ => hb _)
    exact ⟨(congrFun left j).trans old.1,(off j (fun _ => hb _)).trans old.2⟩
  obtain ⟨w,E,t,call,same,bill,⟨y,answer,effect⟩,rest⟩ :=
    frameRecursiveRow base out entry ports covers label host installed p price run x v' B (fun i => by
      have h := fixed (out i) (fun _ => banks _ _)
      exact ⟨h.1.trans (emptyOut i).1,h.2.trans (emptyOut i).2⟩) packed filled
      ((congrArg List.length (filled 9)).trans (List.length_replicate ..)) (filled 0)
      (fun j hj => (off _ (fun i => base.injective.ne ((show ∀ (i : Fin 12) (j : Fin 10), 2 ≤ j.val →
        rowHeaders i ≠ rowCompare j by decide) i j hj))).trans ((cmp j).trans (vacant _).2))
  have kept j (hb : ∀ i, base i ≠ j) (ho : ∀ i, out i ≠ j) : E.L j = S.L j ∧ E.R j = S.R j := by
    have a := fixed j hb
    have b := rest j (fun ⟨i,e⟩ => hb i e) (fun ⟨i,e⟩ => ho i e)
    exact ⟨b.1.trans a.1,b.2.trans a.2⟩
  obtain ⟨z,F,n,finish,last,charge,result,away⟩ := copyOut p.cells y w E answer (fun i => by
    have a := kept (dst i) (fun j => (dstOff i j).symm) (fun j => (outputApart i j).symm)
    exact ⟨a.1.trans (emptyDst i).1,a.2.trans (emptyDst i).2⟩)
    ((kept tmp (fun j => (auxBase j).1) (fun j => (auxOut j).1)).2.trans ht)
    ((kept saved (fun j => (auxBase j).2) (fun j => (auxOut j).2)).2.trans hs)
  have stock : tapeCharge cleanupWeight slots B = tapeCharge cleanupWeight slots S := by
    unfold tapeCharge
    congr 1
    apply List.map_congr_left
    intro j mem
    have separate := ((covers j).mp mem).1
    have a := fixed j (fun i eq => separate ⟨i,eq⟩)
    rw [a.1,a.2]
  rw [stock] at bill
  obtain ⟨lastState,lu,release⟩ := clearWorkTapes_exec host work unique z F
  let G := {F with L := fun j => if j ∈ work then [] else F.L j, R := fun j => if j ∈ work then [] else F.R j}
  have empty j (hit : j ∈ work) : G.L j = [] ∧ G.R j = [] := by simp [G,hit]
  have keep j (off : j ∉ work) : G.L j = F.L j ∧ G.R j = F.R j := by simp [G,off]
  have fresh j (hit : j ∈ work) : S.L j = [] ∧ S.R j = [] := by
    rcases (mem j).mp hit with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact vacant _
    · exact emptyOut _
  have initial : tapeCharge cleanupWeight work S = 4*(rowT+(142081+2)) := by
    unfold tapeCharge
    rw [List.map_congr_left (g := fun _ => 4) (fun j h => by simp [cleanupWeight,(fresh j h).1,(fresh j h).2]),List.map_const']
    simp only [List.sum_replicate_nat,List.length_append,List.length_ofFn,work,Nat.mul_comm]
  have total := cleanupBound_clearBank work unique (((paid.seq headerBill).seq bill).seq charge)
    (Nat.le_refl (tapeCharge cleanupWeight work F+1)) empty (fun j => by by_cases h : j ∈ work <;> simp [G,h])
  rw [initial] at total
  have dstKept i := keep (dst i) (fun h => by
    rcases (mem _).mp h with ⟨j,e⟩ | ⟨j,e⟩
    · exact dstOff i j e.symm
    · exact outputApart i j e.symm)
  refine ⟨lastState,G,_,y,(((liftRun start).seq (liftRun prepared)).seq call).seq (liftRun finish) |>.seq release,lu.trans (last.trans (same.trans (vu.trans user))),total,
    ⟨fun i => (dstKept _).1.trans (result.left i),fun i => (dstKept _).2.trans (result.right i),?_⟩,effect,?_⟩
  · intro j z
    rw [(dstKept _).1,(dstKept _).2]
    exact result.controls j z
  intro j hd
  by_cases h : j ∈ work
  · exact ⟨(empty j h).1.trans (fresh j h).1.symm,(empty j h).2.trans (fresh j h).2.symm⟩
  have hb := fun b => h ((mem j).mpr (Or.inl b))
  have ho := fun b => h ((mem j).mpr (Or.inr b))
  have a := kept j (fun i eq => hb ⟨i,eq⟩) (fun i eq => ho ⟨i,eq⟩)
  have b := away j (fun i eq => hd ⟨i,eq⟩)
  exact ⟨(keep j h).1.trans (b.1.trans a.1),(keep j h).2.trans (b.2.trans a.2)⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
