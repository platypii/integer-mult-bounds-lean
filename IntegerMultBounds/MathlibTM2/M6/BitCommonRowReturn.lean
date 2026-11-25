module

public import IntegerMultBounds.MathlibTM2.M6.BitRecursiveBandCounters
public import IntegerMultBounds.MathlibTM2.M6.BitParentArchiveSeed
public import IntegerMultBounds.MathlibTM2.M6.BitHeaderBandBranch

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)

/-- Return either branch's packed rows to a fresh common fan. Copy just the
volume prefix of its length counter, whose remaining tape can be arbitrarily long. -/
theorem copyPackedRowsWithFrame {P U : Type} {T Q : ℕ} (body : P → Pr P T Q prime U)
    (src dst : Fin (142081+2) ↪ Fin T) (tmp saved : Fin T)
    (apart : ∀ i j, dst i ≠ src j) (scratch : ∀ i, dst i ≠ tmp ∧ dst i ≠ saved)
    (ports : ∀ i, [src i,dst i,tmp,saved].Nodup) :
    ∃ code, ∀ (V : ℕ) (x : Fin 142081 → Fin V → ZMod 2) u S, ParentStageWords (fun i => src (i.castAdd 2)) src V x S →
      (∀ i, S.L (dst i) = [] ∧ S.R (dst i) = []) → S.R tmp = [] → S.R saved = [] →
      ∃ z F n, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (142081*(8*V+6)+1+(11+(10*V.size+22))) ∧
        ParentStageWords (fun i => dst (i.castAdd 2)) dst V x F ∧
        ∀ j, (∀ i, dst i ≠ j) → F.L j = S.L j ∧ F.R j = S.R j := by
  let owners := (Fin.castAddEmb 2 (n := 142081)).trans dst
  let counters := (Fin.natAddEmb 142081 (m := 2)).trans dst
  let order := List.finRange 2
  obtain ⟨copy,load⟩ := installChildSeed body owners (Function.Embedding.refl _)
    (fun i => src (i.castAdd 2)) tmp saved (fun _ _ => apart _ _) (fun i => ports (i.castAdd 2))
  obtain ⟨lengthCode,volume⟩ := preparePrivateCounters (P := P) (U := U) (Q := Q) dst (src ((1 : Fin 2).natAdd 142081))
    tmp saved (ports _)
  refine ⟨copy.seq ((markArchivePorts counters order).seq lengthCode),?_⟩
  intro V x u S rows vacant ht hs
  let seed : Stacks 142081 prime := ⟨[],[],fun _ => [],fun i => List.ofFn fun j => SparseRoleCircuit.encode (x i j)⟩
  obtain ⟨v,R,n,start,user,paid,stored,frame⟩ := load seed u S rows.right (fun i => (vacant _).2) ht hs
  let A := {S with R := R}
  have ownerCounter (i : Fin 142081) (j : Fin 2) : owners i ≠ counters j := by
    apply dst.injective.ne
    intro eq
    have h := congrArg Fin.val eq
    change i.val = 142081+j.val at h
    omega
  obtain ⟨L,mark,charge,marked,away⟩ := markArchivePorts_exec body counters order (List.nodup_finRange _) v A
    (fun i _ => (vacant _).1)
  let B := {A with L := L}
  have len : LengthControl (B.R (src ((1 : Fin 2).natAdd 142081))) V := by
    change LengthControl (R _) V
    rw [frame _ (fun _ => apart _ _)]
    exact helperFan_lengthWord rows.helperFan
  obtain ⟨z,finish,last,controls,bill⟩ := volume body V v B len
    (fun j => ⟨marked j (List.mem_finRange _),(frame _ (fun i => ownerCounter i j)).trans (vacant _).2⟩)
    ((frame _ (fun i => (scratch _).1)).trans ht) ((frame _ (fun i => (scratch _).2)).trans hs)
  have cost : CleanupBound S A n (142081*(8*V+6)+1) := by
    intro js nd
    change n+tapeCharge cleanupWeight js A ≤ tapeCharge cleanupWeight js S+_
    simpa [seedLoadBill,seed,A] using paid js nd
  have fee : CleanupBound A B (order.length+1) 11 := by simpa [order] using charge
  refine ⟨z,_,_,start.seq (mark.seq finish),last.trans user,cost.seq (fee.seq (fun js nd => ?_)),
    ⟨fun i => (away _ (fun j _ => (ownerCounter i j).symm)).trans (vacant _).1,?_,controls⟩,?_⟩
  · have h := bill js nd
    change 6*V.size+6+tapeCharge cleanupWeight js _ ≤ tapeCharge cleanupWeight js B+(10*V.size+22)
    omega
  · intro i
    exact (Function.update_of_ne (ownerCounter i 1) ..).trans (stored i (fun h => (h i rfl).elim))

  · intro j off
    exact ⟨away j (fun i _ => off _), (Function.update_of_ne (off _).symm ..).trans (frame j (fun i => off _))⟩

theorem copyPackedRows {P U : Type} {T Q : ℕ} (body : P → Pr P T Q prime U)
    (src dst : Fin (142081+2) ↪ Fin T) (tmp saved : Fin T)
    (apart : ∀ i j, dst i ≠ src j) (scratch : ∀ i, dst i ≠ tmp ∧ dst i ≠ saved)
    (ports : ∀ i, [src i,dst i,tmp,saved].Nodup) :
    ∃ code, ∀ (V : ℕ) (x : Fin 142081 → Fin V → ZMod 2) u S, ParentStageWords (fun i => src (i.castAdd 2)) src V x S →
      (∀ i, S.L (dst i) = [] ∧ S.R (dst i) = []) → S.R tmp = [] → S.R saved = [] →
      ∃ z F n, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (142081*(8*V+6)+1+(11+(10*V.size+22))) ∧
        ParentStageWords (fun i => dst (i.castAdd 2)) dst V x F := by
  obtain ⟨code,copy⟩ := copyPackedRowsWithFrame body src dst tmp saved apart scratch ports
  refine ⟨code,?_⟩
  intro V x u S rows vacant ht hs
  obtain ⟨z,F,n,exec,user,paid,out,_⟩ := copy V x u S rows vacant ht hs
  exact ⟨z,F,n,exec,user,paid,out⟩

/-- A header branch with any private output layout can return to the same
fixed suffix. Its own code executes entirely on the original tapes. -/
theorem HeaderRowRun.commonReturn {P A U : Type} {T Q : ℕ} (body : P → Pr P T Q prime U)
    (code : Pr P T Q prime U) (src dst : Fin (142081+2) ↪ Fin T)
    (headers : Fin 12 → Fin T) (cmp : Fin 10 ↪ Fin T) (privateTape : Fin T → Prop)
    (label : P → A) :
    let caller := Fin.castAddEmb ((142081+2)+2) (n := T)
    let bank := Fin.natAddEmb T (m := (142081+2)+2)
    let out := (Fin.castAddEmb 2 (n := 142081+2)).trans bank
    ∃ branch, ∀ (outer : A → Pr A (T+((142081+2)+2)) Q prime U),
      (∀ f, outer (label f) = embProg caller label (body f)) →
      ∀ p price, HeaderRowRun body code src dst headers cmp privateTape p price →
      HeaderRowRun outer branch (src.trans caller) out (caller ∘ headers) (cmp.trans caller)
        (fun j => j ∈ caller '' {k | privateTape k} ∨ j ∈ Set.range bank) p
        (price+(142081*(8*p.cells+6)+1+(11+(10*p.cells.size+22)))) := by
  intro caller bank out
  let aux := (Fin.natAddEmb (142081+2) (m := 2)).trans bank
  have apart (i : Fin ((142081+2)+2)) (j : Fin T) : bank i ≠ caller j := by
    intro eq
    have h := congrArg Fin.val eq
    change T+i.val = j.val at h
    omega
  have disjoint (i : Fin (142081+2)) (j : Fin 2) : out i ≠ aux j := by
    apply bank.injective.ne
    intro eq
    have h := congrArg Fin.val eq
    change i.val = (142081+2)+j.val at h
    omega
  obtain ⟨copy,move⟩ := copyPackedRows (P := Empty) (U := U) (Q := Q) Empty.elim (dst.trans caller) out
    (aux 0) (aux 1) (fun i j => apart _ _) (fun i => ⟨disjoint i 0,disjoint i 1⟩) (by
      intro i
      simp [List.nodup_cons,fun j => (show out j ≠ caller (dst i) from apart _ _).symm,
        fun j => (show aux j ≠ caller (dst i) from apart _ _).symm,disjoint,aux.injective.eq_iff])
  refine ⟨(embProg caller label code).seq (stateMapProg id id Empty.elim copy),?_⟩
  intro outer installed p price run x u S vacant rows words clock cut free
  obtain ⟨v,B,t,ran,same,paid,y,returned,action⟩ := run x (embDn caller u) (embStk caller S)
    (fun j hj => vacant _ (.inl ⟨j,hj,rfl⟩)) (rows.next caller src (fun _ => rfl) (fun _ => rfl))
    words clock cut free
  obtain ⟨z,F,step,_,user,view,frame⟩ := exec_emb caller.injective installed ran u rfl S rfl
  rw [← view] at paid returned
  have blank i : F.L (bank i) = [] ∧ F.R (bank i) = [] := by
    have kept := frame (bank i) (fun j => (apart i j).symm)
    have empty := vacant _ (.inr ⟨i,rfl⟩)
    exact ⟨kept.1.trans empty.1,kept.2.trans empty.2⟩
  obtain ⟨q,G,n,finish,last,bill,output⟩ := move p.cells y z F
    ⟨returned.left,returned.right,returned.controls⟩ (fun i => blank _) (blank _).2 (blank _).2
  have lifted := stateMap_exec id id (fun _ => rfl) Empty.elim (body' := outer) (fun e => nomatch e) finish
  exact ⟨q,G,_,step.seq lifted,last.trans (user.trans same),(paid.place caller frame).seq bill,y,output,action⟩

/-- On an active stopping-band node the common return fits a fixed increase
of the local tree coefficient. The leaf rate stays fixed. -/
theorem commonReturn_treeBudget [M8.Machine.Net] (p : CutoffNodeInput) (active : p.cutoff < p.node.width)
    (A D R : ℝ) (room : max 0 A+31 ≤ D) :
    cutoffTreeBudget A R p.cutoff (p.depth-p.path.length) p.node+
      (142081*(8*p.cells+6)+1+(11+(10*p.cells.size+22))) ≤
        cutoffTreeBudget D R p.cutoff (p.depth-p.path.length) p.node := by
  have allowance := cutoffRecordEntry_le p 10 _ A D R active (by exact_mod_cast room) le_rfl
  have size := Nat.size_le.mpr (Nat.lt_two_pow_self (n := p.cells))
  omega

theorem HeaderRowRun.place {P A U : Type} {T H Q : ℕ} {body : P → Pr P T Q prime U} {code src dst headers cmp priv p price}
    (run : HeaderRowRun body code src dst headers cmp priv p price) (place : Fin T ↪ Fin H)
    {label : P → A} {outer : A → Pr A H Q prime U} (installed : ∀ f, outer (label f) = embProg place label (body f)) :
    HeaderRowRun outer (embProg place label code) (src.trans place) (dst.trans place)
      (place ∘ headers) (cmp.trans place) (fun j => j ∈ place '' {i | priv i}) p price := by
  intro x u S empty words record clock cut free
  obtain ⟨v,B,t,ran,same,paid,y,returned,effect⟩ := run x (embDn place u) (embStk place S)
    (fun j hj => empty _ ⟨j,hj,rfl⟩) (words.next place src (fun _ => rfl) (fun _ => rfl)) record clock cut free
  obtain ⟨z,F,exec,_,user,view,frame⟩ := exec_emb place.injective installed ran u rfl S rfl
  rw [← view] at paid returned
  exact ⟨z,F,t,exec,user.trans same,paid.place place frame,y,⟨returned.left,returned.right,returned.controls⟩,effect⟩

/-- Install the stopping branch with its packed result in the common suffix,
regardless of the result registers chosen by the eleven-level band program. -/
theorem firstBandCommonRows {U : Type} {T : ℕ} (blocks : ℕ) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type) (D R : ℝ), ∀ (fan : Fin (142081+2) ↪ Fin T) (fields : Fin 12 → Fin T)
      (cmp : Fin 10 ↪ Fin (T+N)) (pad : ℕ),
      let front := Fin.castAddEmb pad (n := T+N)
      let caller := Fin.castAddEmb N (n := T)
      let work := Fin.castAddEmb ((142081+2)+2) (n := (T+N)+pad)
      let out := (Fin.castAddEmb 2 (n := 142081+2)).trans (Fin.natAddEmb ((T+N)+pad))
      ∃ (body : P → Pr P ((T+N)+pad) Q prime U), ∀ {A : Type} (label : P → A), ∃ code,
      ∀ host : A → Pr A (((T+N)+pad)+((142081+2)+2)) Q prime U,
        (∀ f, host (label f) = embProg work label (body f)) →
        ∀ p : CutoffNodeInput, p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
          p.root.beforeH = blocks*prime^(64*p.root.width) → p.cutoff < p.node.width → 49*(p.w+1) ≤ 64*p.cutoff →
          HeaderRowRun host code (((fan.trans caller).trans front).trans work) out (work ∘ front ∘ caller ∘ fields) ((cmp.trans front).trans work)
            (fun j => (T ≤ j.val)) p (cutoffTreeBudget (D-1) R p.cutoff (p.depth-p.path.length) p.node) := by
  obtain ⟨states,build⟩ := firstBandHeaderRows (U := U) (T := T) blocks
  refine ⟨states,?_⟩
  intro Q room
  obtain ⟨N,P,table,src,dst,D,R,_,install⟩ := build room
  refine ⟨N,P,max 0 (D-1)+31+1,R,?_⟩
  intro fan fields cmp pad front caller work out
  obtain ⟨place,shared,_,compile⟩ := install fan fields
  let body := fun f => stateMapProg id id id (embProg place id (table f))
  obtain ⟨band,run⟩ := compile (A := P) id
  refine ⟨fun f => embProg front id (body f),?_⟩
  intro A label
  obtain ⟨code,finish⟩ := HeaderRowRun.commonReturn (U := U) (fun f => embProg front id (body f)) (embProg front id band)
    ((src.trans place).trans front) ((dst.trans place).trans front)
    (front ∘ caller ∘ fields) (cmp.trans front) (fun j => j ∈ front '' Set.range (Fin.natAddEmb T (m := N))) label
  refine ⟨code,?_⟩
  intro host placed p pos rows before active fits
  have base := run body (fun _ => rfl) cmp ⟨p,pos,rows,before,active,fits⟩
  have paid := finish host placed p _ (base.place front (label := id) (fun _ => rfl))
  intro x u S vacant words record clock cut free
  have same : src.trans place = fan.trans caller := DFunLike.ext _ _ shared
  rw [same] at paid
  obtain ⟨z,F,n,exec,user,bill,result⟩ := paid x u S (by
    intro j h
    apply vacant
    rcases h with ⟨k,⟨l,⟨i,rfl⟩,rfl⟩,rfl⟩ | ⟨i,rfl⟩
    · change T ≤ T+i.val
      omega
    · change T ≤ ((T+N)+pad)+i.val
      omega) words record clock cut free
  let : M8.Machine.Net := BinaryRadixEqualShared.supplierNet
  have limit := commonReturn_treeBudget p active (D-1) (max 0 (D-1)+31+1-1) R (by linarith)
  exact ⟨z,F,n,exec,user,fun js nd => (bill js nd).trans (Nat.add_le_add_left limit _),result⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
