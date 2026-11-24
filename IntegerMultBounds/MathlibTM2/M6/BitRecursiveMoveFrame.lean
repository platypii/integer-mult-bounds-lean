module

public import IntegerMultBounds.MathlibTM2.M6.BitRecursiveMoveRows
public import IntegerMultBounds.MathlibTM2.M6.BitRecursiveFrame

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout (volume)
open Shared50ModularControl (prime)

/-- Save the split bank except for its serialized input/output tape, along
with the two packing temporaries. -/
private theorem splitFramePorts {T : ℕ} (bank : Fin (intervalSplitTapes+1) ↪ Fin T)
    (tmp buf : Fin T) (tmpOff : ∀ i, bank i ≠ tmp) (bufOff : ∀ i, bank i ≠ buf) (distinct : tmp ≠ buf) :
    ∃ ports : Fin (2+intervalSplitTapes) ↪ Fin T, ∀ j, j ∈ frameSlots ports ↔
      j = tmp ∨ j = buf ∨ ∃ i, i ≠ Fin.succ 0 ∧ bank i = j := by
  let scratch : Fin 2 ↪ Fin T := ⟨![tmp,buf],by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (distinct eq) | exact False.elim (distinct eq.symm)⟩
  let rows := (Fin.succ (0 : Fin intervalSplitTapes)).succAboveEmb.trans bank
  have apart : ∀ i j, scratch i ≠ rows j := by
    intro i j
    fin_cases i
    · exact (tmpOff _).symm
    · exact (bufOff _).symm
  let ports := Fin.Embedding.append (Set.disjoint_range_iff.mpr apart)
  refine ⟨ports,?_⟩
  intro j
  rw [mem_frameSlots]
  constructor
  · rintro ⟨i,rfl⟩
    induction i using Fin.addCases with
    | left i => fin_cases i <;> simp only [ports,Fin.Embedding.append,Function.Embedding.coeFn_mk] <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    | right i =>
      exact Or.inr (Or.inr ⟨_,Fin.succAbove_ne _ i,by simp [ports,Fin.Embedding.append,rows]⟩)
  · rintro (rfl | rfl | ⟨i,ne,rfl⟩)
    · exact ⟨(0 : Fin 2).castAdd _,by simp only [ports,Fin.Embedding.append,Function.Embedding.coeFn_mk]; rfl⟩
    · exact ⟨(1 : Fin 2).castAdd _,by simp only [ports,Fin.Embedding.append,Function.Embedding.coeFn_mk]; rfl⟩
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ne
      exact ⟨j.natAdd 2,by simp [ports,Fin.Embedding.append,rows]⟩

/-- The wide MOVE uses the same dispatch on its packed rows. Its split and
return programs are installed once, and unwinding restores all suspended tapes. -/
theorem installedRecursiveMoveRows {T Q : ℕ} {P U : Type}
    (cmp : Fin 10 ↪ Fin T)
    (bank : Fin (intervalSplitTapes+1) ↪ Fin T) (tmp buf : Fin T)
    (tmpOff : ∀ i, bank i ≠ tmp) (bufOff : ∀ i, bank i ≠ buf) (distinct : tmp ≠ buf)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (dst : Fin (142081+2) ↪ Fin T) (apart : ∀ j i, bank (moveReturnPorts j) ≠ childReturnFan dst i)
    :
    let Label := (Fin (2+intervalSplitTapes) × Bool) ⊕ Option P
    let Prog := Pr Label T Q prime U
    let entry : Label := .inr none
    let fan := (withHelperPort (intervalOwners 142080)).trans bank
    ∀ (band : Prog) (wide : Prog → Prog) (workers : P → Prog),
    ∃ (ports : Fin (2+intervalSplitTapes) ↪ Fin T) (host : Label → Prog) (move : Prog),
      let slots := frameSlots ports
      (∀ j, j ∈ slots ↔ j = tmp ∨ j = buf ∨ ∃ i, i ≠ Fin.succ 0 ∧ bank i = j) ∧ host entry = recursiveBandDispatch cmp (wide move) band ∧
      (∀ p, host (.inr (some p)) = workers p) ∧ ∀ atom W price seed,
      let lane := packedDescriptor (64*atom) W
      let m := volume prime lane
      let record := {lane with afterD := lane.afterD*142080}
      let size : m*142080 = volume prime record := by simp [m,record,volume,Nat.mul_assoc]
      PackedPieceHandoffWithCharge cleanupWeight m (packedChildOutput atom m) host (.call entry) fan dst seed price →
      0 < m → ∀ (x : Fin (volume prime record) → ZMod 2) u (S : Stacks T prime),
      S.R (bank (Fin.succ 0)) = List.ofFn (fun i => SparseRoleCircuit.encode (x (i.cast size))) →
      S.L (bank (Fin.succ 0)) = [] → (seed.L tmp = [] ∧ seed.R tmp = []) →
      (seed.L buf = [] ∧ seed.R buf = []) →
      (∀ j, (∀ i, fan i ≠ bank j) → seed.L (bank j) = [] ∧ seed.R (bank j) = []) →
      (∀ j, j ≠ tmp → j ≠ buf → (∀ i, bank i ≠ j) → S.L j = seed.L j ∧ S.R j = seed.R j) →
      ∃ z F n, Exec host move (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (price+1000000006*volume prime record+12+4*slots.length+1+
          (prime+8)*(slots.map (fun j => (S.L j).length+(S.R j).length+2)).sum) ∧
        RecordPayload (bank (Fin.succ 0)) (fun _ => blank) 0
          (Shared50RecursiveNodeRows.transpose (one_dvd record.rows) x) F ∧
        ∀ j ∈ slots, F.L j = S.L j ∧ F.R j = S.R j := by
  intro Label Prog entry fan band wide workers
  obtain ⟨ports,mem⟩ := splitFramePorts bank tmp buf tmpOff bufOff distinct
  let slots := frameSlots ports
  have external : bank (Fin.succ 0) ∉ slots := by
    intro h
    rcases (mem _).1 h with h | h | ⟨i,ne,eq⟩
    · exact tmpOff _ h
    · exact bufOff _ h
    · exact ne (bank.injective eq)
  obtain ⟨pack,unpack,rows⟩ := recursiveMoveTranspose (P := Label) (U := U) bank tmp buf
    tmpOff bufOff distinct capacity dst apart
  obtain ⟨host,move,dispatch,labels,run⟩ := installRecursiveFrame ports cmp pack unpack band wide workers
  refine ⟨ports,host,move,mem,dispatch,labels,?_⟩
  intro atom W price seed lane m record size child pos x u S source left tmpSeed bufSeed unused stock
  let D := clearSlots slots S
  have blank (j) (h : j ∈ slots) : D.L j = [] ∧ D.R j = [] := by simp [D,clearSlots,replaceBank,h]
  have bt := blank tmp ((mem _).2 (Or.inl rfl))
  have bb := blank buf ((mem _).2 (Or.inr (Or.inl rfl)))
  have free i (ne : i ≠ Fin.succ 0) := blank _ ((mem _).2 (Or.inr (Or.inr ⟨i,ne,rfl⟩)))
  have input : D.R (bank (Fin.succ 0)) = List.ofFn (fun i => SparseRoleCircuit.encode (x (i.cast size))) := by simpa only [D,clearSlots,replaceBank,ite_eq_right external] using source
  obtain ⟨z,F,n,exec,user,paid,out,frame⟩ := run _ external u S
    (Shared50RecursiveNodeRows.transpose (one_dvd record.rows) x) (price+1000000006*volume prime record+12) (fun _ => False) (by
      intro v
      obtain ⟨z,F,n,exec,same,out,paid⟩ := rows host entry atom W price seed child pos x v D input (fun i => by
        by_cases eq : i = Fin.succ 0
        · subst i; simpa only [D,clearSlots,replaceBank,ite_eq_right external] using left
        · exact (free i eq).1) (fun i ne => (free i ne).2) bt.1 bt.2 bb.2 unused (by
          intro j off
          by_cases t : j = tmp
          · subst j; exact ⟨bt.1.trans tmpSeed.1.symm,bt.2.trans tmpSeed.2.symm⟩
          by_cases b : j = buf
          · subst j; exact ⟨bb.1.trans bufSeed.1.symm,bb.2.trans bufSeed.2.symm⟩
          have away : j ∉ slots := fun h => ((mem _).1 h).elim t (fun h => h.elim b (fun ⟨i,_,eq⟩ => off i eq))
          simpa [D,clearSlots,replaceBank,away] using stock j t b off)
      exact ⟨z,F,n,exec,same,paid,out,fun _ h => h.elim⟩)
  exact ⟨z,F,n,exec,user,paid,out,fun j hj => frame j (Or.inl hj)⟩

/-- Width induction on the row interface used by the MOVE splitter. The
comparison reads the child's headers directly from its off-fan seed. -/
theorem recursivePackedDispatch {T Q : ℕ} {P U X : Type} (cmp : Fin 10 ↪ Fin T)
    (host : P → Pr P T Q prime U) (entry : P) (wide band : Pr P T Q prime U)
    (installed : host entry = recursiveBandDispatch cmp wide band)
    (input : X → CutoffNodeInput) (m price : X → ℕ)
    (src dst : Fin (142081+2) ↪ Fin T) (seed : X → Stacks T prime)
    (effect : ∀ x, (Fin 142081 → Fin (m x) → ZMod 2) → (Fin 142081 → Fin (m x) → ZMod 2) → Prop)
    (apart : ∀ j i, src i ≠ cmp j)
    (headers : ∀ x, ((seed x).R (cmp 0)).length = (input x).w ∧
      (seed x).R (cmp 1) = binSyms (input x).root.width.size (input x).cutoff ∧
      ∀ j : Fin 10, 2 ≤ j.val → (seed x).R (cmp j) = []) :
    let run := fun code x budget => PackedPieceHandoffWithCharge cleanupWeight (m x)
      (effect x) host code src dst (seed x) budget
    let call := fun x => run (.call entry) x (price x)
    let work := fun x => price x-(10000*(input x).cells+2)
    (∀ x, 10000*(input x).cells+2 ≤ price x) →
    (∀ x, 49*((input x).w+1) ≤ 64*(input x).cutoff → run band x (work x)) →
    (∀ x, 64*(input x).cutoff < 49*((input x).w+1) →
      (∀ i : Fin nodeChildren5.length, ∀ y, (input y).node = scheduledChild prime (input x).node i → call y) →
      run wide x (work x)) →
    ∀ x, call x := by
  intro run call work fee base step
  let Job := Σ x, Fin 142081 → Fin (m x) → ZMod 2
  let ready := fun (a : Job) (S : Stacks T prime) =>
    ParentStageWords (fun i => src (i.castAdd 2)) src (m a.1) a.2 S ∧
    ∀ j, (∀ i, src i ≠ j) → S.L j = (seed a.1).L j ∧ S.R j = (seed a.1).R j
  let result := fun (a : Job) (_ F : Stacks T prime) => ∃ y,
    ParentStageWords (fun i => dst (i.castAdd 2)) dst (m a.1) y F ∧ effect a.1 a.2 y
  have dispatch := recursiveDispatchCalls cmp host entry wide band installed
    (fun a : Job => input a.1) ready result (fun a => price a.1) (fun a => fee a.1)
    (by
      intro a S valid
      have same j := (valid.2 (cmp j) (apart j)).2
      obtain ⟨clock,cut,empty⟩ := headers a.1
      exact ⟨(congrArg List.length (same 0)).trans clock,(same 1).trans cut,
        fun j h => (same j).trans (empty j h)⟩)
    (by
      intro a fits u S valid
      obtain ⟨z,F,n,y,exec,paid,user,out⟩ := base a.1 fits a.2 u S valid.1 valid.2
      exact ⟨z,F,n,exec,user,paid,y,out⟩)
    (by
      intro a above children u S valid
      have recur := step a.1 above (by
        intro i x child rows v D words stock
        obtain ⟨z,F,n,exec,user,paid,y,out⟩ := children i ⟨x,rows⟩ child v D ⟨words,stock⟩
        exact ⟨z,F,n,y,exec,paid,user,out⟩)
      obtain ⟨z,F,n,y,exec,paid,user,out⟩ := recur a.2 u S valid.1 valid.2
      exact ⟨z,F,n,exec,user,paid,y,out⟩)
  intro x rows u S words stock
  obtain ⟨z,F,n,exec,user,paid,y,out⟩ := dispatch ⟨x,rows⟩ u S ⟨words,stock⟩
  exact ⟨z,F,n,y,exec,paid,user,out⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
