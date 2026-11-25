module

public import IntegerMultBounds.MathlibTM2.M6.BitLoadedRecordControls

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)

/-- Keep the saved record and the divider outside the worker, so their contents
never enter its blank-tape precondition. -/
theorem wideRecordEntry {P U : Type} {T Q : ℕ} (source : Fin 9 ↪ Fin T)
    (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T) (cut : Fin T)
    (count : Fin 9 ↪ Fin T) (tmp buf : Fin T)
    (unique : (parentMoveReset r fields cut count tmp buf).Nodup)
    (distinct : tmp ≠ buf)
    (off : ∀ i j, j ∈ parentMoveReset r fields cut count tmp buf → source i ≠ j)
    (capacity : (fun {q : ℕ} (_ : Program 38 q prime) => q) (RecursiveRowsNodeHeaders.program 142080) ≤ Q) :
    let work := Fin.castAddEmb (12+(80+273)) (n := T)
    let extra := Fin.natAddEmb T (m := 12+(80+273))
    let record := (Fin.castAddEmb (80+273) (n := 12)).trans extra
    let bank := (Fin.natAddEmb 12 (m := 80+273)).trans extra
    ∀ body : P → Pr P (T+(12+(80+273))) Q prime U, ∃ code rate, ∀ (p : CutoffNodeInput) u S,
      (∀ i, S.R (record i) = nodeSeedWords p i) →
      (∀ i, S.L (bank i) = [] ∧ S.R (bank i) = []) →
      (∀ i, S.L (work (source i)) = [] ∧ S.R (work (source i)) = []) →
      (∀ j ∈ parentMoveReset r fields cut count tmp buf, S.L (work j) = [] ∧ S.R (work j) = []) →
      ∃ z F t, Exec body code (mk u S) t (mk z F) ∧ z.user = u.user ∧ CleanupBound S F t (rate*p.cells) ∧
        MoveControls p r fields cut count tmp buf (embStk work F) ∧
        (∀ i, F.L (work (source i)) = [] ∧ F.R (work (source i)) = sweepSeedWords p i.succ) ∧
        ∀ k, (∀ i, parentMoveHeaders r fields cut i ≠ k) → (∀ i, source i ≠ k) →
          F.L (work k) = S.L (work k) ∧ F.R (work k) = S.R (work k) := by
  intro work extra record bank body
  let reset := parentMoveReset r fields cut count tmp buf
  have mapped : parentMoveReset (r.trans work) (work ∘ fields) (work cut) (count.trans work) (work tmp) (work buf) =
      reset.map work := by
    simp only [reset,parentMoveReset,parentMoveScratch,List.map_append,List.map_ofFn,List.map_cons,List.map_nil]
    rfl
  have head i : parentMoveHeaders (r.trans work) (work ∘ fields) (work cut) i = work (parentMoveHeaders r fields cut i) := by
    fin_cases i <;> rfl
  have away (i : Fin T) (j : Fin (12+(80+273))) : work i ≠ extra j := by
    intro h
    have e := congrArg Fin.val h
    change i.val = T+j.val at e
    omega
  have br (i : Fin (80+273)) (j : Fin 12) : bank i ≠ record j := by
    apply extra.injective.ne
    intro h
    have e := congrArg Fin.val h
    change 12+i.val = j.val at e
    omega
  have scratch : tmp ∈ reset ∧ buf ∈ reset := by simp [reset,parentMoveReset,parentMoveScratch]
  obtain ⟨code,C,load⟩ := prepareWideRecord body (source.trans work) bank record (r.trans work) (work ∘ fields)
    (work cut) (count.trans work) (work tmp) (work buf) (mapped ▸ unique.map work.injective) capacity br (by
      intro i j hj
      rw [mapped] at hj
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
      exact (away _ _).symm) (fun j => ⟨(away _ _).symm,(away _ _).symm⟩)
    (fun i j => head i ▸ away _ _) (fun i j => (away _ _).symm) (by
      intro i j hj
      rw [mapped] at hj
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
      exact work.injective.ne (off i k hk)) (fun i j => away _ _) (by
      intro i
      simp [List.nodup_cons,Function.Embedding.trans_apply,fun k j => (show record j ≠ work k from (away _ _).symm),
        work.injective.eq_iff,off i tmp scratch.1,off i buf scratch.2,distinct])
  refine ⟨code,C,?_⟩
  intro p u S words vacant blank clean
  obtain ⟨z,F,t,exec,user,cost,ready,_,loaded,frame⟩ := load p u S words (fun i => (blank i).2) vacant (by
    intro j hj
    rw [mapped] at hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    exact clean k hk)
  refine ⟨z,F,t,exec,user,cost,?_,fun i => ⟨(loaded i).1.trans (blank i).1,(loaded i).2⟩,?_⟩
  · refine ⟨fun i => by simpa only [head,embStk,Function.comp_apply] using ready.left i,?_,ready.clock,ready.radix,ready.middle,ready.inherited,ready.stop⟩
    intro k hk
    apply ready.scratch
    have eq : parentMoveScratch (r.trans work) (count.trans work) (work tmp) (work buf) =
        (parentMoveScratch r count tmp buf).map work := by
      simp only [parentMoveScratch,List.map_append,List.map_ofFn,List.map_cons,List.map_nil]
      rfl
    rw [eq]
    exact List.mem_map.mpr ⟨k,hk,rfl⟩
  · intro k nh ns
    exact frame _ (fun i => (away _ _).symm) (fun i => head i ▸ work.injective.ne (nh i))
      (fun i => work.injective.ne (ns i))

/-- Run a packed node from a saved record and a live fan. The archive stays
outside the embedded program and the two cleanup estimates compose. -/
theorem runWideRecord {P U : Type} {T b Q : ℕ} (body : P → Pr P T Q prime U) (program : Pr P T Q prime U)
    (fan out : Fin (142081+2) ↪ Fin T) (parent : Fin b ↪ Fin T) (source : Fin 9 ↪ Fin T)
    (fp : ∀ i j, fan i ≠ parent j) (fs : ∀ i j, fan i ≠ source j) (ps : ∀ i j, parent i ≠ source j)
    (r : Fin 38 ↪ Fin b) (fields : Fin 6 → Fin b) (cut : Fin b) (count : Fin 9 ↪ Fin b) (tmp buf : Fin b)
    (unique : (parentMoveReset r fields cut count tmp buf).Nodup) (distinct : tmp ≠ buf)
    (capacity : (fun {q : ℕ} (_ : Program 38 q prime) => q) (RecursiveRowsNodeHeaders.program 142080) ≤ Q) :
    let work := Fin.castAddEmb (12+(80+273)) (n := T)
    let extra := Fin.natAddEmb T (m := 12+(80+273))
    let record := (Fin.castAddEmb (80+273) (n := 12)).trans extra
    let bank := (Fin.natAddEmb 12 (m := 80+273)).trans extra
    let host := fun f => embProg work id (body f)
    ∃ code rate, ∀ (p : CutoffNodeInput) price (effect : (Fin 142081 → Fin p.cells → ZMod 2) → (Fin 142081 → Fin p.cells → ZMod 2) → Prop),
      (∀ x u S, ParentStageWords (fun i => fan (i.castAdd 2)) fan p.cells x S →
        MoveControls p r fields cut count tmp buf (embStk parent S) →
        (∀ i, S.L (source i) = [] ∧ S.R (source i) = sweepSeedWords p i.succ) →
        (∀ j, (∀ i, fan i ≠ j) → (∀ i, parent i ≠ j) → (∀ i, source i ≠ j) → S.L j = [] ∧ S.R j = []) →
        ∃ z F n y, Exec body program (mk u S) n (mk z F) ∧ CleanupBound S F n price ∧ z.user = u.user ∧
          ParentStageWords (fun i => out (i.castAdd 2)) out p.cells y F ∧ effect x y) →
      ∀ x u S, ParentStageWords (fun i => work (fan (i.castAdd 2))) (fan.trans work) p.cells x S →
        (∀ i, S.R (record i) = nodeSeedWords p i) → (∀ i, S.L (bank i) = [] ∧ S.R (bank i) = []) →
        (∀ j, (∀ i, fan i ≠ j) → S.L (work j) = [] ∧ S.R (work j) = []) →
        ∃ z F n y, Exec host code (mk u S) n (mk z F) ∧ CleanupBound S F n (rate*p.cells+price) ∧ z.user = u.user ∧
          ParentStageWords (fun i => work (out (i.castAdd 2))) (out.trans work) p.cells y F ∧ effect x y := by
  intro work extra record bank host
  let reset := parentMoveReset r fields cut count tmp buf
  have mapped : parentMoveReset (r.trans parent) (parent ∘ fields) (parent cut) (count.trans parent)
      (parent tmp) (parent buf) = reset.map parent := by
    simp only [reset,parentMoveReset,parentMoveScratch,List.map_append,List.map_ofFn,List.map_cons,List.map_nil]
    rfl
  have head i : parentMoveHeaders (r.trans parent) (parent ∘ fields) (parent cut) i =
      parent (parentMoveHeaders r fields cut i) := by fin_cases i <;> rfl
  obtain ⟨load,C,enter⟩ := wideRecordEntry source (r.trans parent) (parent ∘ fields) (parent cut)
    (count.trans parent) (parent tmp) (parent buf) (mapped ▸ unique.map parent.injective)
    (parent.injective.ne distinct) (by
      intro i j hj
      rw [mapped] at hj
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
      exact (ps k i).symm) capacity host
  refine ⟨load.seq (embProg work id program),C,?_⟩
  intro p price effect run x u S words saved vacant clear
  obtain ⟨v,A,a,start,user,paid,ready,loaded,frame⟩ := enter p u S saved vacant
    (fun i => clear _ (fun j => fs j i)) (by
      intro j hj
      rw [mapped] at hj
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
      exact clear _ (fun i => fp i k))
  have atFan i := frame (fan i) (fun j => head j ▸ (fp i _).symm) (fun j => (fs i j).symm)
  have input : ParentStageWords (fun i => fan (i.castAdd 2)) fan p.cells x (embStk work A) := by
    refine ⟨fun i => (atFan _).1.trans (words.left i),fun i => (atFan _).2.trans (words.right i),?_⟩
    intro j z
    change _ = readAt blank (A.L (work (fan (j.natAdd 142081)))) (A.R (work (fan (j.natAdd 142081)))) _
    obtain ⟨hl,hr⟩ := atFan (j.natAdd 142081)
    change A.L (work _) = S.L (work _) at hl
    change A.R (work _) = S.R (work _) at hr
    rw [hl,hr]
    exact words.controls j z
  have controls : MoveControls p r fields cut count tmp buf (embStk parent (embStk work A)) := by
    refine ⟨fun i => by simpa only [head,embStk,Function.comp_apply] using ready.left i,?_,
      ready.clock,ready.radix,ready.middle,ready.inherited,ready.stop⟩
    intro k hk
    apply ready.scratch
    have eq : parentMoveScratch (r.trans parent) (count.trans parent) (parent tmp) (parent buf) =
        (parentMoveScratch r count tmp buf).map parent := by
      simp only [parentMoveScratch,List.map_append,List.map_ofFn,List.map_cons,List.map_nil]
      rfl
    rw [eq]
    exact List.mem_map.mpr ⟨k,hk,rfl⟩
  obtain ⟨q,B,n,y,exec,cost,same,output,action⟩ := run x (embDn work v) (embStk work A) input controls loaded (by
    intro j nf np ns
    have kept := frame j (fun i => head i ▸ np _) (fun i => (ns i))
    exact ⟨kept.1.trans (clear j nf).1,kept.2.trans (clear j nf).2⟩)
  obtain ⟨z,F,finish,_,last,view,away⟩ := exec_emb work.injective (body' := host) (ι := id)
    (fun _ => rfl) exec v rfl A rfl
  rw [← view] at cost output
  exact ⟨z,F,_,y,start.seq finish,paid.seq (cost.place work away),last.trans (same.trans user),
    ⟨output.left,output.right,output.controls⟩,action⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
