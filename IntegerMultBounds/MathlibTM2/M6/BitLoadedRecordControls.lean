module

public import IntegerMultBounds.MathlibTM2.M6.BitRecordRoleRows
public import IntegerMultBounds.MathlibTM2.M6.BitRecordMoveControls

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)

/-- Initialize the MOVE controls from the twelve saved words on the caller.
The divider, its archive loader and the eight header copies share one bill. -/
theorem prepareRecordMoveControls {P U : Type} {T Q : ℕ} (body : P → Pr P T Q prime U)
    (bank : Fin (80+273) ↪ Fin T) (record : Fin 12 → Fin T)
    (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T) (cut : Fin T)
    (count : Fin 9 ↪ Fin T) (tmp buf : Fin T)
    (unique : (parentMoveReset r fields cut count tmp buf).Nodup)
    (capacity : (fun {q : ℕ} (_ : Program 38 q prime) => q) (RecursiveRowsNodeHeaders.program 142080) ≤ Q)
    (outside : ∀ i j, bank i ≠ record j)
    (disjoint : ∀ i j, j ∈ parentMoveReset r fields cut count tmp buf → bank i ≠ j)
    (scratchOff : ∀ j, record j ≠ tmp ∧ record j ≠ buf)
    (separate : ∀ i j, parentMoveHeaders r fields cut i ≠ record j) :
    ∃ code rate, ∀ (p : CutoffNodeInput) u S,
      (∀ i, S.R (record i) = nodeSeedWords p i) →
      (∀ i, S.L (bank i) = [] ∧ S.R (bank i) = []) →
      (∀ j ∈ parentMoveReset r fields cut count tmp buf, S.L j = [] ∧ S.R j = []) →
      ∃ z F t, Exec body code (mk u S) t (mk z F) ∧ z.user = u.user ∧ CleanupBound S F t (rate*p.cells) ∧
        MoveControls p r fields cut count tmp buf F ∧ F.R (r 0) = List.replicate p.w blank ∧
        ∀ k, (∀ i, bank i ≠ k) → (∀ i, parentMoveHeaders r fields cut i ≠ k) →
          F.L k = S.L k ∧ F.R k = S.R k := by
  let src := fun j : Fin 9 => record (j.succ.castAdd 2)
  have ports (i : Fin 9) : [src i,bank (parentArchivePorts i),bank 0,bank 1].Nodup := by
    have h := (by decide : ∀ i, parentArchivePorts i ≠ 0 ∧ parentArchivePorts i ≠ 1) i
    simp [src,List.nodup_cons,fun k j => (outside k j).symm,bank.injective.eq_iff,h]
  obtain ⟨setup,init⟩ := loadParentArchiveSeed body bank src (bank 0) (bank 1) (fun _ _ => outside _ _) ports
  obtain ⟨divider,C,divide⟩ := recordRoleRows body bank capacity
  let dst := parentMoveHeaders r fields cut
  let sources := recordMoveSources record (bank 39)
  have member i : dst i ∈ parentMoveReset r fields cut count tmp buf :=
    List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have apart i j : dst i ≠ sources j := by
    fin_cases j <;> first | exact separate i _ | exact (disjoint 39 _ (member i)).symm
  have mt : tmp ∈ parentMoveScratch r count tmp buf := by simp [parentMoveScratch]
  have mb : buf ∈ parentMoveScratch r count tmp buf := by simp [parentMoveScratch]
  have resetT := List.mem_append_right (List.ofFn dst) mt
  have resetB := List.mem_append_right (List.ofFn dst) mb
  have regs i : [sources i,dst i,tmp,buf].Nodup := by
    have nd := (List.nodup_append.mp unique).2.2
    have hd : dst i ∈ List.ofFn dst := List.mem_ofFn.mpr ⟨i,rfl⟩
    have st : sources i ≠ tmp := by fin_cases i <;> first | exact (scratchOff _).1 | exact disjoint 39 _ resetT
    have sb : sources i ≠ buf := by fin_cases i <;> first | exact (scratchOff _).2 | exact disjoint 39 _ resetB
    have tb : tmp ≠ buf := by
      have distinct := (List.nodup_append.mp unique).2.1
      simp only [parentMoveScratch,List.nodup_append,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at distinct
      tauto
    simp [List.nodup_cons,(apart i i).symm,st,sb,nd _ hd _ mt,nd _ hd _ mb,tb]
  obtain ⟨move,install⟩ := loadRecordMoveControls body r fields cut count tmp buf unique record (bank 39) tmp buf apart regs
  refine ⟨setup.seq (divider.seq move),(133*142080+65)+(C+300),?_⟩
  intro p u S words vacant clear
  obtain ⟨v,A,a,start,user,paid,stored,off⟩ := init p.node p.w u S (fun i => by simpa only [src,nodeSeedWords,Fin.addCases_left,sweepSeedWords,Fin.cons_succ] using words (i.succ.castAdd 2))
    vacant (vacant 0).2 (vacant 1).2
  have ready : ParentArchiveInput p.node p.w (embStk bank A) :=
    parentInput_congr (funext fun i => (stored i).1.symm) (funext fun i => (stored i).2.symm)
      (parentArchiveSeed_ready p.node p.w)
  obtain ⟨q,B,b,next,same,bill,rows,away⟩ := divide p v A ready
  have kept k h : B.L k = S.L k ∧ B.R k = S.R k :=
    ⟨(away k h).1.trans (off k h).1,(away k h).2.trans (off k h).2⟩
  have blank k (hk : k ∈ parentMoveReset r fields cut count tmp buf) : B.L k = [] ∧ B.R k = [] :=
    ⟨(kept k (fun i => disjoint i k hk)).1.trans (clear k hk).1,
     (kept k (fun i => disjoint i k hk)).2.trans (clear k hk).2⟩
  obtain ⟨z,F,t,finish,last,cost,controls,clock,left,frame⟩ := install p q B
    (fun j => (kept _ (fun i => outside i j)).2.trans (words j)) rows blank (blank _ resetT).2 (blank _ resetB).2
  have setupPaid : CleanupBound S A a ((133*142080+65)*p.cells) := fun js h =>
    (paid js h).trans (Nat.add_le_add_left (archiveSeedLoadCost p) _)
  refine ⟨z,F,_,start.seq (next.seq finish),last.trans (same.trans user),?_,controls,clock,?_⟩
  · simpa only [Nat.add_mul] using setupPaid.seq (bill.seq cost)
  · intro k outsideBank outsideMove
    exact ⟨(congrFun left k).trans (kept k outsideBank).1,(frame k outsideMove).trans (kept k outsideBank).2⟩

/-- Load the parent controls and the worker's nine source tapes from one saved record. -/
theorem prepareWideRecord {P U : Type} {T Q : ℕ} (body : P → Pr P T Q prime U)
    (source : Fin 9 ↪ Fin T) (bank : Fin (80+273) ↪ Fin T) (record : Fin 12 → Fin T)
    (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T) (cut : Fin T)
    (count : Fin 9 ↪ Fin T) (tmp buf : Fin T)
    (unique : (parentMoveReset r fields cut count tmp buf).Nodup)
    (capacity : (fun {q : ℕ} (_ : Program 38 q prime) => q) (RecursiveRowsNodeHeaders.program 142080) ≤ Q)
    (outside : ∀ i j, bank i ≠ record j)
    (disjoint : ∀ i j, j ∈ parentMoveReset r fields cut count tmp buf → bank i ≠ j)
    (scratchOff : ∀ j, record j ≠ tmp ∧ record j ≠ buf)
    (separate : ∀ i j, parentMoveHeaders r fields cut i ≠ record j)
    (sourceBank : ∀ i j, bank i ≠ source j)
    (sourceReset : ∀ i j, j ∈ parentMoveReset r fields cut count tmp buf → source i ≠ j)
    (sourceRecord : ∀ i j, source i ≠ record j)
    (ports : ∀ i : Fin 9, [record (i.succ.castAdd 2),source i,tmp,buf].Nodup) :
    ∃ code rate, ∀ (p : CutoffNodeInput) u S,
      (∀ i, S.R (record i) = nodeSeedWords p i) →
      (∀ i, S.R (source i) = []) →
      (∀ i, S.L (bank i) = [] ∧ S.R (bank i) = []) →
      (∀ j ∈ parentMoveReset r fields cut count tmp buf, S.L j = [] ∧ S.R j = []) →
      ∃ z F t, Exec body code (mk u S) t (mk z F) ∧ z.user = u.user ∧ CleanupBound S F t (rate*p.cells) ∧
        MoveControls p r fields cut count tmp buf F ∧ F.R (r 0) = List.replicate p.w blank ∧
        (∀ i, F.L (source i) = S.L (source i) ∧ F.R (source i) = sweepSeedWords p i.succ) ∧
        ∀ k, (∀ i, bank i ≠ k) → (∀ i, parentMoveHeaders r fields cut i ≠ k) →
          (∀ i, source i ≠ k) → F.L k = S.L k ∧ F.R k = S.R k := by
  obtain ⟨copy,load⟩ := installChildSeed body source (Function.Embedding.refl _)
    (fun i : Fin 9 => record (i.succ.castAdd 2)) tmp buf (fun i j => sourceRecord i _) ports
  obtain ⟨move,C,prepare⟩ := prepareRecordMoveControls body bank record r fields cut count tmp buf
    unique capacity outside disjoint scratchOff separate
  refine ⟨copy.seq move,(133*142080+65)+C,?_⟩
  intro p u S words empty vacant clear
  let seed : Stacks 9 prime := ⟨[],[],fun _ => [],fun i => sweepSeedWords p i.succ⟩
  have scratch : tmp ∈ parentMoveReset r fields cut count tmp buf ∧ buf ∈ parentMoveReset r fields cut count tmp buf := by
    simp [parentMoveReset,parentMoveScratch]
  obtain ⟨v,R,n,start,user,paid,stored,off⟩ := load seed u S
    (fun i => by simpa only [nodeSeedWords,Fin.addCases_left,seed,Function.Embedding.refl_apply] using words (i.succ.castAdd 2))
    empty (clear _ scratch.1).2 (clear _ scratch.2).2
  let A := {S with R := R}
  have cost : CleanupBound S A n ((133*142080+65)*p.cells) := by
    have bill := archiveSeedLoadCost p
    change seedLoadBill seed.R+31 ≤ _ at bill
    exact fun js nd => (paid js nd).trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) bill) _)
  obtain ⟨z,F,t,finish,last,bill,ready,clock,frame⟩ := prepare p v A
    (fun i => (off _ (fun j => sourceRecord j i)).trans (words i))
    (fun i => ⟨(vacant i).1,(off _ (fun j => (sourceBank i j).symm)).trans (vacant i).2⟩)
    (fun k hk => ⟨(clear k hk).1,(off _ (fun i => sourceReset i k hk)).trans (clear k hk).2⟩)
  refine ⟨z,F,_,start.seq finish,last.trans user,by simpa only [Nat.add_mul] using cost.seq bill,ready,clock,?_,?_⟩
  · intro i
    have kept := frame _ (fun j => sourceBank j i) (fun j => (sourceReset i _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j,rfl⟩))).symm)
    exact ⟨kept.1,kept.2.trans (stored i (fun h => (h i rfl).elim))⟩
  · intro k bk hd src
    have kept := frame k bk hd
    exact ⟨kept.1,kept.2.trans (off k src)⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
