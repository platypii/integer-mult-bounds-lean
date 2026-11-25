module

public import IntegerMultBounds.MathlibTM2.M6.BitParentControlSeed

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

/-- The role row count is the only MOVE header absent from the saved node record. -/
def recordMoveSources {T : ℕ} (record : Fin 12 → Fin T) (roleRows : Fin T) : Fin 8 → Fin T :=
  ![record 9,record 7,record 5,record 0,record 1,roleRows,record 3,record 6]

theorem loadRecordMoveControls {P U : Type} {T Q : ℕ} (body : P → Pr P T Q prime U)
    (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T) (cut : Fin T)
    (count : Fin 9 ↪ Fin T) (tmp buf : Fin T)
    (unique : (parentMoveReset r fields cut count tmp buf).Nodup)
    (record : Fin 12 → Fin T) (roleRows a b : Fin T) :
    let dst := parentMoveHeaders r fields cut
    let src := recordMoveSources record roleRows
    (∀ i j, dst i ≠ src j) → (∀ i, [src i,dst i,a,b].Nodup) →
    ∃ code, ∀ (p : CutoffNodeInput) u S,
      (∀ i, S.R (record i) = nodeSeedWords p i) →
      S.R roleRows = (Routines.hdr (role p.node 142080) 1).map bitSymbol →
      (∀ j ∈ parentMoveReset r fields cut count tmp buf, S.L j = [] ∧ S.R j = []) →
      S.R a = [] → S.R b = [] →
      ∃ z F t, Exec body code (mk u S) t (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F t (300*p.cells) ∧ MoveControls p r fields cut count tmp buf F ∧
        F.R (r 0) = List.replicate p.w blank ∧ F.L = S.L ∧ ∀ j, (∀ i, dst i ≠ j) → F.R j = S.R j := by
  intro dst src apart ports
  have nd := List.nodup_append.mp unique
  let bank : Fin 8 ↪ Fin T := ⟨dst,List.nodup_ofFn.mp nd.1⟩
  obtain ⟨code,load⟩ := installChildSeed body bank (Function.Embedding.refl _) src a b apart ports
  refine ⟨code,?_⟩
  intro p u S words rows clear ha hb
  let seed : Stacks 8 prime := ⟨[],[],fun _ => [],S.R ∘ src⟩
  have mem i : dst i ∈ parentMoveReset r fields cut count tmp buf :=
    List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  obtain ⟨z,R,t,exec,user,paid,filled,off⟩ := load seed u S (fun _ => rfl) (fun i => (clear _ (mem i)).2) ha hb
  have val (i : Fin 8) : R (dst i) = S.R (src i) := filled i (fun h => (h i rfl).elim)
  let F := {S with R := R}
  have ctrl : MoveControls p r fields cut count tmp buf F := by
    refine ⟨fun i => (clear _ (mem i)).1,?_,?_,?_,?_,?_,?_⟩
    · intro k hk
      have free := clear k (List.mem_append_right _ hk)
      exact ⟨free.1,(off k (fun i => nd.2.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩) _ hk)).trans free.2⟩
    · have clock := (val 0).trans (words 9)
      change R (r 0) = List.replicate p.w blank at clock
      change (R (r 0)).length = _
      rw [clock,List.length_replicate]
    · exact (val 1).trans (words 7)
    · exact (val 2).trans (words 5)
    · intro j h₃ h₄
      fin_cases j <;> first | contradiction | exact (val 4).trans (words 1) | exact (val 5).trans rows |
        exact (val 6).trans (words 3) | exact (val 7).trans (words 6)
    · exact (val 3).trans (words 0)
  have budget := parentMoveHeaderBill p F r fields cut ctrl.clock ctrl.radix ctrl.middle ctrl.stop ctrl.inherited
  have eq : (fun i => F.R (dst i)) = seed.R := funext val
  change 2*seedLoadBill (fun i => F.R (dst i))+4*8+1 ≤ 600*p.cells at budget
  rw [eq] at budget
  exact ⟨z,F,t,exec,user,fun js nd => (paid js nd).trans (Nat.add_le_add_left
    (show seedLoadBill seed.R ≤ 300*p.cells by omega) _),ctrl,(val 0).trans (words 9),rfl,off⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
