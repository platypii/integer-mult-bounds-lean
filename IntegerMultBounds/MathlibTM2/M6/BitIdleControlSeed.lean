module

public import IntegerMultBounds.MathlibTM2.M6.BitParentControlSeed

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)

/-- Copy the live parent's control words into the idle worker. The shared
payload may already be occupied and all tapes outside the eight headers survive. -/
theorem installIdleControls {T Z Q : ℕ} {P U : Type} (body : P → Pr P Z Q prime U)
    (parent worker : Fin T ↪ Fin Z) (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T) (cut : Fin T)
    (count : Fin 9 ↪ Fin T) (tmp buf : Fin T) (copyTmp copySaved : Fin Z)
    (distinct : (parentMoveReset r fields cut count tmp buf).Nodup) :
    let header := parentMoveHeaders r fields cut
    (∀ i j, worker (header i) ≠ parent (header j)) →
    (∀ i, [parent (header i),worker (header i),copyTmp,copySaved].Nodup) →
    ∃ code, ∀ (p : CutoffNodeInput) u S,
      MoveControls p r fields cut count tmp buf (embStk parent S) →
      (∀ j ∈ parentMoveReset r fields cut count tmp buf, S.L (worker j) = [] ∧ S.R (worker j) = []) →
      S.R copyTmp = [] → S.R copySaved = [] →
      ∃ z F n, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧ CleanupBound S F n (300*p.cells) ∧
        MoveControls p r fields cut count tmp buf (embStk worker F) ∧ F.L = S.L ∧
        ∀ k, (∀ i, worker (header i) ≠ k) → F.R k = S.R k := by
  intro header off regs
  have nd := List.nodup_append.mp distinct
  let ports : Fin 8 ↪ Fin T := ⟨header,List.nodup_ofFn.mp nd.1⟩
  let target : (Fin 1 × Fin 8) ↪ Fin Z := ⟨fun i => worker (ports i.2),fun i j eq =>
    Prod.ext (Subsingleton.elim _ _) (ports.injective (worker.injective eq))⟩
  obtain ⟨code,run⟩ := installWindowControlHeaders body parent r fields cut count tmp buf target copyTmp copySaved
    (fun i j => off i.2 j) (fun i => regs i.2)
  refine ⟨code,?_⟩
  intro p u S ctrl vacant ht hs
  have mem i : header i ∈ parentMoveReset r fields cut count tmp buf :=
    List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  obtain ⟨z,F,n,exec,user,paid,left,loaded,frame⟩ := run p u S ctrl (fun i => (vacant _ (mem i.2)).2) ht hs
  have keep k (away : ∀ i, worker (header i) ≠ k) := frame k (fun i => away i.2)
  refine ⟨z,F,n,exec,user,by simpa using paid,ctrl.restore ?_,left,keep⟩
  intro j hj
  rcases List.mem_append.mp hj with h | h
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨(congrFun left _).trans ((vacant _ (mem i)).1.trans (ctrl.left i).symm),loaded (0,i)⟩
  · have noHit i : worker (header i) ≠ worker j :=
      fun eq => nd.2.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩) _ h (worker.injective eq)
    exact ⟨(congrFun left _).trans ((vacant j hj).1.trans (ctrl.scratch j h).1.symm),
      (keep _ noHit).trans ((vacant j hj).2.trans (ctrl.scratch j h).2.symm)⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
