module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledRestoredMove

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

/-- Only the eight parent headers carry data in the initial MOVE controls. -/
theorem parentControlSeed {T : ℕ} (p : CutoffNodeInput) (r : Fin 38 ↪ Fin T)
    (fields : Fin 6 → Fin T) (cut : Fin T) (count : Fin 9 ↪ Fin T) (tmp buf : Fin T)
    (distinct : (parentMoveReset r fields cut count tmp buf).Nodup) :
    ∃ S : Stacks T prime, MoveControls p r fields cut count tmp buf S ∧
      ∀ k, (∀ j, parentMoveHeaders r fields cut j ≠ k) → S.L k = [] ∧ S.R k = [] := by
  classical
  let header := parentMoveHeaders r fields cut
  have nd := List.nodup_append.mp distinct
  let ports : Fin 8 ↪ Fin T := ⟨header,List.nodup_ofFn.mp nd.1⟩
  let field := fun i : Fin 6 => (Routines.hdr (role p.node 142080) i).map (bitSymbol (a := prime))
  let words : Fin 8 → List (Fin (prime+4)) :=
    ![List.replicate p.w separator,binSyms (prime^(p.w+1)).size (prime^(p.w+1)),
      (Routines.hdr p.node 4).map bitSymbol,binSyms p.root.width.size p.cutoff,field 0,field 1,field 2,field 5]
  let S : Stacks T prime := ⟨[],[],fun _ => [],embExt ports words (fun _ => [])⟩
  have value j : S.R (header j) = words j := embExt_apply ports.injective words (fun _ => []) j
  have free k (off : ∀ j, header j ≠ k) : S.L k = [] ∧ S.R k = [] := ⟨rfl,embExt_off words (fun _ => []) off⟩
  refine ⟨S,⟨fun _ => rfl,?_,?_,value 1,value 2,?_,value 3⟩,free⟩
  · intro k hk
    apply free
    intro j eq
    exact nd.2.2 (header j) (List.mem_ofFn.mpr ⟨j,rfl⟩) k hk eq
  · rw [show r 0 = header 0 from rfl,value]
    exact List.length_replicate
  · intro j h₃ h₄
    fin_cases j <;> first | contradiction | exact value 4 | exact value 5 | exact value 6 | exact value 7

end IntegerMultBounds.MathlibTM2.M6.BitNode
