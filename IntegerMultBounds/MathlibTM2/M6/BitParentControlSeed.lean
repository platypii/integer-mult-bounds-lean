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
    (distinct : (parentMoveReset r fields cut count tmp buf).Nodup)
    (clock : List (Fin (prime+4))) (length : clock.length = p.w) :
    ∃ S : Stacks T prime, MoveControls p r fields cut count tmp buf S ∧ S.R (r 0) = clock ∧
      ∀ k, (∀ j, parentMoveHeaders r fields cut j ≠ k) → S.L k = [] ∧ S.R k = [] := by
  classical
  let header := parentMoveHeaders r fields cut
  have nd := List.nodup_append.mp distinct
  let ports : Fin 8 ↪ Fin T := ⟨header,List.nodup_ofFn.mp nd.1⟩
  let field := fun i : Fin 6 => (Routines.hdr (role p.node 142080) i).map (bitSymbol (a := prime))
  let words : Fin 8 → List (Fin (prime+4)) :=
    ![clock,binSyms (prime^(p.w+1)).size (prime^(p.w+1)),
      (Routines.hdr p.node 4).map bitSymbol,binSyms p.root.width.size p.cutoff,field 0,field 1,field 2,field 5]
  let S : Stacks T prime := ⟨[],[],fun _ => [],embExt ports words (fun _ => [])⟩
  have value j : S.R (header j) = words j := embExt_apply ports.injective words (fun _ => []) j
  have free k (off : ∀ j, header j ≠ k) : S.L k = [] ∧ S.R k = [] := ⟨rfl,embExt_off words (fun _ => []) off⟩
  refine ⟨S,⟨fun _ => rfl,?_,?_,value 1,value 2,?_,value 3⟩,value 0,free⟩
  · intro k hk
    apply free
    intro j eq
    exact nd.2.2 (header j) (List.mem_ofFn.mpr ⟨j,rfl⟩) k hk eq
  · rw [show r 0 = header 0 from rfl,value]
    exact length
  · intro j h₃ h₄
    fin_cases j <;> first | contradiction | exact value 4 | exact value 5 | exact value 6 | exact value 7

/-- Install the eight live control words for every scheduled COPY window.
Only destination right stacks change. The same two scratch tapes serve all copies. -/
theorem installCopyControlHeaders {T H Q : ℕ} {P U : Type} (body : P → Pr P H Q prime U)
    (parent : Fin T ↪ Fin H) (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T) (cut : Fin T)
    (count : Fin 9 ↪ Fin T) (tmp buf : Fin T)
    (target : (Fin Certificates.PR589.Copy.lifecycles.length × Fin 8) ↪ Fin H) (copyTmp copySaved : Fin H)
    (apart : ∀ i j, target i ≠ parent (parentMoveHeaders r fields cut j))
    (regs : ∀ i, [parent (parentMoveHeaders r fields cut i.2),target i,copyTmp,copySaved].Nodup) :
    let headers := parentMoveHeaders r fields cut
    ∃ code : Pr P H Q prime U, ∀ (p : CutoffNodeInput) u S,
      MoveControls p r fields cut count tmp buf (embStk parent S) →
      (∀ i, S.R (target i) = []) → S.R copyTmp = [] → S.R copySaved = [] →
      ∃ z F n, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧ CleanupBound S F n (2700*p.cells) ∧
        F.L = S.L ∧ (∀ i, F.R (target i) = S.R (parent (headers i.2))) ∧
        ∀ k, (∀ i, target i ≠ k) → F.R k = S.R k := by
  intro headers
  let J := Fin Certificates.PR589.Copy.lifecycles.length
  let order : J × Fin 8 ≃ Fin (Certificates.PR589.Copy.lifecycles.length*8) := finProdFinEquiv
  let slots := order.symm.toEmbedding.trans target
  let source := fun i => parent (headers (order.symm i).2)
  obtain ⟨code,load⟩ := installChildSeed body slots (Function.Embedding.refl _) source copyTmp copySaved
    (fun i j => apart _ _) (fun i => regs (order.symm i))
  refine ⟨code,?_⟩
  intro p u S controls vacant ht hs
  let seed : Stacks (Certificates.PR589.Copy.lifecycles.length*8) prime :=
    ⟨[],[],fun _ => [],fun i => S.R (source i)⟩
  obtain ⟨v,R,n,exec,user,paid,loaded,frame⟩ := load seed u S (fun _ => rfl)
    (fun i => vacant _) ht hs
  refine ⟨v,_,n,exec,user,?_,rfl,?_,fun k off => frame k (fun j => off (order.symm j))⟩
  · intro js nd
    apply (paid js nd).trans
    apply Nat.add_le_add_left
    let word := fun j => S.R (parent (headers j))
    let fee := fun j => 8*(word j).length+6
    have total : (∑ i, fee (order.symm i).2) = 9*(∑ j, fee j) := by
      rw [← order.sum_comp, Fintype.sum_prod_type]
      simp [J,Certificates.PR589.Copy.copy_count]
    have bill := parentMoveHeaderBill p (embStk parent S) r fields cut controls.clock controls.radix
      controls.middle controls.stop controls.inherited
    change 2*((∑ j, fee j)+1)+4*8+1 ≤ 600*p.cells at bill
    change (∑ i, fee (order.symm i).2)+1 ≤ 2700*p.cells
    rw [total]
    omega
  · intro i
    have eq := loaded (order i) (fun off => (off (order i) rfl).elim)
    simpa only [slots,source,seed,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,
      Function.Embedding.refl_apply,Equiv.symm_apply_apply] using eq

end IntegerMultBounds.MathlibTM2.M6.BitNode
