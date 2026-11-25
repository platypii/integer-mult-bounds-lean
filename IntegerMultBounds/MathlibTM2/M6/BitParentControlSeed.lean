module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledRestoredMove
public import IntegerMultBounds.MathlibTM2.M6.BitAllocatedPhaseSeed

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

/-- Saving caller tapes charges each live control header at most a linear
amount. The caller supplies the bound for its other saved tapes. -/
theorem MoveControls.savedStock {T H p r fields cut count tmp buf} {S : Stacks H prime}
    (base : Fin T ↪ Fin H)
    (controls : MoveControls p r fields cut count tmp buf (embStk base S))
    (slots : List (Fin H)) (stock : ℕ)
    (other : ∀ k ∈ slots, (∀ j, base (parentMoveHeaders r fields cut j) ≠ k) →
      cleanupWeight (S.L k) (S.R k) ≤ stock) :
    tapeCharge cleanupWeight slots S ≤ slots.length * max (600*p.cells) stock := by
  let header := base ∘ parentMoveHeaders r fields cut
  let fee := fun j => 8*(S.R (header j)).length+6
  have bill := parentMoveHeaderBill p (embStk base S) r fields cut controls.clock controls.radix
    controls.middle controls.stop controls.inherited
  change 2*((∑ j, fee j)+1)+4*8+1 ≤ 600*p.cells at bill
  induction slots with
  | nil => simp [tapeCharge]
  | cons k slots ih =>
    have bound : cleanupWeight (S.L k) (S.R k) ≤ max (600*p.cells) stock := by
      by_cases hit : ∃ j, header j = k
      · obtain ⟨j,rfl⟩ := hit
        have part : fee j ≤ ∑ i, fee i :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (fee i)) (Finset.mem_univ j)
        apply le_trans _ (Nat.le_max_left _ _)
        have left : S.L (header j) = [] := controls.left j
        simp only [cleanupWeight,left,List.length_nil,Nat.mul_zero,Nat.zero_add]
        dsimp [fee,header] at part bill ⊢
        omega
      · exact (other k List.mem_cons_self (fun j e => hit ⟨j,e⟩)).trans (Nat.le_max_right _ _)
    have tail := ih (fun j hj => other j (List.mem_cons_of_mem _ hj))
    change cleanupWeight (S.L k) (S.R k) + tapeCharge cleanupWeight slots S ≤
      (slots.length+1)*max (600*p.cells) stock
    rw [Nat.succ_mul, Nat.add_comm (slots.length * _)]
    exact Nat.add_le_add bound tail

/-- Install the eight live control words for every scheduled window.
Only destination right stacks change. The same two scratch tapes serve all copies. -/
theorem installWindowControlHeaders {T H Q windows : ℕ} {P U : Type} (body : P → Pr P H Q prime U)
    (parent : Fin T ↪ Fin H) (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T) (cut : Fin T)
    (count : Fin 9 ↪ Fin T) (tmp buf : Fin T)
    (target : (Fin windows × Fin 8) ↪ Fin H) (copyTmp copySaved : Fin H)
    (apart : ∀ i j, target i ≠ parent (parentMoveHeaders r fields cut j))
    (regs : ∀ i, [parent (parentMoveHeaders r fields cut i.2),target i,copyTmp,copySaved].Nodup) :
    let headers := parentMoveHeaders r fields cut
    ∃ code : Pr P H Q prime U, ∀ (p : CutoffNodeInput) u S,
      MoveControls p r fields cut count tmp buf (embStk parent S) →
      (∀ i, S.R (target i) = []) → S.R copyTmp = [] → S.R copySaved = [] →
      ∃ z F n, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧ CleanupBound S F n (max 1 windows*(300*p.cells)) ∧
        F.L = S.L ∧ (∀ i, F.R (target i) = S.R (parent (headers i.2))) ∧
        ∀ k, (∀ i, target i ≠ k) → F.R k = S.R k := by
  intro headers
  let J := Fin windows
  let order : J × Fin 8 ≃ Fin (windows*8) := finProdFinEquiv
  let slots := order.symm.toEmbedding.trans target
  let source := fun i => parent (headers (order.symm i).2)
  obtain ⟨code,load⟩ := installChildSeed body slots (Function.Embedding.refl _) source copyTmp copySaved
    (fun i j => apart _ _) (fun i => regs (order.symm i))
  refine ⟨code,?_⟩
  intro p u S controls vacant ht hs
  let seed : Stacks (windows*8) prime :=
    ⟨[],[],fun _ => [],fun i => S.R (source i)⟩
  obtain ⟨v,R,n,exec,user,paid,loaded,frame⟩ := load seed u S (fun _ => rfl)
    (fun i => vacant _) ht hs
  refine ⟨v,_,n,exec,user,?_,rfl,?_,fun k off => frame k (fun j => off (order.symm j))⟩
  · intro js nd
    apply (paid js nd).trans
    apply Nat.add_le_add_left
    let word := fun j => S.R (parent (headers j))
    let fee := fun j => 8*(word j).length+6
    have total : (∑ i, fee (order.symm i).2) = windows*(∑ j, fee j) := by
      rw [← order.sum_comp, Fintype.sum_prod_type]
      simp [J]
    have bill := parentMoveHeaderBill p (embStk parent S) r fields cut controls.clock controls.radix
      controls.middle controls.stop controls.inherited
    change 2*((∑ j, fee j)+1)+4*8+1 ≤ 600*p.cells at bill
    change (∑ i, fee (order.symm i).2)+1 ≤ max 1 windows*(300*p.cells)
    rw [total]
    have scale : (∑ j, fee j)+1 ≤ 300*p.cells := by omega
    apply le_trans _ (Nat.mul_le_mul_left (max 1 windows) scale)
    rw [Nat.mul_add,Nat.mul_one]
    have count := Nat.mul_le_mul_right (∑ j, fee j) (Nat.le_max_right 1 windows)
    omega
  · intro i
    have eq := loaded (order i) (fun off => (off (order i) rfl).elim)
    simpa only [slots,source,seed,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,
      Function.Embedding.refl_apply,Equiv.symm_apply_apply] using eq

/-- Initialize all private window tapes from the seven dimension and scratch ports and
the eight live parent control words. The phase fan and all other caller tapes are preserved. -/
theorem initializeWindowBanks {G T Z Q k windows : ℕ} {P U : Type}
    (machine : P → Pr P Z Q prime U) (outer : Fin (G+7) ↪ Fin Z) (parent : Fin T ↪ Fin Z)
    (writer : Pr Empty (G+7) Q prime U) (fan : Fin k ↪ Fin G)
    (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T) (cut : Fin T) (count : Fin 9 ↪ Fin T)
    (tmp buf : Fin T) (target : (Fin windows × Fin 8) ↪ Fin G) (privateTarget : ∀ i h, fan h ≠ target i) :
    let arena := (Fin.castAddEmb 7).trans outer
    let ext := (Fin.natAddEmb G).trans outer
    let header := parentMoveHeaders r fields cut
    (∀ l j, arena l ≠ parent j) → (∀ i, [parent (header i.2),arena (target i),ext 4,ext 5].Nodup) →
    ∃ code : Pr P Z Q prime U, ∀ (p : CutoffNodeInput) (image prepared : Stacks G prime),
      PhaseSeedExec writer fan windows p image →
      (∀ l, (∀ h, fan h ≠ l) → image.L l = prepared.L l ∧ ((∀ i, target i ≠ l) → image.R l = prepared.R l)) →
      (∀ i, image.R (target i) = []) →
      let M := prime^(p.w+1)
      let W := p.stageWidth
      ∀ u S, MoveControls p r fields cut count tmp buf (embStk parent S) →
        (∀ i, prepared.R (target i) = S.R (parent (header i.2))) →
        S.R (ext 0) = binSyms M.size M → S.R (ext 1) = binSyms W.size W →
        S.R (ext 2) = binSyms 1 1 → S.R (ext 3) = binSyms (p.w+1).size (p.w+1) →
        S.R (ext 4) = [] → S.R (ext 5) = [] → S.R (ext 6) = binSyms p.root.width.size p.cutoff →
        (∀ l, (∀ h, fan h ≠ l) → S.L (arena l) = [] ∧ S.R (arena l) = []) →
        ∃ z F t, Exec machine code (mk u S) t (mk z F) ∧ z.user = u.user ∧
          CleanupBound S F t ((178*windows*p.cells+windows*(8*(S.R (ext 6)).length+6)+2)+max 1 windows*(300*p.cells)) ∧
          (∀ l, (∀ h, fan h ≠ l) → F.L (arena l) = prepared.L l ∧ F.R (arena l) = prepared.R l) ∧
          ∀ j, (∀ l, (∀ h, fan h ≠ l) → arena l ≠ j) → F.L j = S.L j ∧ F.R j = S.R j := by
  intro arena ext header apart regs
  let dst := target.trans arena
  obtain ⟨loader,load⟩ := installWindowControlHeaders machine parent r fields cut count tmp buf dst (ext 4) (ext 5)
    (fun i j => apart _ _) regs
  refine ⟨(embProg outer Empty.elim writer).seq loader,?_⟩
  intro p image prepared write compatible emptyTarget M W u S ready values modulus spectator unit atom ht hs cutWord empty
  obtain ⟨first,E,n,start,user,paid,written,frame⟩ := write.place machine outer u S modulus spectator unit atom ht hs cutWord empty
  have parentAt j := frame (parent j) (fun l _ => apart l j)
  have controls := ready.restore (S := embStk parent S) (F := embStk parent E) (fun j _ => parentAt j)
  have extAt (i : Fin 7) := frame (ext i) (fun l _ => outer.injective.ne (by
    intro eq
    have val := congrArg Fin.val eq
    change l.val = G+i.val at val
    omega))
  obtain ⟨v,D,m,exec,same,cost,left,copied,unchanged⟩ := load p first E controls
    (fun i => (written (target i) (privateTarget i)).2.trans (emptyTarget i))
    ((extAt 4).2.trans ht) ((extAt 5).2.trans hs)
  refine ⟨v,D,_,start.seq exec,same.trans user,paid.seq cost,?_,?_⟩
  · intro l off
    obtain ⟨hl,hr⟩ := written l off
    obtain ⟨agree,rest⟩ := compatible l off
    refine ⟨left ▸ hl.trans agree,?_⟩
    by_cases hit : ∃ i, target i = l
    · obtain ⟨i,rfl⟩ := hit
      exact (copied i).trans ((parentAt _).2.trans (values i).symm)
    · have miss i := fun eq => hit ⟨i,eq⟩
      exact (unchanged _ (fun i => arena.injective.ne (miss i))).trans (hr.trans (rest miss))
  · intro j off
    obtain ⟨l,r⟩ := frame j off
    exact ⟨left ▸ l,(unchanged _ (fun i => off _ (privateTarget i))).trans r⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
