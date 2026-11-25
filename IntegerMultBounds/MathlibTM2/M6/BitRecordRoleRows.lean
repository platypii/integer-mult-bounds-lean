module

public import IntegerMultBounds.MathlibTM2.M6.BitCompactBandStage

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

/-- Divide the saved descriptor's row count and return its canonical word on
port 39. The machine uses only the archive bank, including its copy scratch. -/
theorem recordRoleRows {P U : Type} {T Q : ℕ} (body : P → Pr P T Q prime U)
    (bank : Fin (80+273) ↪ Fin T)
    (capacity : (fun {q : ℕ} (_ : Program 38 q prime) => q) (RecursiveRowsNodeHeaders.program 142080) ≤ Q) :
    ∃ code rate, ∀ (p : CutoffNodeInput) u S, ParentArchiveInput p.node p.w (embStk bank S) →
      ∃ z F t, Exec body code (mk u S) t (mk z F) ∧ z.user = u.user ∧ CleanupBound S F t (rate*p.cells) ∧
        F.R (bank 39) = (Routines.hdr (role p.node 142080) 1).map bitSymbol ∧
        ∀ k, (∀ j, bank j ≠ k) → F.L k = S.L k ∧ F.R k = S.R k := by
  let slots := Fin.castLEEmb (by decide : 38 ≤ 80+273)
  let hdr := (Fin.natAddEmb 38 (m := 6)).trans (Fin.castLEEmb (by decide : 38+6 ≤ 80+273))
  let tmp := (44 : Fin (80+273))
  let machine := RecursiveRowsNodeHeaders.program (q := prime) 142080
  let prog : Pr Empty (80+273) Q prime U := (statePlacedNormalized slots capacity
    (Nat.zero_lt_of_lt machine.start.isLt) Empty.elim (foreign machine)).seq
      (loadDimensions (fun i : Fin 6 => slots ⟨3+i.val,by omega⟩) hdr tmp (List.finRange 6))
  obtain ⟨C,charge⟩ := placedClosedWorkerCost (P := P) bank prog true
  let A := (RecursiveRowsQuotient.constant 142080+30)*142080*43+200
  refine ⟨embProg bank Empty.elim prog,C*A,?_⟩
  intro p u S ready
  obtain ⟨rep,tl,tr,vacant,_⟩ := ready
  have rowEq : role p.node 142080 = {p.node with rows := p.rowsPerStage} := by
    unfold role
    rw [p.rows,Nat.mul_div_cancel_left _ (by decide)]
    rfl
  let lane := role p.node 142080
  have positive : lane.Positive := by dsimp only [lane]; rw [rowEq]; exact p.stagePositive
  have mass : volume prime lane = p.cells := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 142080)
    rw [p.cells_share,role_volume_mul prime 142080 p.node ⟨_,p.rows⟩]
  have size (j : Fin 6) := (RecursiveHeaderBounds.values_le_volume Shared50ModularControl.prime_prime.two_le lane positive j).trans_eq mass
  have rows : p.rowsPerStage ≤ p.cells := by
    have h := size 1
    change lane.rows ≤ p.cells at h
    simpa only [lane,rowEq] using h
  have pos : 0 < p.rowsPerStage := p.stagePositive.2.1
  obtain ⟨v,D,t,user,run,time,words,_⟩ := loadRoleHeaders_exec (P := Empty) (U := U) Empty.elim slots hdr tmp
    (by decide) (by decide) (by decide) capacity p.node p.rowsPerStage p.rows pos (embDn bank u) (embStk bank S) rep tl tr vacant
  have run' : Exec Empty.elim prog (mk (embDn bank u) (embStk bank S)) t (mk v D) := run
  obtain ⟨z,F,exec,_,same,view,off⟩ := exec_emb (body' := body) (ι := Empty.elim) bank.injective
    (fun f => nomatch f) run' u rfl S rfl
  subst D
  rw [← rowEq] at time words
  have bits j : (Routines.hdr lane j).length ≤ p.cells+1 := by
    have h := GrowingCounterData.canonical_width _ ((Routines.hdr_headers lane).2 j)
    rw [(Routines.hdr_headers lane).1 j] at h
    exact h.trans (Nat.add_le_add_right ((Nat.log2_le_self _).trans (size j)) 1)
  have sum (js : List (Fin 6)) : (js.map (fun i => 8*(Routines.hdr lane i).length+8)).sum ≤ js.length*(24*p.cells) := by
    induction js with
    | nil => simp
    | cons i js ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [Nat.succ_mul js.length]
      have := bits i
      omega
  have total := sum (List.finRange 6)
  rw [List.length_finRange] at total
  let K := RecursiveRowsQuotient.constant 142080+30
  change t ≤ K*p.node.rows*43+((List.finRange 6).map (fun i => 8*(Routines.hdr lane i).length+8)).sum+8 at time
  have split : p.node.rows = 142080*p.rowsPerStage := p.rows
  rw [split] at time
  have scale : K*(142080*p.rowsPerStage)*43 ≤ (K*142080*43)*p.cells := by
    calc
      _ = (K*142080*43)*p.rowsPerStage := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ rows
  have limit : t ≤ A*p.cells := by
    change t ≤ (K*142080*43+200)*p.cells
    rw [Nat.add_mul]
    omega
  refine ⟨z,F,t,exec,same.trans user,?_,words 1,off⟩
  intro js nd
  exact (charge body _ _ _ _ _ exec js nd).trans (Nat.add_le_add_left
    (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left C limit) _)

end IntegerMultBounds.MathlibTM2.M6.BitNode
