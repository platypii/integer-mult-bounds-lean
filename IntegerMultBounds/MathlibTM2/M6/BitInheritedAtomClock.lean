module

public import IntegerMultBounds.MathlibTM2.M6.BitUnaryModulusWord
public import IntegerMultBounds.MathlibTM2.M6.BitRemainderHeaders
public import IntegerMultBounds.MathlibTM2.M8.RevMachine.Routines

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Node Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)
open RecursiveInterchangeLayout

noncomputable def inheritedAtomClock {P U : Type} {T Q : ℕ} (r : Fin 6 ↪ Fin T) : Pr P T Q prime U :=
  ((toUnary (r 0) (r 1) (r 2) (r 3) (r 4)).seq
        ((udiv 64 (r 1) (r 5) (r 2)).seq (uclear (r 1))))

/-- Recover the atom clock from the canonical width field and restore the
temporary unary copy of the full width. -/
theorem inheritedAtomClock_exec {P U : Type} {T Q : ℕ} (body : P → Pr P T Q prime U)
    (r : Fin 6 ↪ Fin T) (v : Descriptor) (w : ℕ) (width : v.width = 64*w)
    (u : HS T Q prime U) (S : Stacks T prime)
    (input : S.R (r 0) = (Routines.hdr v 3).map bitSymbol)
    (free : ∀ j, j ≠ 0 → S.R (r j) = []) :
    ∃ z n, z.user = u.user ∧ n ≤ 12*v.width+11*v.width.size+12 ∧
      Exec body (inheritedAtomClock r) (mk u S) n
        (mk z {S with R := Function.update S.R (r 5) (List.replicate w tick)}) := by
  have bits : S.R (r 0) = binSyms v.width.size v.width := input.trans (canonicalBits_symbols _)
  obtain ⟨a,k,au,first,unary⟩ := toUnary_exec_linear body (a := r 0) (z := r 1) (w := r 2)
    (t := r 3) (t₂ := r 4) (by simp [List.nodup_cons]) (Nat.lt_size_self _) u S bits
    (free 2 (by decide)) (free 3 (by decide)) (free 4 (by decide))
  rw [free 1 (by decide),List.append_nil] at unary
  let B := {S with R := Function.update S.R (r 1) (List.replicate v.width tick)}
  obtain ⟨b,l,ba,second,divide⟩ := udiv_exec body (c := 64) (by decide) (a := r 1) (b := r 5)
    (t := r 2) (by simp) (by simp) (by simp) a B (by simp [B,free])
  have len : (B.R (r 1)).length = v.width := by simp [B]
  have ticks : List.replicate ((B.R (r 1)).length / 64) tick ++ B.R (r 5) = List.replicate w tick := by
    simp [B,width,free]
  rw [ticks] at divide
  let F := {B with R := Function.update B.R (r 5) (List.replicate w tick)}
  obtain ⟨z,zb,clear⟩ := uclear_exec body (r 1) b F
  have used : (F.R (r 1)).length = v.width := by simp [F,B]
  refine ⟨z,_,zb.trans (ba.trans au),?_,unary.seq (divide.seq (clear.cast rfl ?_))⟩
  · rw [len] at second; rw [used]; omega
  · apply congrArg (mk z)
    refine Stacks.ext rfl rfl rfl ?_
    funext j
    by_cases a : j = r 1 <;> by_cases b : j = r 5 <;> simp_all [F,B]

def atomClockPorts : Fin 6 ↪ Fin 11 := ⟨![10,2,3,4,5,1],by decide⟩

/-- Build both live controls for the dimension writers from the width header
and unit tape. Only the atom clock and binary modulus survive. -/
theorem inheritedAtomControls_exec {P U : Type} {T Q : ℕ} (body : P → Pr P T Q prime U)
    (r : Fin 11 ↪ Fin T) (v : Descriptor) (w : ℕ) (width : v.width = 64*w)
    (u : HS T Q prime U) (S : Stacks T prime)
    (one : (S.R (r 0)).length = 1) (input : S.R (r 10) = (Routines.hdr v 3).map bitSymbol)
    (free : ∀ j : Fin 11, 1 ≤ j.val → j.val ≤ 9 → S.R (r j) = []) :
    let M := prime^w
    let power := unaryModulusWord ((Fin.castAddEmb 1).trans r)
    ∃ z n, z.user = u.user ∧ n ≤ 12*v.width+11*v.width.size+45*M+24 ∧
      Exec body ((inheritedAtomClock (atomClockPorts.trans r)).seq (power.seq (uclear (r 2))))
        (mk u S) n (mk z {S with R := Function.update (Function.update S.R (r 1)
          (List.replicate w tick)) (r 3) (binSyms M.size M)}) := by
  intro M power
  obtain ⟨a,k,au,clockCost,clock⟩ := inheritedAtomClock_exec body (atomClockPorts.trans r) v w width u S input
    (fun j ne => free _ (((by decide : ∀ j : Fin 6, j ≠ 0 → 1 ≤ (atomClockPorts j).val ∧ (atomClockPorts j).val ≤ 9) j ne).1)
      (((by decide : ∀ j : Fin 6, j ≠ 0 → 1 ≤ (atomClockPorts j).val ∧ (atomClockPorts j).val ≤ 9) j ne).2))
  let B := {S with R := Function.update S.R (r 1) (List.replicate w tick)}
  have keep (j : Fin 10) (h : 2 ≤ j.val) : B.R (r (j.castAdd 1)) = [] := by
    have ne : j.castAdd 1 ≠ (1 : Fin 11) := by intro eq; have := congrArg Fin.val eq; change j.val = 1 at this; omega
    exact (Function.update_of_ne (r.injective.ne ne) ..).trans (free _ (by change 1 ≤ j.val; omega) (by change j.val ≤ 9; omega))
  obtain ⟨b,l,ba,price,run⟩ := unaryModulusWord_exec body ((Fin.castAddEmb 1).trans r) a B w
    (by change (B.R (r 0)).length = 1; simpa [B] using one)
    (by change (B.R (r 1)).length = w; simp [B]) keep
  let F := {B with R := Function.update (Function.update B.R (r 2) (List.replicate M tick)) (r 3) (binSyms M.size M)}
  obtain ⟨z,zb,clear⟩ := uclear_exec body (r 2) b F
  have used : (F.R (r 2)).length = M := by simp [F]
  refine ⟨z,_,zb.trans (ba.trans au),?_,clock.seq (run.seq (clear.cast rfl ?_))⟩
  · change l ≤ 43*M+10 at price; rw [used]; omega
  · apply congrArg (mk z)
    refine Stacks.ext rfl rfl rfl ?_
    funext j
    by_cases h : j = r 2 <;> by_cases g : j = r 3 <;> simp_all [F,B,Function.update_apply]

theorem inheritedAtomControls_cost (v : Descriptor) (w : ℕ) (width : v.width = 64*w)
    (positive : 0 < volume prime v) :
    12*v.width+11*v.width.size+45*prime^w+24 ≤ 92*volume prime v := by
  have divides : prime^v.width ∣ volume prime v :=
    ⟨v.beforeRows*v.rows*v.beforeH*v.between*prime^v.width*v.afterD,by unfold volume; ring⟩
  have radix := Nat.le_of_dvd positive divides
  have atom := (Nat.pow_le_pow_right Shared50ModularControl.prime_prime.pos
    (show w ≤ v.width by omega)).trans radix
  have full := (RadixToBinaryData.width_le_power Shared50ModularControl.prime_prime.two_le v.width).trans radix
  have bits : v.width.size ≤ v.width := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
