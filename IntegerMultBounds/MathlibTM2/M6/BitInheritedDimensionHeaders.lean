module

public import IntegerMultBounds.MathlibTM2.M6.BitIntervalRows
public import IntegerMultBounds.MathlibTM2.M6.BitRemainderHeaders

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

def dimensionField : Fin 3 → Fin 6 := ![2,4,5]
def dimensionDegree (lo hi : ℕ) : Fin 3 → ℕ := ![lo,64-hi+lo,64-hi]

/-- Generate each changed spectator dimension directly from the corresponding
parent header and the atom modulus. The middle field retains both outside slices. -/
theorem inheritedDimensionHeader_exec {T Q : ℕ} {P U : Type} (body : P → Pr P T Q prime U)
    (r : Fin 10 ↪ Fin T) (v : Descriptor) (lo hi w : ℕ) (j : Fin 3)
    (u : HS T Q prime U) (S : Stacks T prime) :
    let field := dimensionField j
    let M := prime^w
    let W := RecursiveDimensionBank.values v field
    let d := dimensionDegree lo hi j
    let child := inheritedInterval v (lo*w) ((hi-lo)*w) ((64-hi)*w)
    S.R (r 0) = binSyms M.size M →
    S.R (r 1) = (Routines.hdr v field).map bitSymbol →
    (∀ k : Fin 10, 2 ≤ k → k < 9 → S.R (r k) = []) →
    ∃ z n, z.user = u.user ∧ n ≤ dimensionTime M.size W.size d + (4*(d*M.size+W.size)+6) ∧
      Exec body (swapPrefix r d) (mk u S) n
        (mk z {S with R := Function.update S.R (r 2) ((Routines.hdr child field).map bitSymbol)}) := by
  intro field M W d child base header empty
  have seed : S.R (r 1) = binSyms W.size W := header.trans (canonicalBits_symbols W)
  have value : RecursiveDimensionBank.values child field = M^d*W := by
    fin_cases j <;> simp [field,M,W,d,child,dimensionField,dimensionDegree,RecursiveDimensionBank.values,
      inheritedInterval,pow_add,← pow_mul,Nat.mul_comm,Nat.mul_left_comm]
  obtain ⟨z,n,user,paid,run⟩ := scaledPrefix_exec body r d M.size W.size M W
    (Nat.lt_size_self _) (Nat.lt_size_self _) u S base seed empty
  exact ⟨z,n,user,paid,by simpa only [Routines.hdr,value] using run⟩

private theorem scaledDimensionCost (v : Descriptor) (w d : ℕ) (width : v.width = 64*w)
    (degree : d ≤ 128) (positive : 0 < volume prime v) (j : Fin 3) :
    let M := prime^w
    let W := RecursiveDimensionBank.values v (dimensionField j)
    dimensionTime M.size W.size d + (4*(d*M.size+W.size)+6) ≤ 1000000*volume prime v := by
  intro M W
  let K := CopyChildLayout.spectators v
  have scale : volume prime v = (prime^v.width)*(prime^v.width)*K := by
    simp only [volume,K,CopyChildLayout.spectators]; ring
  have live : 0 < K := by rw [scale] at positive; exact Nat.pos_of_mul_pos_left positive
  have divides : W ∣ K := by
    fin_cases j
    · exact ⟨v.beforeRows*v.rows*v.between*v.afterD,by simp [K,W,CopyChildLayout.spectators,RecursiveDimensionBank.values,dimensionField]; ring⟩
    · exact ⟨v.beforeRows*v.rows*v.beforeH*v.afterD,by simp [K,W,CopyChildLayout.spectators,RecursiveDimensionBank.values,dimensionField]; ring⟩
    · exact dvd_mul_left _ _
  have small := Nat.le_of_dvd live divides
  have nonzero : 0 < W := Nat.pos_of_ne_zero (by intro eq; rw [eq,zero_dvd_iff] at divides; omega)
  have base : 0 < M := pow_pos Shared50ModularControl.prime_prime.pos _
  have atom : M ≤ prime^v.width := by
    apply Nat.pow_le_pow_right Shared50ModularControl.prime_prime.pos
    omega
  apply (IntervalDescriptor.powerHeaderCost_le d M.size W.size M W degree
    (Nat.size_le.mpr Nat.lt_two_pow_self) (Nat.size_le.mpr Nat.lt_two_pow_self) base nonzero).trans
  rw [scale]
  gcongr


theorem inheritedDimensionCost (v : Descriptor) (w lo hi : ℕ) (width : v.width = 64*w)
    (ordered : lo ≤ hi) (fits : hi ≤ 64) (positive : 0 < volume prime v) (j : Fin 3) :
    let M := prime^w
    let W := RecursiveDimensionBank.values v (dimensionField j)
    let d := dimensionDegree lo hi j
    dimensionTime M.size W.size d + (4*(d*M.size+W.size)+6) ≤ 1000000*volume prime v := by
  exact scaledDimensionCost v w _ width (by fin_cases j <;> simp [dimensionDegree] <;> omega) positive j

/-- Build each changed spectator header for an independently selected pair
of digits, using the parent's live field and the atom modulus. -/
theorem digitPairDimension_exec {T Q : ℕ} {P U : Type} (body : P → Pr P T Q prime U)
    (r : Fin 10 ↪ Fin T) (v : Descriptor) (w : ℕ) (width : v.width = 64*w)
    (live : 0 < volume prime v) (i j : Fin 64) (k : Fin 3)
    (u : HS T Q prime U) (S : Stacks T prime) :
    let M := prime^w
    let f := dimensionField k
    let degree := (![i.val,63-i.val+j.val,63-j.val] : Fin 3 → ℕ) k
    let view := {(RecursiveInterchangeLayout.child M 1 1 v i j) with width := w}
    S.R (r 0) = binSyms M.size M → S.R (r 1) = (Routines.hdr v f).map bitSymbol →
    (∀ l : Fin 10, 2 ≤ l → l < 9 → S.R (r l) = []) →
    ∃ z n, z.user = u.user ∧ n ≤ 1000000*volume prime v ∧
      Exec body (swapPrefix r degree) (mk u S) n
        (mk z {S with R := Function.update S.R (r 2) ((Routines.hdr view f).map bitSymbol)}) := by
  intro M f degree view base header empty
  let W := RecursiveDimensionBank.values v f
  have value : RecursiveDimensionBank.values view f = M^degree*W := by
    fin_cases k <;> simp [view,f,W,degree,dimensionField,RecursiveDimensionBank.values,
      RecursiveInterchangeLayout.child,pow_add,Nat.mul_comm,Nat.mul_left_comm]
  obtain ⟨z,n,user,paid,run⟩ := scaledPrefix_exec body r degree M.size W.size M W
    (Nat.lt_size_self _) (Nat.lt_size_self _) u S base (header.trans (canonicalBits_symbols W)) empty
  have bound : degree ≤ 128 := by fin_cases k <;> simp [degree] <;> omega
  exact ⟨z,n,user,paid.trans (scaledDimensionCost v w degree width bound live k),
    by simpa only [Routines.hdr,value] using run⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
