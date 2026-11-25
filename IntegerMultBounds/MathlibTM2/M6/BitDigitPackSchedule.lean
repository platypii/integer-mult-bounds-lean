module

public import IntegerMultBounds.MathlibTM2.Cover.FallbackGoodChildLayout
public import IntegerMultBounds.MathlibTM2.Cover.FallbackPackSchedule
public import IntegerMultBounds.MathlibTM2.M6.BitInheritedOwnerCall

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open Cover.Fallback

/-- Implement an adjacent exchange in the 128 PR589 fields using only
head–tail exchanges. A same-side exchange borrows and restores one digit. -/
def adjacentDigitPairs (i : ℕ) : List (Fin 64 × Fin 64) :=
  if h : i+1 < 64 then
    [(⟨i,by omega⟩,0),(⟨i+1,h⟩,0),(⟨i,by omega⟩,0)]
  else if i = 63 then [(63,0)]
  else if h : i+1 < 128 then
    [(0,⟨i-64,by omega⟩),(0,⟨i+1-64,by omega⟩),(0,⟨i-64,by omega⟩)]
  else []

def exchangeDigits {α : Type*} (x : Fin 128 → α) (ij : Fin 64 × Fin 64) : Fin 128 → α :=
  x ∘ Equiv.swap (ij.1.castAdd 64) (ij.2.natAdd 64)

private theorem exchangeDigits_halves {α : Type*} (x : Fin 128 → α) (i j : Fin 64) :
    (fun k : Fin 64 => exchangeDigits x (i,j) (k.castAdd 64)) =
      Function.update (fun k : Fin 64 => x (k.castAdd 64)) i (x (j.natAdd 64)) ∧
    (fun k : Fin 64 => exchangeDigits x (i,j) (k.natAdd 64)) =
      Function.update (fun k : Fin 64 => x (k.natAdd 64)) j (x (i.castAdd 64)) := by
  have apart (a b : Fin 64) : a.castAdd 64 ≠ b.natAdd 64 := by
    intro h
    have bad := congrArg Fin.val h
    change a.val = 64+b.val at bad
    omega
  constructor
  · funext k
    by_cases h : k = i
    · subst k; simp [exchangeDigits]
    · simp only [exchangeDigits,Function.comp_apply,Function.update_of_ne h]
      exact congrArg x (Equiv.swap_apply_of_ne_of_ne
        ((Fin.castAddEmb 64).injective.ne h) (apart k j))
  · funext k
    by_cases h : k = j
    · subst k; simp [exchangeDigits]
    · simp only [exchangeDigits,Function.comp_apply,Function.update_of_ne h]
      exact congrArg x (Equiv.swap_apply_of_ne_of_ne
        (apart i k).symm ((Fin.natAddEmb 64).injective.ne h))

private theorem borrowedSwap {α : Type*} [DecidableEq α] (a b c k : α)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Equiv.swap a c (Equiv.swap b c (Equiv.swap a c k)) = Equiv.swap a b k := by
  by_cases ka : k = a <;> by_cases kb : k = b <;> by_cases kc : k = c <;>
    simp_all [Equiv.swap_apply_def,Ne.symm ab,Ne.symm ac,Ne.symm bc]

theorem adjacentDigitPairs_apply {α : Type*} (x : Fin 128 → α) (i : ℕ) :
    (adjacentDigitPairs i).foldl exchangeDigits x = adjacentFields x i := by
  funext k
  unfold adjacentDigitPairs
  split_ifs with left boundary right
  · have fits : i+1 < 128 := by omega
    simp only [List.foldl_cons,List.foldl_nil,exchangeDigits,adjacentFields,dite_eq_left fits,Function.comp_apply]
    apply congrArg x
    apply borrowedSwap <;> intro eq <;> have h := congrArg Fin.val eq <;>
      simp only [Fin.val_castAdd,Fin.val_natAdd,Fin.val_zero] at h <;> omega
  · subst i; rfl
  · simp only [List.foldl_cons,List.foldl_nil,exchangeDigits,adjacentFields,dite_eq_left right,Function.comp_apply]
    apply congrArg x
    rw [Equiv.swap_comm (Fin.castAdd 64 0) _,Equiv.swap_comm (Fin.castAdd 64 0) _]
    have p : (Fin.natAdd 64 (⟨i-64,by omega⟩ : Fin 64) : Fin 128) = ⟨i,by omega⟩ := Fin.ext (by change 64+(i-64) = i; omega)
    have q : (Fin.natAdd 64 (⟨i+1-64,by omega⟩ : Fin 64) : Fin 128) = ⟨i+1,right⟩ := Fin.ext (by change 64+(i+1-64) = i+1; omega)
    rw [p,q]
    apply borrowedSwap <;> intro eq <;> have h := congrArg Fin.val eq <;>
      simp only [Fin.val_castAdd,Fin.val_zero] at h <;> omega
  · simp [adjacentFields,right]

theorem digitPairs_schedule {α : Type*} (ops : List ℕ) (x : Fin 128 → α) :
    (ops.flatMap adjacentDigitPairs).foldl exchangeDigits x = ops.foldl adjacentFields x := by
  induction ops generalizing x with
  | nil => rfl
  | cons i ops ih => simp only [List.flatMap_cons,List.foldl_append,adjacentDigitPairs_apply,List.foldl_cons,ih]

/-- In PR589 field order the inactive head and tail slices form one middle
block. The compiled route brings the active tail next to the active head. -/
theorem pr589DigitPacking {α : Type*} (r : Fin 65) (x : Fin 128 → α) (head mid tail : List α)
    (hr : head.length = r.val) (hm : mid.length = (64-r.val)+(64-r.val)) (ht : tail.length = r.val)
    (layout : List.ofFn x = head++mid++tail) :
    List.ofFn (((goodChildPackSchedule r.val (64-r.val)).flatMap adjacentDigitPairs).foldl exchangeDigits x) =
      head++tail++mid := by
  rw [digitPairs_schedule]
  simpa only [goodChildPackSchedule,hr,hm,ht] using packMiddleTail_fields x head mid tail layout

theorem digitPairs_count (ops : List ℕ) : (ops.flatMap adjacentDigitPairs).length ≤ 3*ops.length := by
  induction ops with
  | nil => simp
  | cons i ops ih =>
    have bound : (adjacentDigitPairs i).length ≤ 3 := by unfold adjacentDigitPairs; split_ifs <;> simp
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

/-- The return pass restores the original field order for any field values. -/
theorem reverseDigitPairs {α : Type*} (ops : List (Fin 64 × Fin 64)) (x : Fin 128 → α) :
    ops.reverse.foldl exchangeDigits (ops.foldl exchangeDigits x) = x := by
  induction ops generalizing x with
  | nil => rfl
  | cons ij ops ih =>
    simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,ih]
    funext k
    simp [exchangeDigits]

open IntegerMultBounds.Machine IntegerMultBounds.Networks
open RecursiveInterchangeLayout (Descriptor volume)
open Shared50ModularControl (prime)
open FlatCoordinateLayout (rank)
open M8.RevMachine (ext)

local instance (w : ℕ) : NeZero (prime^w) := ⟨(pow_pos Shared50ModularControl.prime_prime.pos _).ne'⟩

private theorem ext_cast {m n : ℕ} (h : m = n) (x : Fin n → ZMod 2) :
    ext (fun i => x (i.cast h)) = ext x := by subst n; rfl

/-- Follow one physical cell through the entire compiled route. The five
spectator coordinates are shared by every exchange in the list. -/
theorem digitSchedule_read {V : ℕ} (v : Descriptor) (width : v.width = 64) (w : ℕ)
    (ops : List (Fin 64 × Fin 64)) :
    let view := fun ij : Fin 64 × Fin 64 => {(RecursiveInterchangeLayout.child (prime^w) 1 1 v ij.1 ij.2) with width := w}
    ∀ (size : ∀ ij, volume prime (view ij) = V),
    let act := fun (x : Fin V → ZMod 2) ij (j : Fin V) =>
      Shared50RecursiveNodeRows.transpose (one_dvd (view ij).rows) (fun k => x (k.cast (size ij))) (j.cast (size ij).symm)
    ∀ (a : Fin v.beforeRows) (row : Fin v.rows) (before : Fin v.beforeH)
      (mid : Fin v.between) (post : Fin v.afterD),
    let addr := fun (z : Fin 128 → ZMod (prime^w)) => RecursiveInterchangeLayout.index (prime^w) v a row before
      (rank (fun k : Fin 64 => z (k.castAdd 64))).val mid (rank (fun k : Fin 64 => z (k.natAdd 64))).val post
    ∀ word z, ext (ops.foldl act word) (addr (ops.foldl exchangeDigits z)) = ext word (addr z) := by
  intro view size act a row before mid post addr
  induction ops with
  | nil => intros; rfl
  | cons ij ops ih =>
    intro word z
    rw [List.foldl_cons,List.foldl_cons,ih]
    obtain ⟨head,tail⟩ := exchangeDigits_halves z ij.1 ij.2
    have read := digitPairTranspose_read v width w ij.1 ij.2 (fun k => word (k.cast (size ij)))
      a row before mid post (fun k : Fin 64 => z (k.castAdd 64)) (fun k : Fin 64 => z (k.natAdd 64))
    dsimp only [addr,act]
    rw [head,tail,ext_cast]
    simpa only [ext_cast] using read

/-- Transport a child read on the outer fields back to packed source and destination addresses. -/
theorem routedChild_read {V : ℕ} (v : Descriptor) (width : v.width = 64) (w : ℕ)
    (ops : List (Fin 64 × Fin 64)) :
    let view := fun ij : Fin 64 × Fin 64 => {(RecursiveInterchangeLayout.child (prime^w) 1 1 v ij.1 ij.2) with width := w}
    ∀ (size : ∀ ij, volume prime (view ij) = V),
    let act := fun (x : Fin V → ZMod 2) ij (j : Fin V) =>
      Shared50RecursiveNodeRows.transpose (one_dvd (view ij).rows) (fun k => x (k.cast (size ij))) (j.cast (size ij).symm)
    ∀ (a : Fin v.beforeRows) (row : Fin v.rows) (before : Fin v.beforeH)
      (mid : Fin v.between) (post : Fin v.afterD),
    let addr := fun (z : Fin 128 → ZMod (prime^w)) => RecursiveInterchangeLayout.index (prime^w) v a row before
      (rank (fun k : Fin 64 => z (k.castAdd 64))).val mid (rank (fun k : Fin 64 => z (k.natAdd 64))).val post
    ∀ word changed src dst,
      ext changed (addr dst) = ext (ops.reverse.foldl act word) (addr src) →
      ext (ops.foldl act changed) (addr (ops.foldl exchangeDigits dst)) =
        ext word (addr (ops.foldl exchangeDigits src)) := by
  intro view size act a row before mid post addr word changed src dst read
  have unpack := digitSchedule_read v width w ops.reverse size a row before mid post word
    (ops.foldl exchangeDigits src)
  rw [reverseDigitPairs] at unpack
  exact (digitSchedule_read v width w ops size a row before mid post changed dst).trans (read.trans unpack)

/-- Read the recursive transpose at an address expressed in the parent's
atom radix. These are the same two digit vectors used by the routing passes. -/
theorem rankAtomTranspose_read {r g : ℕ} (v : Descriptor) (width : v.width = r+g) (w : ℕ) :
    let M := prime^w
    let rankView := rankDescriptor M r g v
    let lane := {rankView with width := r*w}
    ∀ (word : Fin (volume prime lane) → ZMod 2)
      (a : Fin v.beforeRows) (row : Fin v.rows) (before : Fin v.beforeH)
      (mid : Fin v.between) (post : Fin v.afterD)
      (hg tg : Fin g → ZMod M) (x y : Fin r → ZMod M),
    let addr := fun h t =>
      let fields := childFields hg tg (h,t)
      RecursiveInterchangeLayout.index M v a row before (rank fields.1).val mid (rank fields.2).val post
    ext (Shared50RecursiveNodeRows.transpose (one_dvd lane.rows) word) (addr y x) =
      ext word (addr x y) := by
  intro M rankView lane word a row before mid post hg tg x y addr
  have radix : M^r = prime^(r*w) := by rw [Nat.mul_comm r w,pow_mul]
  let middle := finProdFinEquiv (finProdFinEquiv (rank hg,mid),rank tg)
  let atCell (h t : Fin r → ZMod M) : RecursiveInterchangeScaling.Address lane :=
    ⟨a,row,before,(rank h).cast radix,middle,(rank t).cast radix,post⟩
  have locate (h t : Fin r → ZMod M) :
      (RecursiveInterchangeScaling.index (atCell h t)).val = addr h t := by
    rw [RecursiveInterchangeScaling.index_val]
    unfold addr
    rw [rankDescriptor_childFields_index v width]
    simp only [RecursiveInterchangeLayout.index,atCell,lane,rankView,rankDescriptor,
      middle,finProdFinEquiv,Equiv.coe_fn_mk,← radix]
    ac_rfl
  have read := Shared50RecursiveNodeTranspose.transpose_all (by decide : 0 < 1)
    (one_dvd lane.rows) word (atCell x y)
  rw [← locate,← locate,M8.RevMachine.ext_apply,M8.RevMachine.ext_apply]
  exact read

/-- Unpack the adjacent rank fields, execute their scheduled transpose and repack the word. -/
theorem routedRankTranspose_read (v : Descriptor) (width : v.width = 64) (w : ℕ)
    (r : Fin 65) (route : List (Fin 64 × Fin 64) :=
      (goodChildPackSchedule r.val (64-r.val)).flatMap adjacentDigitPairs) :
    let g := 64-r.val
    let split : 64 = r.val+g := (Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt)).symm
    let lane := {rankDescriptor (prime^w) r.val g v with width := r.val*w}
    let V := volume prime lane
    let view := fun ij : Fin 64 × Fin 64 => {(RecursiveInterchangeLayout.child (prime^w) 1 1 v ij.1 ij.2) with width := w}
    ∀ (size : ∀ ij, volume prime (view ij) = V),
    let act := fun (x : Fin V → ZMod 2) ij (j : Fin V) =>
      Shared50RecursiveNodeRows.transpose (one_dvd (view ij).rows) (fun k => x (k.cast (size ij))) (j.cast (size ij).symm)
    ∀ (a : Fin v.beforeRows) (row : Fin v.rows) (before : Fin v.beforeH)
      (mid : Fin v.between) (post : Fin v.afterD),
    let addr := fun (z : Fin 128 → ZMod (prime^w)) => RecursiveInterchangeLayout.index (prime^w) v a row before
      (rank (fun k : Fin 64 => z (k.castAdd 64))).val mid (rank (fun k : Fin 64 => z (k.natAdd 64))).val post
    ∀ (hg tg : Fin g → ZMod (prime^w)) (x y : Fin r.val → ZMod (prime^w)),
    let fields := fun h t =>
      let pair := childFields hg tg (h,t)
      Fin.append (fun j : Fin 64 => pair.1 (j.cast split)) (fun j : Fin 64 => pair.2 (j.cast split))
    let packed := fun h t => route.foldl exchangeDigits (fields h t)
    ∀ word, let unpacked := route.reverse.foldl act word
            let changed := Shared50RecursiveNodeRows.transpose (one_dvd lane.rows) unpacked
            ext (route.foldl act changed) (addr (packed y x)) = ext word (addr (packed x y)) := by
  intro g split lane V view size act a row before mid post addr hg tg x y fields packed word unpacked changed
  apply routedChild_read v width w route size a row before mid post word changed (fields x y) (fields y x)
  have read := rankAtomTranspose_read v (width.trans split) w unpacked a row before mid post hg tg x y
  have rankCast {n : ℕ} (h : 64 = n) (f : Fin n → ZMod (prime^w)) :
      (rank (fun j : Fin 64 => f (j.cast h))).val = (rank f).val := by
    subst n
    rfl
  simpa only [addr,fields,Fin.append_left,Fin.append_right,rankCast] using read

/-- A cell at the source address of a PR589 rank child occurs at its packed
address after the owner's scheduled transposes, with the same spectator indices. -/
theorem pr589DigitPacking_read {V : ℕ} (v : Descriptor) (width : v.width = 64) (w : ℕ)
    (r : Fin 65) :
    let ops := (goodChildPackSchedule r.val (64-r.val)).flatMap adjacentDigitPairs
    let view := fun ij : Fin 64 × Fin 64 => {(RecursiveInterchangeLayout.child (prime^w) 1 1 v ij.1 ij.2) with width := w}
    ∀ (size : ∀ ij, volume prime (view ij) = V),
    let act := fun (x : Fin V → ZMod 2) ij (j : Fin V) =>
      Shared50RecursiveNodeRows.transpose (one_dvd (view ij).rows) (fun k => x (k.cast (size ij))) (j.cast (size ij).symm)
    ∀ (a : Fin v.beforeRows) (row : Fin v.rows) (before : Fin v.beforeH)
      (mid : Fin v.between) (post : Fin v.afterD),
    let addr := fun (z : Fin 128 → ZMod (prime^w)) => RecursiveInterchangeLayout.index (prime^w) v a row before
      (rank (fun k : Fin 64 => z (k.castAdd 64))).val mid (rank (fun k : Fin 64 => z (k.natAdd 64))).val post
    ∀ (word : Fin V → ZMod 2) z (head midDigits tail : List (ZMod (prime^w))),
    head.length = r.val → midDigits.length = (64-r.val)+(64-r.val) → tail.length = r.val →
    List.ofFn z = head++midDigits++tail →
    ∃ packed, List.ofFn packed = head++tail++midDigits ∧
      ext (ops.foldl act word) (addr packed) = ext word (addr z) := by
  intro ops view size act a row before mid post addr word z head midDigits tail hr hm ht layout
  exact ⟨ops.foldl exchangeDigits z,pr589DigitPacking r z head midDigits tail hr hm ht layout,
    digitSchedule_read v width w ops size a row before mid post word z⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
