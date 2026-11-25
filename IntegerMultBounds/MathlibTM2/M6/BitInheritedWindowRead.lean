module

public import IntegerMultBounds.MathlibTM2.M6.BitInheritedHelperRows
public import IntegerMultBounds.MathlibTM2.M6.BitFlatIdleWindow
public import IntegerMultBounds.MathlibTM2.M6.BitIntervalRows

/-! Read an idle exchange at its original cell in an inherited lane. -/
@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Certificates.PR589 Certificates.PR589.Nine
open Cover M8.RevMachine
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

local instance (w : ℕ) : NeZero (prime^w) := ⟨(pow_pos Shared50ModularControl.prime_prime.pos _).ne'⟩

/-- Restrict the active digits while retaining the row factor consumed by
the recursive interval worker in the trailing field. -/
theorem inheritedInterval_trailingRows (v : Descriptor) (p w s rows : ℕ) :
    inheritedInterval {v with afterD := v.afterD*rows} p w s =
      {inheritedInterval v p w s with afterD := (inheritedInterval v p w s).afterD*rows} := by
  simp only [inheritedInterval,Nat.mul_assoc]

private theorem idleWidthSplit (v : Descriptor) (w : ℕ) (width : v.width = 64*w)
    (lo hi : ℕ) (ordered : lo ≤ hi) (fits : hi ≤ 64) :
    v.width = lo*w+(hi-lo)*w+(64-hi)*w := by
  rw [← Nat.add_mul,← Nat.add_mul,show lo+(hi-lo)+(64-hi) = 64 by omega,width]

theorem inheritedIdleInterval_read (v : Descriptor) (w : ℕ) (width : v.width = 64*w)
    (c : PortCertificate) (e : ℕ × ℕ) (member : e ∈ BitHosting.remainderIntervals)
    (word : Fin (volume prime v) → ZMod 2) (s : Swap.Shear.State Axis (ZMod (prime^w)))
    (j : Fin (CopyChildLayout.spectators v)) :
    let lo := e.1+1
    let hi := e.2+1
    let child := inheritedInterval v (lo*w) ((hi-lo)*w) ((64-hi)*w)
    let split : v.width = lo*w+(hi-lo)*w+(64-hi)*w := by
      obtain ⟨a,b,_⟩ := BitHosting.remainder_counts e member
      exact idleWidthSplit v w width lo hi (Nat.succ_le_succ a) (Nat.succ_le_succ b)
    let size := inheritedInterval_volume v _ _ _ split
    let addr := inheritedWindowAddress v w width j
    let y := M8.Exchange.exchange (Swap.Modular.reduce (prime^w) (c.span e.1 e.2)) s
    Shared50RecursiveNodeRows.transpose (one_dvd child.rows) (fun i => word (i.cast size))
      ((addr y).cast size.symm) = word (addr s) := by
  intro lo hi child split size addr y
  obtain ⟨a,b,_⟩ := BitHosting.remainder_counts e member
  have ordered : lo ≤ hi := by dsimp [lo,hi]; omega
  have fits : hi ≤ 64 := by dsimp [hi]; omega
  let rank {n : ℕ} (f : Fin n → ZMod (prime^w)) := (FlatCoordinateLayout.rank f).cast
    (show (prime^w)^n = prime^(n*w) by rw [← pow_mul,Nat.mul_comm])
  let pre (f : Fin 64 → ZMod (prime^w)) := rank (fun i : Fin lo => f ⟨i.val,by omega⟩)
  let mid (f : Fin 64 → ZMod (prime^w)) := rank (fun i : Fin (hi-lo) => f ⟨lo+i.val,by omega⟩)
  let tail (f : Fin 64 → ZMod (prime^w)) := rank (fun i : Fin (64-hi) => f ⟨hi+i.val,by omega⟩)
  let field (f g : Fin 64 → ZMod (prime^w)) :=
    (finProdFinEquiv (finProdFinEquiv (pre f,mid g),tail f)).cast
      (show _ = prime^v.width by rw [split,pow_add,pow_add])
  let whole (f : Fin 64 → ZMod (prime^w)) := (rank f).cast (congrArg (prime^·) width.symm)
  let swap (f g : Fin 64 → ZMod (prime^w)) (i : Fin 64) := if lo ≤ i.val ∧ i.val < hi then g i else f i
  have pack f g : field f g = whole (swap f g) := by
    apply Fin.ext
    have eq := intervalSlices_swap_rank ordered fits f g
    simp only [ArbitraryWidthSliceTranspose.rank_append] at eq
    change (tail f).val + prime^((64-hi)*w)*((mid g).val + prime^((hi-lo)*w)*(pre f).val) =
      (FlatCoordinateLayout.rank (swap f g)).val
    have combine (a b c m n : ℕ) : c+n*(b+m*a) = (a*m+b)*n+c := by ring
    rw [combine]
    have radix (n : ℕ) : (prime^w)^n = prime^(n*w) := by rw [← pow_mul,Nat.mul_comm]
    simpa only [pre,mid,tail,rank,Fin.val_cast,swap,radix] using eq
  let h := s.1 ∘ stageAxis.symm
  let d := s.2 ∘ stageAxis.symm
  have read := inheritedInterval_fields v _ _ _ split word j (pre h) (pre d)
    (tail h) (tail d) (mid h) (mid d)
  let cell := fun a b => RecursiveInterchangeScaling.index ((CopyChildLayout.fields v).symm ((a,b),j))
  change Shared50RecursiveNodeRows.transpose _ _ ((cell (field h d) (field d h)).cast size.symm) =
    word (cell (field h h) (field d d)) at read
  have halves := remainderExchange_stageHalves c e member s
  change y.1 ∘ stageAxis.symm = swap h d ∧ y.2 ∘ stageAxis.symm = swap d h at halves
  change Shared50RecursiveNodeRows.transpose _ _ ((cell (whole (y.1 ∘ stageAxis.symm))
    (whole (y.2 ∘ stageAxis.symm))).cast size.symm) = word (cell (whole h) (whole d))
  simpa only [pack,← halves.1,← halves.2,swap,ite_self] using read

/-- The scheduled interval transposes on inherited lanes implement the
remainder piece for every spectator of the parent. -/
theorem inheritedIdleWindow_read (v : Descriptor) (w : ℕ) (width : v.width = 64*w)
    (i : Fin 9) (x y : Fin 142081 → Fin (volume prime v) → ZMod 2)
    (children : ∀ t : (Fin 32 × Fin 5) × Fin 222,
      let e := idleInterval i t.2
      let lo := e.1+1
      let hi := e.2+1
      let child := inheritedInterval v (lo*w) ((hi-lo)*w) ((64-hi)*w)
      let split : v.width = lo*w+(hi-lo)*w+(64-hi)*w := by
        obtain ⟨a,b⟩ := idleBounds i t.2
        exact idleWidthSplit v w width lo hi (Nat.succ_le_succ a) (Nat.succ_le_succ b)
      let size := inheritedInterval_volume v _ _ _ split
      ∀ a, y (idleTape i t) (a.cast size) = Shared50RecursiveNodeRows.transpose
        (one_dvd child.rows) (fun b => x (idleTape i t) (b.cast size)) a)
    (off : ∀ t, (∀ k, t ≠ idleTape i k) → y t = x t) (j : Fin (CopyChildLayout.spectators v)) :
    let addr := fun z => inheritedWindowAddress v w width j (windowState w z)
    readRoles addr y = (Piece.remainder i.val).run (readRoles addr x) := by
  let pack := fun (z : Axis ⊕ Axis → ZMod (prime^w)) =>
    inheritedWindowAddress v w width j (z ∘ Sum.inl,z ∘ Sum.inr)
  apply idleCopies_modular_read w i pack x y _ off
  intro t e P z
  have eq := funext (children t)
  have read := inheritedIdleInterval_read v w width (port (idleRole i t).port.val) e
    (idleInterval_mem i t.2) (x (idleTape i t)) (z ∘ Sum.inl,z ∘ Sum.inr) j
  dsimp only at read
  dsimp only [e] at read
  rw [← eq] at read
  dsimp only [P]
  rw [idleExchange_blocks _ (port_checked _ (idleRole i t).port.isLt),Matrix.fromBlocks_mulVec]
  simpa only [pack,Fin.cast_cast,Fin.cast_eq_self,Fin.append,M8.Exchange.exchange,
    Function.comp_def,Sum.elim_inl,Sum.elim_inr] using read

/-- Assemble the window from the exact widened descriptors returned by
the interval workers, with the caller's row factor still on the tape. -/
theorem inheritedWorkerWindow_read (v : Descriptor) (w : ℕ) (width : v.width = 64*w)
    (i : Fin 9) :
    let parent := {v with afterD := v.afterD*142080}
    ∀ (x y : Fin 142081 → Fin (volume prime parent) → ZMod 2),
    (∀ t : (Fin 32 × Fin 5) × Fin 222,
      let e := idleInterval i t.2
      let lo := e.1+1
      let hi := e.2+1
      let lane := inheritedInterval v (lo*w) ((hi-lo)*w) ((64-hi)*w)
      let wide := {lane with afterD := lane.afterD*142080}
      let size : volume prime wide = volume prime parent := by
        obtain ⟨a,b⟩ := idleBounds i t.2
        change volume prime {inheritedInterval v (lo*w) ((hi-lo)*w) ((64-hi)*w) with afterD := _} = _
        rw [← inheritedInterval_trailingRows]
        exact inheritedInterval_volume parent _ _ _ (idleWidthSplit parent w width lo hi
          (Nat.succ_le_succ a) (Nat.succ_le_succ b))
      ∀ a, y (idleTape i t) (a.cast size) = Shared50RecursiveNodeRows.transpose
        (one_dvd wide.rows) (fun b => x (idleTape i t) (b.cast size)) a) →
    (∀ t, (∀ k, t ≠ idleTape i k) → y t = x t) →
    ∀ j, let addr := fun z => inheritedWindowAddress parent w width j (windowState w z)
      readRoles addr y = (Piece.remainder i.val).run (readRoles addr x) := by
  intro parent x y children off j
  apply inheritedIdleWindow_read parent w width i x y _ off j
  intro t e lo hi child split size
  have act := children t
  dsimp only at act
  clear_value size
  revert size
  let reads (u : Descriptor) := ∀ (size : volume prime u = volume prime parent) a,
    y (idleTape i t) (Fin.cast size a) = Shared50RecursiveNodeRows.transpose
      (one_dvd u.rows) (fun b => x (idleTape i t) (b.cast size)) a
  change reads (inheritedInterval {v with afterD := v.afterD*142080} (lo*w) ((hi-lo)*w) ((64-hi)*w))
  rw [inheritedInterval_trailingRows]
  intro size
  exact act

end IntegerMultBounds.MathlibTM2.M6.BitNode
