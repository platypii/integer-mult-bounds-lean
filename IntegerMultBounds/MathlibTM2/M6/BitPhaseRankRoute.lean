module

public import IntegerMultBounds.MathlibTM2.M6.BitDigitPackSchedule
public import IntegerMultBounds.MathlibTM2.M6.BitOrdinaryIdleRead

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open Cover.Fallback

/-- The two packers meet at the same word: active head, active tail,
then the inherited spectators. Reversing the phase packer puts the
child's outer fields at the selected stage interval. -/
theorem phaseRankRoute_fields {α : Type*} {lo hi : ℕ} (ordered : lo ≤ hi) (bounded : hi ≤ 8)
    (r : Fin 65) (rankWidth : r.val = hi-lo)
    (outer stage : Fin 128 → α) (pre x mid y suffix : List α)
    (prefixSize : pre.length = lo) (xSize : x.length = r.val)
    (midSize : mid.length = 8-hi+lo) (ySize : y.length = r.val)
    (outerFields : List.ofFn outer = x++(pre++mid++suffix)++y)
    (stageFields : List.ofFn stage = pre++x++mid++y++suffix) :
    let rankOps := (goodChildPackSchedule r.val (64-r.val)).flatMap adjacentDigitPairs
    let phaseOps := (phasePackSchedule lo hi).flatMap adjacentDigitPairs
    (rankOps++phaseOps.reverse).foldl exchangeDigits outer = stage := by
  intro rankOps phaseOps
  have total := congrArg List.length outerFields
  simp only [List.length_ofFn,List.length_append,xSize,ySize] at total
  have packed := pr589DigitPacking r outer x (pre++mid++suffix) y xSize
    (by simp only [List.length_append]; omega) ySize outerFields
  have phase : List.ofFn (phaseOps.foldl exchangeDigits stage) = x++y++(pre++mid++suffix) := by
    rw [digitPairs_schedule,fold_adjacentFields,stageFields]
    · simpa only [List.append_assoc] using
        phasePackSchedule_fields pre x mid y suffix prefixSize (xSize.trans rankWidth) midSize (ySize.trans rankWidth)
    · intro i used
      exact (phasePackSchedule_inside ordered bounded used).trans (by decide)
  have same : rankOps.foldl exchangeDigits outer = phaseOps.foldl exchangeDigits stage :=
    List.ofFn_injective (packed.trans phase.symm)
  rw [List.foldl_append,same,reverseDigitPairs]

open IntegerMultBounds.Machine IntegerMultBounds.Networks
open RecursiveInterchangeLayout (Descriptor volume)
open Shared50ModularControl (prime)
open Certificates.PR589 Certificates.PR589.Nine
open FlatCoordinateLayout (rank)
open M8.RevMachine (ext)
local instance (w : ℕ) : NeZero (prime^w) := ⟨(pow_pos Shared50ModularControl.prime_prime.pos _).ne'⟩

/-- At fixed outer spectator coordinates the first sixteen digits form one
basis-program input block. The middle field is part of its payload stride. -/
theorem phaseBasisBlock_index {M : ℕ} [NeZero M] (v : Descriptor) (width : v.width = 64)
    (a row before : ℕ) (mid : Fin v.between) (post : Fin v.afterD)
    (x : Fin 16 → ZMod M) (h : Fin 48 → ZMod M) (t : Fin 64 → ZMod M) :
    let W := M^48*v.between*M^64*v.afterD
    let block := (a*v.rows+row)*v.beforeH+before
    let j : Fin W := finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (rank h,mid),rank t),post)
    let z := Fin.append x (Fin.append h t)
    RecursiveInterchangeLayout.index M v a row before (rank (fun k : Fin 64 => z (k.castAdd 64))).val
      mid (rank (fun k : Fin 64 => z (k.natAdd 64))).val post =
      block*(M^16*W)+(FlatCoordinateLayout.index x j).val := by
  intro W block j z
  have halves : z = Fin.append (Fin.append x h) t := by
    rw [Fin.append_assoc]; rfl
  simp only [halves,Fin.append_left,Fin.append_right,
    RecursiveInterchangeLayout.index,width,FlatCoordinateLayout.index_val,j,finProdFinEquiv,
    Equiv.coe_fn_mk,block,W]
  rw [show (rank (fun k => Fin.append x h k)).val = _ from ArbitraryWidthSliceTranspose.rank_append x h]
  ring

/-- Summing the linear basis charge over all prefix blocks bills each
physical cell once, including inherited rows and spectator coordinates. -/
theorem phaseBasisBlocks_cost (M : ℕ) (v : Descriptor) (width : v.width = 64) (rate : ℕ) :
    let W := M^48*v.between*M^64*v.afterD
    (v.beforeRows*v.rows*v.beforeH)*(rate*(M^16*W)) = rate*volume M v := by
  simp only [volume,width]
  ring

open M8.Machine.Segments in
/-- Run one basis pass on the contiguous block cut from a parent word.
The returned bit is read at the same spectator coordinates for every state. -/
theorem phaseBasisBlock_runs (v : Descriptor) (width : v.width = 64) (w : ℕ)
    (C : Matrix (Fin 8) (Fin 8) ℚ) (pass : CopyBasisPass C) (a row before : ℕ)
    (word : ℕ → ZMod 2) :
    let M := prime^w
    let W := M^48*v.between*M^64*v.afterD
    let block := (a*v.rows+row)*v.beforeH+before
    let input := fun i : Fin (M^16*W) => word (block*(M^16*W)+i.val)
    let stages := description _ pass.good
    let bank := fun y : Fin (M^16*W) → ZMod 2 => SharedBankStageInput.raw
      (FlatCoordinateShiftSharedBank.common (d := 16) (b := w) (W := W)
        (fun i => SparseRoleCircuit.encode (y i))) (FlatCoordinateCleanSchedule.tapeCount stages)
    0 < W → ∃ output, HoareTime (FlatCoordinateCleanSchedule.program stages)
      (fun z => z = bank input) (fun z => z = bank output) (FlatCoordinateCleanSchedule.constant stages*(M^16*W)) ∧
      ∀ s (h : Fin 48 → ZMod M) (t : Fin 64 → ZMod M) (mid : Fin v.between) (post : Fin v.afterD),
      let j : Fin W := finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (rank h,mid),rank t),post)
      let z := Fin.append (AffineFieldCoordinates.embed s) (Fin.append h t)
      let ops := (M8.Exchange.transformOps C C).map (AffineFieldProgram.mapOp (Swap.Modular.ratMod M))
      output (FlatCoordinateLayout.index (AffineFieldCoordinates.embed (AffineFieldProgram.run ops s)) j) =
        word (RecursiveInterchangeLayout.index M v a row before (rank (fun k : Fin 64 => z (k.castAdd 64))).val
          mid (rank (fun k : Fin 64 => z (k.natAdd 64))).val post) := by
  intro M W block input stages bank positive
  obtain ⟨output,run,read⟩ := copySegment_runs _ pass.good positive input (pass.legal w)
  refine ⟨output,run,?_⟩
  intro s h t mid post j z ops
  rw [phaseBasisBlock_index v width]
  exact read s j

/-- Between the two basis changes the routed recursive transpose realizes
the interval swap in the affine MOVE, with all idle coordinates fixed. -/
theorem phaseRankMove_read (v : Descriptor) (width : v.width = 64) (w : ℕ)
    (edge : ℕ × ℕ) (checked : Geometry.Moves.CheckedPair edge) (r : Fin 65)
    (paid : 0 < r.val) (rankEdge : r.val = Geometry.moveRank edge.1 edge.2) :
    let lo := min (Geometry.Dimensions.value edge.1) (Geometry.Dimensions.value edge.2)
    let hi := max (Geometry.Dimensions.value edge.1) (Geometry.Dimensions.value edge.2)
    ∃ C : Matrix (Fin 8) (Fin 8) ℚ, CopyBasisPass C.adjugate ∧ CopyBasisPass C ∧
    let g := 64-r.val
    let lane := {rankDescriptor (prime^w) r.val g v with width := r.val*w}
    let V := volume prime lane
    let route := (goodChildPackSchedule r.val g).flatMap adjacentDigitPairs ++
      ((phasePackSchedule lo hi).flatMap adjacentDigitPairs).reverse
    let view := fun ij : Fin 64 × Fin 64 => {(RecursiveInterchangeLayout.child (prime^w) 1 1 v ij.1 ij.2) with width := w}
    ∀ (size : ∀ ij, volume prime (view ij) = V),
    let act := fun (x : Fin V → ZMod 2) ij (j : Fin V) =>
      Shared50RecursiveNodeRows.transpose (one_dvd (view ij).rows) (fun k => x (k.cast (size ij))) (j.cast (size ij).symm)
    ∀ (a : Fin v.beforeRows) (row : Fin v.rows) (before : Fin v.beforeH)
      (mid : Fin v.between) (post : Fin v.afterD),
    let addr := fun (z : Fin 128 → ZMod (prime^w)) => RecursiveInterchangeLayout.index (prime^w) v a row before
      (rank (fun k : Fin 64 => z (k.castAdd 64))).val mid (rank (fun k : Fin 64 => z (k.natAdd 64))).val post
    ∀ (idle : Fin 112 → ZMod (prime^w)),
    let cell := fun s => addr (Fin.append (AffineFieldCoordinates.embed s) idle)
    ∀ (input loaded output : Fin V → ZMod 2),
    let spec := List.map (AffineFieldProgram.mapOp (Swap.Modular.ratMod (prime^w)))
    let unpacked := route.reverse.foldl act loaded
    let changed := Shared50RecursiveNodeRows.transpose (one_dvd lane.rows) unpacked
    let moved := route.foldl act changed
    (∀ s, ext loaded (cell (AffineFieldProgram.run (spec (M8.Exchange.transformOps C.adjugate C.adjugate)) s)) =
      ext input (cell s)) →
    (∀ s, ext output (cell (AffineFieldProgram.run (spec (M8.Exchange.transformOps C C)) s)) =
      ext moved (cell s)) →
    ∀ s, ext output (cell (AffineFieldProgram.run (selectedWord w edge) s)) = ext input (cell s) := by
  intro lo hi
  obtain ⟨C,shape,rev,fwd⟩ := modular_move_profile.choose_spec.1 edge checked
  refine ⟨C,rev,fwd,?_⟩
  have bounds := phaseInterval_bounds checked (rankEdge ▸ paid)
  have ordered : lo ≤ hi := bounds.1.le
  have bounded : hi ≤ 8 := bounds.2
  have rankWidth : r.val = hi-lo := by
    have diff := Geometry.Moves.rank edge checked
    change Geometry.moveRank edge.1 edge.2 = _ - _ + (_ - _) at diff
    dsimp only [lo,hi]
    omega
  intro g lane V route view size act a row before midIndex post addr idle cell input loaded output
    spec unpacked changed moved enter leave
  let split : 64 = r.val+g := (Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt)).symm
  suffices swap : ∀ (x y : Fin r.val → ZMod (prime^w)),
    ∀ (src dst : Fin 128 → ZMod (prime^w)) (pre mid suffix : List (ZMod (prime^w))),
    pre.length = lo → mid.length = 8-hi+lo →
    List.ofFn src = pre++List.ofFn x++mid++List.ofFn y++suffix →
    List.ofFn dst = pre++List.ofFn y++mid++List.ofFn x++suffix →
    ∀ word, let unpacked := route.reverse.foldl act word
            let changed := Shared50RecursiveNodeRows.transpose (one_dvd lane.rows) unpacked
            ext (route.foldl act changed) (addr dst) = ext word (addr src) by
    intro s
    let start := AffineFieldProgram.run (spec (M8.Exchange.transformOps C.adjugate C.adjugate)) s
    obtain ⟨pre,h,middle,d,suffix,hp,hh,hm,hd,hsrc,hdst⟩ := phaseInterval_digits ordered bounded start
    let vector (xs : List (ZMod (prime^w))) (sz : xs.length = hi-lo) :=
      fun j : Fin r.val => xs.get (j.cast (rankWidth.trans sz.symm))
    have digits (xs : List (ZMod (prime^w))) (sz : xs.length = hi-lo) : List.ofFn (vector xs sz) = xs := by
      have castList {m n : ℕ} (eqn : m = n) (f : Fin n → ZMod (prime^w)) :
          List.ofFn (fun j : Fin m => f (j.cast eqn)) = List.ofFn f := by subst n; rfl
      simp only [vector,castList,List.ofFn_get]
    simp only [selectedWord,selectedRaw,shape,rationalMoveWord_run]
    rw [leave]
    apply Eq.trans _ (enter s)
    apply swap (vector h hh) (vector d hd) _ _ pre middle (suffix++List.ofFn idle) hp hm _ _ loaded
    · simpa only [List.ofFn_fin_append,digits,List.append_assoc] using congrArg (· ++ List.ofFn idle) hsrc
    · simpa only [List.ofFn_fin_append,digits,List.append_assoc] using congrArg (· ++ List.ofFn idle) hdst
  intro x y src dst pre mid suffix prefixSize midSize srcFields dstFields word unpackedWord changedWord
  have castList {n m : ℕ} (eqn : n = m) (f : Fin m → ZMod (prime^w)) :
      List.ofFn (fun j : Fin n => f (j.cast eqn)) = List.ofFn f := by subst m; rfl
  let spectators := pre++mid++suffix
  have length : spectators.length = g+g := by
    have n := congrArg List.length srcFields
    simp only [List.length_ofFn,List.length_append] at n
    simp only [spectators,List.length_append]
    dsimp only [g]
    omega
  let left := spectators.take g
  let right := spectators.drop g
  have l : g = left.length := by simp [left,length]
  have d : g = right.length := by simp [right,length]
  let hg := fun j : Fin g => left.get (j.cast l)
  let tg := fun j : Fin g => right.get (j.cast d)
  have gaps : List.ofFn hg ++ List.ofFn tg = spectators := by
    simp only [hg,tg,castList,List.ofFn_get,left,right,List.take_append_drop]
  let fields := fun (h t : Fin r.val → ZMod (prime^w)) =>
    let pair := childFields hg tg (h,t)
    Fin.append (fun j : Fin 64 => pair.1 (j.cast split)) (fun j : Fin 64 => pair.2 (j.cast split))
  have place (h t : Fin r.val → ZMod (prime^w)) (z : Fin 128 → ZMod (prime^w))
      (layout : List.ofFn z = pre++List.ofFn h++mid++List.ofFn t++suffix) :
      route.foldl exchangeDigits (fields h t) = z := by
    apply phaseRankRoute_fields ordered bounded r rankWidth _ _ pre (List.ofFn h) mid (List.ofFn t) suffix
      prefixSize (by simp) midSize (by simp) _ layout
    change List.ofFn (fields h t) = List.ofFn h ++ spectators ++ List.ofFn t
    rw [← gaps]
    simp only [fields,childFields,List.ofFn_fin_append,Fin.cast_cast,castList,List.append_assoc]
  rw [← place y x dst dstFields,← place x y src srcFields]
  exact routedRankTranspose_read v width w r route size a row before midIndex post hg tg x y word

end IntegerMultBounds.MathlibTM2.M6.BitNode
