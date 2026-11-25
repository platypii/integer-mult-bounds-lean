module

public import IntegerMultBounds.MathlibTM2.M6.BitPhaseCopyRead

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Certificates.PR589 Certificates.PR589.Nine
open Shared50ModularControl (prime)
local instance (w : ℕ) : NeZero (prime^w) := ⟨(pow_pos Shared50ModularControl.prime_prime.pos _).ne'⟩

/-- Interleave COPY streams along the innermost spectator dimension, leaving
the active state and the matrix-label address unchanged. -/
noncomputable def interleaveCopyStreams (w B K copies : ℕ) :
    let M := prime^w
    let L := B*prime^(64*(w*64))
    Fin copies × Fin (M^16*(L*K)) ≃ Fin (M^16*(L*(K*copies))) := by
  intro M L
  let split := (Equiv.refl (Fin copies)).prodCongr (copyAddress (Q := M) (W := L*K))
  let spectator := finProdFinEquiv.trans (finCongr (Nat.mul_assoc L K copies))
  let reorder := (Equiv.prodComm (Fin copies) (Swap.Shear.State (Fin 8) (ZMod M) × Fin (L*K))).trans (Equiv.prodAssoc _ _ _)
  exact ((split.trans reorder).trans ((Equiv.refl _).prodCongr spectator)).trans copyAddress.symm

/-- A single wide COPY effect supplies every trailing stream's middle
component; the proof does not iterate the recursive calls. -/
theorem wideCopyComponent {w B K copies : ℕ} (stage : Fin 9) (run : Fin 32 × Fin 5) :
    let M := prime^w
    let L := B*prime^(64*(w*64))
    let place := interleaveCopyStreams w B K copies
    ∀ (x y : Fin 142081 → Fin (M^16*(L*(K*copies))) → ZMod 2),
      InvocationComponentEffect stage run w B (K*copies) 1 x y →
      ∀ i : Fin copies, InvocationComponentEffect stage run w B K 1
        (fun k z => x k (place (i,z))) (fun k z => y k (place (i,z))) := by
  intro M L place x y wide i
  let owner : Fin 661 ↪ Fin 142081 := ⟨ownerTape stage run.1 run.2,ownerTape_injective ..⟩
  let atCopy (j : Fin (L*K)) := (finProdFinEquiv (j,i)).cast (Nat.mul_assoc L K copies)
  have read (b : Fin 142081 → Fin (M^16*(L*(K*copies))) → ZMod 2) (j : Fin (L*K)) :
      phaseRead (w := w) owner (fun k z => b k (place (i,z))) j = phaseRead (w := w) owner b (atCopy j) := by
    unfold phaseRead
    apply congrArg Copy.extendStored
    funext k s
    change b _ (copyAddress.symm ((copyAddress (copyAddress.symm (s,j))).1,atCopy (copyAddress (copyAddress.symm (s,j))).2)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  change (_ ∧ _) at wide ⊢
  constructor
  · intro g cell
    let big : Cover.LabelEntry.Cell (copyLabelLayout w B (K*copies)) B :=
      ⟨cell.a,cell.row,cell.b,cell.h,cell.mid,cell.d,finProdFinEquiv (cell.after,i)⟩
    have label : atCopy (labelSpectator g cell) = labelSpectator g big := by
      apply Fin.ext
      simp only [atCopy,labelSpectator,big,finProdFinEquiv_apply_val,Fin.val_cast]
      ring
    change phaseRead (w := w) owner _ _ = Copy.run _ _ (phaseRead (w := w) owner _ _)
    rw [read,read,label]
    exact wide.1 g big
  · intro k live outside
    funext z
    exact congrFun (wide.2 k live outside) (place (i,z))

/-- Convert a single wide COPY address to its physical phase address. -/
noncomputable def wideCopyAddress (c : CutoffNodeInput) :
    let M := prime^(c.w+1)
    let v : RecursiveInterchangeLayout.Descriptor :=
      {c.node with rows := c.rowsPerStage, width := 64, afterD := c.node.afterD*142080}
    Fin (M^16*((M^112*c.B)*prime^(64*((c.w+1)*64))*(c.stageFactor*142080))) ≃
      Fin (RecursiveInterchangeLayout.volume M v) :=
  (interleaveCopyStreams (c.w+1) ((prime^(c.w+1))^112*c.B) c.stageFactor 142080).symm.trans (copyPhaseCellEquiv c)

@[simp] theorem wideCopyAddress_stream (c : CutoffNodeInput) (copy : Fin 142080) (z : Fin ((prime^(c.w+1))^16*c.stageWidth)) :
    let w := c.w+1
    let M := prime^w
    wideCopyAddress c (interleaveCopyStreams w (M^112*c.B) c.stageFactor 142080 (copy,z)) = copyPhaseCell c copy z := by
  intro w M
  let E : Fin 142080 × Fin (M^16*c.stageWidth) ≃ Fin (M^16*((M^112*c.B)*prime^(64*(w*64))*(c.stageFactor*142080))) :=
    interleaveCopyStreams w (M^112*c.B) c.stageFactor 142080
  have cancel {A B C : Type} (e : A ≃ B) (f : A ≃ C) (p : A) : (e.symm.trans f) (e p) = f p := by simp
  exact (cancel E (copyPhaseCellEquiv c) (copy,z)).trans (copyPhaseCellEquiv_apply c copy z)

open RecursiveInterchangeLayout in
/-- One wide COPY between the physical phase outputs gives a borrowed
invocation on every stream and restores every unused physical owner. -/
theorem wideCopyHandoff (c : CutoffNodeInput) (stage : Fin 9) (run : Fin 32 × Fin 5) :
    let w := c.w+1
    let M := prime^w
    let v : Descriptor := {c.node with rows := c.rowsPerStage, width := 64, afterD := c.node.afterD*142080}
    let X := Fin 142081 → Fin (volume M v) → ZMod 2
    let phase := fun (side : Bool) (x y : X) => ∀ a row before,
      let block := phaseBlockCell M v rfl a row before
      (fun i => y i ∘ block) = invocationPhaseOutput (w := w) stage run side (fun i => x i ∘ block)
    let wide := fun (data : X) i => data i ∘ wideCopyAddress c
    ∀ (x a b y : X), phase false x a →
      InvocationComponentEffect stage run w (M^112*c.B) (c.stageFactor*142080) 1 (wide a) (wide b) →
      phase true b y →
      (∀ copy, BorrowedStep stage w (M^112*c.B) c.stageFactor run
        (fun i => x i ∘ copyPhaseCell c copy) (fun i => y i ∘ copyPhaseCell c copy)) ∧
      ∀ k, k ≠ Fin.last 142080 → (∀ j, ownerTape stage run.1 run.2 j ≠ k) → y k = x k := by
  intro w M v X phase wide x a b y left middle right
  have streams (copy : Fin 142080) := wideCopyComponent (w := w) (B := M^112*c.B) (K := c.stageFactor) (copies := 142080) stage run (wide a) (wide b) middle copy
  have restrict (data : X) (copy : Fin 142080) :
      (fun i z => wide data i (interleaveCopyStreams w (M^112*c.B) c.stageFactor 142080 (copy,z))) =
      (fun i => data i ∘ copyPhaseCell c copy) := by
    funext i z
    exact congrArg (data i) (wideCopyAddress_stream c copy z)
  have borrowed (copy : Fin 142080) := copyPhaseHandoff c stage run x a b y left right copy (by
    exact (congrArg₂ (InvocationComponentEffect stage run w (M^112*c.B) c.stageFactor 1)
      (restrict a copy) (restrict b copy)).mp (streams copy))
  exact ⟨borrowed,copyPhaseOwnerFrame c stage run x y borrowed⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
