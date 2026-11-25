module

public import IntegerMultBounds.MathlibTM2.M6.BitParentPhaseRead
public import IntegerMultBounds.MathlibTM2.M6.BitCutoffNode

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks RecursiveInterchangeLayout
open Certificates.PR589 Certificates.PR589.Nine
open Shared50ModularControl (prime)
local instance (w : ℕ) : NeZero (prime^w) := ⟨(pow_pos Shared50ModularControl.prime_prime.pos _).ne'⟩

/-- Read the phase on any selection of spectators. A COPY address may select
a different physical prefix block for each spectator. -/
theorem phaseSpectatorOutput {w Z : ℕ} (v : Descriptor) (width : v.width = 64)
    (stage : Fin 9) (run : Fin 32 × Fin 5) (afterCopy : Bool) :
    let M := prime^w
    let W := M^48*v.between*M^64*v.afterD
    let X := Fin 142081 → Fin (volume M v) → ZMod 2
    ∀ (x y : X), (∀ a row before, let cell := phaseBlockCell M v width a row before
      (fun i => y i ∘ cell) = invocationPhaseOutput (w := w) stage run afterCopy (fun i => x i ∘ cell)) →
    ∀ (a : Fin Z → Fin v.beforeRows) (row : Fin Z → Fin v.rows) (before : Fin Z → Fin v.beforeH)
      (spectator : Fin Z → Fin W),
    let cell := fun s (j : Fin Z) => phaseBlockCell M v width (a j) (row j) (before j)
      (copyAddress.symm (s,spectator j))
    let project := fun (b : X) i (z : Fin (M^16*Z)) =>
      let p := copyAddress (Q := M) z
      b i (cell p.1 p.2)
    project y = invocationPhaseOutput (w := w) stage run afterCopy (project x) := by
  intro M W X x y block a row before spectator cell project
  let owner : Fin 661 ↪ Fin 142081 := ⟨ownerTape stage run.1 run.2,ownerTape_injective ..⟩
  let localWord (b : X) (j : Fin Z) := fun i => b i ∘ phaseBlockCell M v width (a j) (row j) (before j)
  have select (b : X) (j : Fin Z) : phaseRead (w := w) owner (project b) j =
      phaseRead (w := w) owner (localWord b j) (spectator j) := by
    unfold phaseRead
    apply congrArg Copy.extendStored
    funext r s
    change b _ (cell (copyAddress (copyAddress.symm (s,j))).1 (copyAddress (copyAddress.symm (s,j))).2) = _
    simp only [Equiv.apply_symm_apply]
    rfl
  funext i z
  obtain ⟨⟨s,j⟩,rfl⟩ := (copyAddress (Q := M) (W := Z)).symm.surjective z
  have localEq := block (a j) (row j) (before j)
  change localWord y j = invocationPhaseOutput (w := w) stage run afterCopy (localWord x j) at localEq
  by_cases inside : ∃ r, owner r = i
  · obtain ⟨r,rfl⟩ := inside
    have reads : phaseRead (w := w) owner (project y) j =
        phaseRead (w := w) owner (invocationPhaseOutput (w := w) stage run afterCopy (project x)) j := by
      rw [select,localEq]
      change phaseRead owner (runIndexedPhase _ _ _ _ _ _) _ = phaseRead owner (runIndexedPhase _ _ _ _ _ _) _
      rw [invocationIndexedPhase_read owner afterCopy,invocationIndexedPhase_read owner afterCopy,select]
    have atCell := congrFun (congrFun reads r.val) s
    simpa only [phaseRead,Copy.extendStored,dite_eq_left r.isLt,copyAddress_index] using atCell
  · have off : ∀ r, ownerTape stage run.1 run.2 r ≠ i := not_exists.mp inside
    have localOff := (congrFun localEq i).trans (invocationPhaseOutput_off stage run afterCopy (localWord x j) i off)
    rw [invocationPhaseOutput_off stage run afterCopy (project x) i off]
    simpa only [project,Equiv.apply_symm_apply,cell,localWord,Function.comp_apply] using congrFun localOff (copyAddress.symm (s,spectator j))

/-- Decode the COPY spectator in its label order: idle digits, label block,
matrix address, then the inherited prefix, row, middle and trailing fields.
The last physical field carries an additional fixed copy index. -/
noncomputable def copyPhaseFields (c : CutoffNodeInput) (copy : Fin 142080) (j : Fin c.stageWidth) :
    let M := prime^(c.w+1)
    Fin c.node.beforeRows × Fin c.rowsPerStage × Fin c.node.beforeH ×
      Fin (M^48*c.node.between*M^64*(c.node.afterD*142080)) :=
  let M := prime^(c.w+1)
  let sz : c.stageWidth = (M^112*c.node.beforeH)*c.stageFactor := by
    simp only [CutoffNodeInput.stageWidth,c.label,Nat.mul_assoc,M]
  let (label,trailing) := finProdFinEquiv.symm (j.cast sz)
  let (idle,before) := finProdFinEquiv.symm label
  let (head,tail) := finProdFinEquiv.symm (idle.cast (show M^112 = M^48*M^64 by rw [← pow_add]))
  let (arm,post) := finProdFinEquiv.symm trailing
  let (rowIndex,mid) := finProdFinEquiv.symm arm
  let (a,row) := finProdFinEquiv.symm rowIndex
  (a,row,before,finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (head,mid),tail),finProdFinEquiv (post,copy)))

/-- The physical parent cell used by one packed COPY stream. -/
noncomputable def copyPhaseCell (c : CutoffNodeInput) (copy : Fin 142080) :
    let M := prime^(c.w+1)
    let v : Descriptor := {c.node with rows := c.rowsPerStage, width := 64, afterD := c.node.afterD*142080}
    Fin (M^16*c.stageWidth) → Fin (volume M v) :=
  fun z =>
    let (s,j) := copyAddress (Q := prime^(c.w+1)) z
    let (a,row,before,localIndex) := copyPhaseFields c copy j
    phaseBlockCell _ _ rfl a row before (copyAddress.symm (s,localIndex))

/-- The widened physical phase produces the specified pre- or post-COPY
component on each of its 142080 trailing copies. -/
theorem copyPhaseComponent (c : CutoffNodeInput) (stage : Fin 9) (run : Fin 32 × Fin 5) (afterCopy : Bool)
    (copy : Fin 142080) :
    let w := c.w+1
    let M := prime^w
    let v : Descriptor := {c.node with rows := c.rowsPerStage, width := 64, afterD := c.node.afterD*142080}
    let cell := copyPhaseCell c copy
    ∀ (x y : Fin 142081 → Fin (volume M v) → ZMod 2),
      (∀ a row before, let block := phaseBlockCell M v rfl a row before
        (fun i => y i ∘ block) = invocationPhaseOutput (w := w) stage run afterCopy (fun i => x i ∘ block)) →
      InvocationComponentEffect stage run w (M^112*c.B) c.stageFactor (if afterCopy then 2 else 0)
        (fun i => x i ∘ cell) (fun i => y i ∘ cell) := by
  intro w M v cell x y output
  let fields := copyPhaseFields c copy
  have result := phaseSpectatorOutput (w := w) v rfl stage run afterCopy x y output
    (fun j => (fields j).1) (fun j => (fields j).2.1) (fun j => (fields j).2.2.1) (fun j => (fields j).2.2.2)
  cases afterCopy <;> exact result

/-- Combine the two physical sweeps with a COPY execution on the same
stream. All three components read the identical parent addresses. -/
theorem copyPhaseHandoff (c : CutoffNodeInput) (stage : Fin 9) (run : Fin 32 × Fin 5) :
    let w := c.w+1
    let M := prime^w
    let v : Descriptor := {c.node with rows := c.rowsPerStage, width := 64, afterD := c.node.afterD*142080}
    let X := Fin 142081 → Fin (volume M v) → ZMod 2
    let phase := fun (side : Bool) (x y : X) => ∀ a row before,
      let block := phaseBlockCell M v rfl a row before
      (fun i => y i ∘ block) = invocationPhaseOutput (w := w) stage run side (fun i => x i ∘ block)
    let stream := fun (b : X) copy i => b i ∘ copyPhaseCell c copy
    ∀ (x a b y : X), phase false x a → phase true b y → ∀ copy,
      InvocationComponentEffect stage run w (M^112*c.B) c.stageFactor 1 (stream a copy) (stream b copy) →
      BorrowedStep stage w (M^112*c.B) c.stageFactor run (stream x copy) (stream y copy) := by
  intro w M v X phase stream x a b y left right copy middle
  exact invocationComponentEffects stage run _ _ _ _ (copyPhaseComponent c stage run false copy x a left)
    middle (copyPhaseComponent c stage run true copy b y right)

end IntegerMultBounds.MathlibTM2.M6.BitNode
