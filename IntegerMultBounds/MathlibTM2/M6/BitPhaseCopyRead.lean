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
noncomputable def copyPhaseFieldsEquiv (c : CutoffNodeInput) :
    let M := prime^(c.w+1)
    Fin 142080 × Fin c.stageWidth ≃ Fin c.node.beforeRows × Fin c.rowsPerStage × Fin c.node.beforeH ×
      Fin (M^48*c.node.between*M^64*(c.node.afterD*142080)) := by
  intro M
  let idle := (finCongr (show M^112 = M^48*M^64 by rw [← pow_add])).trans finProdFinEquiv.symm
  let label := finProdFinEquiv.symm.trans (idle.prodCongr (Equiv.refl (Fin c.node.beforeH)))
  let row := (finProdFinEquiv.symm : Fin (c.node.beforeRows*c.rowsPerStage) ≃ _)
  let arm := finProdFinEquiv.symm.trans (row.prodCongr (Equiv.refl (Fin c.node.between)))
  let trailing := finProdFinEquiv.symm.trans (arm.prodCongr (Equiv.refl (Fin c.node.afterD)))
  let width : c.stageWidth = (M^112*c.node.beforeH)*c.stageFactor := by
    simp only [CutoffNodeInput.stageWidth,c.label,Nat.mul_assoc,M]
  let unpack := ((finCongr width).trans finProdFinEquiv.symm).trans (label.prodCongr trailing)
  let pack := ((((@finProdFinEquiv (M^48) c.node.between).prodCongr (Equiv.refl (Fin (M^64)))).trans finProdFinEquiv).prodCongr
    (finProdFinEquiv : Fin c.node.afterD × Fin 142080 ≃ _)).trans finProdFinEquiv
  refine ((Equiv.refl (Fin 142080)).prodCongr unpack).trans ((Equiv.mk ?_ ?_ ?_ ?_).trans
    ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr pack))))
  · exact fun ⟨copy,⟨⟨head,tail⟩,before⟩,⟨⟨a,row⟩,mid⟩,post⟩ => (a,row,before,((head,mid),tail),post,copy)
  · exact fun ⟨a,row,before,⟨⟨head,mid⟩,tail⟩,post,copy⟩ => (copy,((head,tail),before),((a,row),mid),post)
  · intro p; rfl
  · intro p; rfl

noncomputable abbrev copyPhaseFields (c : CutoffNodeInput) (copy : Fin 142080) (j : Fin c.stageWidth) :=
  copyPhaseFieldsEquiv c (copy,j)

/-- The physical parent cell used by one packed COPY stream. -/
noncomputable def copyPhaseCell (c : CutoffNodeInput) (copy : Fin 142080) :
    let M := prime^(c.w+1)
    let v : Descriptor := {c.node with rows := c.rowsPerStage, width := 64, afterD := c.node.afterD*142080}
    Fin (M^16*c.stageWidth) → Fin (volume M v) :=
  fun z =>
    let (s,j) := copyAddress (Q := prime^(c.w+1)) z
    let (a,row,before,localIndex) := copyPhaseFields c copy j
    phaseBlockCell _ _ rfl a row before (copyAddress.symm (s,localIndex))

/-- The COPY streams partition the physical word, including every inherited
prefix and trailing cell. -/
noncomputable def copyPhaseCellEquiv (c : CutoffNodeInput) :
    let M := prime^(c.w+1)
    let v : Descriptor := {c.node with rows := c.rowsPerStage, width := 64, afterD := c.node.afterD*142080}
    Fin 142080 × Fin (M^16*c.stageWidth) ≃ Fin (volume M v) := by
  intro M v
  let W := M^48*v.between*M^64*v.afterD
  let size : (v.beforeRows*v.rows*v.beforeH)*(M^16*W) = volume M v := by
    simpa only [Nat.one_mul] using phaseBasisBlocks_cost M v rfl 1
  let cells := ((((@finProdFinEquiv v.beforeRows v.rows).prodCongr (Equiv.refl (Fin v.beforeH))).trans finProdFinEquiv).prodCongr
    (copyAddress (Q := M) (W := W)).symm).trans (finProdFinEquiv.trans (finCongr size))
  let field := copyPhaseFieldsEquiv c
  let split := (Equiv.refl (Fin 142080)).prodCongr (copyAddress (Q := M) (W := c.stageWidth))
  let regroup := (Equiv.prodAssoc (Fin 142080) (Swap.Shear.State (Fin 8) (ZMod M)) (Fin c.stageWidth)).symm.trans ((Equiv.prodComm _ _).prodCongr (Equiv.refl _))
  let decode := ((split.trans regroup).trans (Equiv.prodAssoc _ _ _)).trans ((Equiv.refl _).prodCongr field)
  refine decode.trans ((Equiv.mk ?_ ?_ ?_ ?_).trans cells)
  · exact fun ⟨s,a,row,before,j⟩ => (((a,row),before),s,j)
  · exact fun ⟨⟨⟨a,row⟩,before⟩,s,j⟩ => (s,a,row,before,j)
  · intro p; rfl
  · intro p; rfl

@[simp] theorem copyPhaseCellEquiv_apply (c : CutoffNodeInput) (copy : Fin 142080) (j) :
    copyPhaseCellEquiv c (copy,j) = copyPhaseCell c copy j := rfl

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

/-- Off-register restoration on all COPY streams implies restoration of the
entire physical owner, including its inherited rows and spectator cells. -/
theorem copyPhaseOwnerFrame (c : CutoffNodeInput) (stage : Fin 9) (run : Fin 32 × Fin 5) :
    let w := c.w+1
    let M := prime^w
    let v : Descriptor := {c.node with rows := c.rowsPerStage, width := 64, afterD := c.node.afterD*142080}
    ∀ (x y : Fin 142081 → Fin (volume M v) → ZMod 2),
      (∀ copy, BorrowedStep stage w (M^112*c.B) c.stageFactor run
        (fun i => x i ∘ copyPhaseCell c copy) (fun i => y i ∘ copyPhaseCell c copy)) →
      ∀ k, k ≠ Fin.last 142080 → (∀ j, ownerTape stage run.1 run.2 j ≠ k) → y k = x k := by
  intro w M v x y streams k live outside
  funext l
  obtain ⟨⟨copy,j⟩,rfl⟩ := (copyPhaseCellEquiv c).surjective l
  exact congrFun ((streams copy).2 k live outside) j

end IntegerMultBounds.MathlibTM2.M6.BitNode
