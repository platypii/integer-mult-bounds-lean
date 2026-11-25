module

public import IntegerMultBounds.MathlibTM2.M6.BitPhaseCopyRead

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks RecursiveInterchangeLayout
open Certificates.PR589 Certificates.PR589.Nine
open Shared50ModularControl (prime)
local instance (w : ℕ) : NeZero (prime^w) := ⟨(pow_pos Shared50ModularControl.prime_prime.pos _).ne'⟩

/-- The phase layout of one scheduled role, with its inherited trailing field. -/
noncomputable abbrev phaseRole (c : CutoffNodeInput) : Descriptor :=
  {c.node with rows := c.rowsPerStage, width := 64}

noncomputable def roleCopyFields (c : CutoffNodeInput) :
    let M := prime^(c.w+1)
    Fin c.stageWidth ≃ Fin c.node.beforeRows × Fin c.rowsPerStage × Fin c.node.beforeH ×
      Fin (M^48*c.node.between*M^64*c.node.afterD) := by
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
    (Equiv.refl (Fin c.node.afterD))).trans finProdFinEquiv
  refine unpack.trans ((Equiv.mk ?_ ?_ ?_ ?_).trans
    ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr pack))))
  · exact fun ⟨⟨⟨head,tail⟩,before⟩,⟨⟨a,row⟩,mid⟩,post⟩ => (a,row,before,((head,mid),tail),post)
  · exact fun ⟨a,row,before,⟨⟨head,mid⟩,tail⟩,post⟩ => (((head,tail),before),((a,row),mid),post)
  · intro p; rfl
  · intro p; rfl

/-- All COPY addresses of one invocation use exactly one scheduled role. -/
noncomputable def roleCopyAddress (c : CutoffNodeInput) :
    let M := prime^(c.w+1)
    Fin (M^16*c.stageWidth) ≃ Fin (volume M (phaseRole c)) := by
  intro M
  let v := phaseRole c
  let W := M^48*v.between*M^64*v.afterD
  let size : (v.beforeRows*v.rows*v.beforeH)*(M^16*W) = volume M v := by
    simpa only [Nat.one_mul] using phaseBasisBlocks_cost M v rfl 1
  let cells := ((((@finProdFinEquiv v.beforeRows v.rows).prodCongr (Equiv.refl (Fin v.beforeH))).trans finProdFinEquiv).prodCongr
    (copyAddress (Q := M) (W := W)).symm).trans (finProdFinEquiv.trans (finCongr size))
  let decode := (copyAddress (Q := M) (W := c.stageWidth)).trans ((Equiv.refl _).prodCongr (roleCopyFields c))
  refine decode.trans ((Equiv.mk ?_ ?_ ?_ ?_).trans cells)
  · exact fun ⟨s,a,row,before,j⟩ => (((a,row),before),s,j)
  · exact fun ⟨⟨⟨a,row⟩,before⟩,s,j⟩ => (s,a,row,before,j)
  · intro p; rfl
  · intro p; rfl

/-- The idle stage and the borrowed invocation read the same role cell when
the tape is stored in the invocation's flat order. -/
theorem roleIdlePhaseRead (c : CutoffNodeInput) :
    let w := c.w+1
    let M := prime^w
    let v := phaseRole c
    let size : volume prime (idleLayout w c.B c.stageFactor) = M^16*c.stageWidth := by
      simp only [volume,CutoffNodeInput.stageWidth,pow_zero,mul_one]
      rw [show M^128 = M^16*M^112 by rw [← pow_add]]
      simp only [M,w,Nat.mul_assoc]
    ∀ (x : Fin (volume M v) → ZMod 2) (s : Swap.Shear.State (Fin 8) (ZMod M))
      (exterior : Fin 112 → ZMod M) (b : Fin c.B) (t : Fin c.stageFactor) (g : Cover.LabelPadding.Label 64 w),
      let j := labelSpectator g (alignedCell exterior b t)
      let f := roleCopyFields c j
      chartRead (fun i => x (roleCopyAddress c (i.cast size))) g
        (idleDigitCell rfl (fun k => Fin.addCases (motive := fun _ => ZMod M) (AffineFieldCoordinates.embed s) exterior k) b t) =
        x (phaseBlockCell M v rfl f.1 f.2.1 f.2.2.1 (copyAddress.symm (s,f.2.2.2))) := by
  intro w M v size x s exterior b t g j f
  rw [alignedSweep_read]
  let z := alignedOffset (AffineFieldCoordinates.embed s) exterior b t g
  change M8.RevMachine.ext _ (z.cast size.symm).val = _
  rw [M8.RevMachine.ext_apply]
  change x (roleCopyAddress c (copyAddress.symm (s,j))) = _
  apply congrArg x
  change (let p := copyAddress (copyAddress.symm (s,j))
          let a := roleCopyFields c p.2
          phaseBlockCell M v rfl a.1 a.2.1 a.2.2.1 (copyAddress.symm (p.1,a.2.2.2))) = _
  simp only [Equiv.apply_symm_apply]
  rfl

theorem phaseRoleVolume (c : CutoffNodeInput) : volume (prime^(c.w+1)) (phaseRole c) = c.cells := by
  have size := Fintype.card_congr (roleCopyAddress c)
  simp only [Fintype.card_fin] at size
  exact size.symm.trans c.stageCells

theorem rolePhaseComponent (c : CutoffNodeInput) (stage : Fin 9) (run : StageRun) (afterCopy : Bool) :
    let w := c.w+1
    let M := prime^w
    let v := phaseRole c
    ∀ (x y : Fin 142081 → Fin (volume M v) → ZMod 2),
      (∀ a row before, let block := phaseBlockCell M v rfl a row before
        (fun i => y i ∘ block) = invocationPhaseOutput (w := w) stage run afterCopy (fun i => x i ∘ block)) →
      InvocationComponentEffect stage run w (M^112*c.B) c.stageFactor (if afterCopy then 2 else 0)
        (fun i => x i ∘ roleCopyAddress c) (fun i => y i ∘ roleCopyAddress c) := by
  intro w M v x y output
  let fields := roleCopyFields c
  have result := phaseSpectatorOutput (w := w) v rfl stage run afterCopy x y output
    (fun j => (fields j).1) (fun j => (fields j).2.1) (fun j => (fields j).2.2.1) (fun j => (fields j).2.2.2)
  cases afterCopy <;> exact result

/-- A flat phase execution gives the physical phase on every prefix block when
the owner tapes use the role COPY order. -/
theorem rolePhaseBlocks (c : CutoffNodeInput) (stage : Fin 9) (run : StageRun) (side : Bool) :
    let w := c.w+1
    let M := prime^w
    let v := phaseRole c
    let read := fun (x : Fin 142081 → Fin (volume M v) → ZMod 2) i => x i ∘ roleCopyAddress c
    ∀ x y, read y = invocationPhaseOutput (w := w) stage run side (read x) →
      ∀ a row before, let block := phaseBlockCell M v rfl a row before
        (fun i => y i ∘ block) = invocationPhaseOutput (w := w) stage run side (fun i => x i ∘ block) := by
  intro w M v read x y step a row before block
  let owner : Fin 661 ↪ Fin 142081 := ⟨ownerTape stage run.1 run.2,ownerTape_injective ..⟩
  let localWord := fun (b : Fin 142081 → Fin (volume M v) → ZMod 2) i => b i ∘ block
  let field := roleCopyFields c
  have addr j s : roleCopyAddress c (copyAddress.symm (s,field.symm (a,row,before,j))) =
      block (copyAddress.symm (s,j)) := by
    change (let p := copyAddress (copyAddress.symm (s,field.symm (a,row,before,j)))
            let f := field p.2
            phaseBlockCell M v rfl f.1 f.2.1 f.2.2.1 (copyAddress.symm (p.1,f.2.2.2))) = _
    simp only [Equiv.apply_symm_apply]
    rfl
  have select b j : phaseRead (w := w) owner (localWord b) j =
      phaseRead owner (read b) (field.symm (a,row,before,j)) := by
    unfold phaseRead
    apply congrArg Copy.extendStored
    funext r s
    exact congrArg (b _) (addr j s).symm
  funext i z
  obtain ⟨⟨s,j⟩,rfl⟩ := (copyAddress (Q := M)).symm.surjective z
  by_cases hit : ∃ r, owner r = i
  · obtain ⟨r,rfl⟩ := hit
    have h := select y j
    rw [step] at h
    change phaseRead owner (localWord y) j = phaseRead owner (runIndexedPhase _ _ _ _ _ _) _ at h
    rw [invocationIndexedPhase_read owner side,← select] at h
    have eq := h.trans (invocationIndexedPhase_read owner side (localWord x) j).symm
    have atCell := congrFun (congrFun eq r.val) s
    simp only [phaseRead,Copy.extendStored,dite_eq_left r.isLt,copyAddress_index] at atCell ⊢
    exact atCell
  · have off := not_exists.mp hit
    rw [invocationPhaseOutput_off stage run side _ i off]
    have eq := (congrFun step i).trans (invocationPhaseOutput_off stage run side _ i off)
    have atCell := congrFun eq (copyAddress.symm (s,field.symm (a,row,before,j)))
    simpa only [read,Function.comp_apply,addr] using atCell

/-- Both phase sweeps and the middle COPY use the same role-sized address map. -/
theorem roleCopyHandoff (c : CutoffNodeInput) (stage : Fin 9) (run : StageRun) :
    let w := c.w+1
    let M := prime^w
    let v := phaseRole c
    let X := Fin 142081 → Fin (volume M v) → ZMod 2
    let phase := fun (side : Bool) (x y : X) => ∀ a row before,
      let block := phaseBlockCell M v rfl a row before
      (fun i => y i ∘ block) = invocationPhaseOutput (w := w) stage run side (fun i => x i ∘ block)
    let read := fun (x : X) i => x i ∘ roleCopyAddress c
    ∀ (x a b y : X), phase false x a →
      InvocationComponentEffect stage run w (M^112*c.B) c.stageFactor 1 (read a) (read b) →
      phase true b y → BorrowedStep stage w (M^112*c.B) c.stageFactor run (read x) (read y) := by
  intro w M v X phase read x a b y left middle right
  exact invocationComponentEffects stage run _ _ _ _ (rolePhaseComponent c stage run false x a left)
    middle (rolePhaseComponent c stage run true b y right)

end IntegerMultBounds.MathlibTM2.M6.BitNode
