module

public import IntegerMultBounds.MathlibTM2.M6.BitBandCopySweep
public import IntegerMultBounds.MathlibTM2.M6.BitWideCopyEffect

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback RecursiveInterchangeLayout
open Certificates.PR589 Certificates.PR589.Nine
open Shared50ModularControl (prime)

/-- Carry the trailing COPY dimension through an entire recursive path. -/
private theorem wideCopyPath (v : Descriptor) (path : List (Fin nodeChildren5.length)) :
    path.foldl (scheduledChild prime) {v with afterD := v.afterD*142080} =
      {path.foldl (scheduledChild prime) v with afterD := (path.foldl (scheduledChild prime) v).afterD*142080} := by
  induction path generalizing v with
  | nil => rfl
  | cons i path ih => exact ih (scheduledChild prime v i)

noncomputable def CutoffNodeInput.wideCopy (c : CutoffNodeInput) : CutoffNodeInput :=
  {c with
    root := {c.root with afterD := c.root.afterD*142080}
    active := by rw [wideCopyPath]; exact c.active
    width := by rw [wideCopyPath]; exact c.width
    rows := by rw [wideCopyPath]; exact c.rows
    label := by rw [wideCopyPath]; exact c.label
    positive := by
      rw [wideCopyPath]
      exact ⟨c.positive.1,c.positive.2.1,c.positive.2.2.1,c.positive.2.2.2.1,
        Nat.mul_pos c.positive.2.2.2.2 (by decide)⟩}

theorem wideCopyFactor (c : CutoffNodeInput) : c.wideCopy.stageFactor = c.stageFactor*142080 := by
  change (c.wideCopy.node.beforeRows*c.rowsPerStage*c.wideCopy.node.between*c.wideCopy.node.afterD) = _
  rw [show c.wideCopy.node = {c.node with afterD := c.node.afterD*142080} from wideCopyPath ..]
  simp only [CutoffNodeInput.stageFactor,Nat.mul_assoc]

theorem wideCopyCells (c : CutoffNodeInput) : c.wideCopy.cells = c.cells*142080 := by
  rw [← c.wideCopy.stageCells,← c.stageCells]
  change (prime^(c.w+1))^16*(_*c.wideCopy.stageFactor) = (prime^(c.w+1))^16*(_*c.stageFactor)*142080
  rw [wideCopyFactor]
  simp only [Nat.mul_assoc]
  rfl

/-- The widened child occupies a whole original parent. This is the volume
that must be accounted for when installing the widened sweep in the recurrence. -/
theorem wideCopyChildVolume (c : CutoffNodeInput) (i : Fin nodeChildren5.length) :
    volume prime (scheduledChild prime c.wideCopy.node i) = volume prime c.node := by
  let p := c.wideCopy
  have size := (scheduledChild_measures prime p.node ⟨_,p.width⟩ ⟨_,p.rows⟩ i).2
  rw [← p.cells_share] at size
  have cells : volume prime (scheduledChild prime p.node i) = p.cells := by omega
  exact cells.trans ((wideCopyCells c).trans c.cells_share)

/-- Above the cutoff band all nine COPY children are live. Their equal widths
also let the dispatcher test the recursive-call threshold once per sweep. -/
theorem wideCopyDispatch (c : CutoffNodeInput) (stage : Fin 9) (run : StageRun)
    (above : 64*c.cutoff < 49*(c.w+1)) :
    let child := fun j => scheduledChild prime c.wideCopy.node (copyChildPosition (stage,run,j))
    ∀ j, c.cutoff < (child j).width ∧
      (4096*c.cutoff < 49*(child j).width ↔ 4096*c.cutoff < 343*(c.w+1)) := by
  intro child j
  have width : (child j).width = 7*(c.w+1) := by
    change nodeChildren5[(copyChildPosition (stage,run,j)).val]*(c.wideCopy.node.width/64) = _
    rw [c.wideCopy.width,copyChildPosition_rank stage run.1 run.2 j]
    change 7*(64*(c.w+1)/64) = _
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 64)]
  rw [width]
  omega

private theorem wideBandStreams {w B K f : ℕ} (size : f = K*142080) (stage : Fin 9) (run : StageRun) :
    let L := B*prime^(64*(w*64))
    let V := (prime^w)^16*(L*f)
    let cell := fun i z => (interleaveCopyStreams w B K 142080 (i,z)).cast
      (show (prime^w)^16*(L*(K*142080)) = V by dsimp only [V]; rw [size])
    ∀ (x y : Fin 142081 → Fin V → ZMod 2), InvocationComponentEffect stage run w B f 1 x y →
      ∀ i, InvocationComponentEffect stage run w B K 1 (fun k z => x k (cell i z)) (fun k z => y k (cell i z)) := by
  subst f
  exact wideCopyComponent stage run

/-- The cutoff-band machine runs the nine COPY windows once on the widened
word. Its single execution supplies the middle effect for every stream. -/
theorem wideBandCopySweep {U : Type} (stage : Fin 9) (run : StageRun) :
    let J := Fin Copy.lifecycles.length
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → ∃ minimum leafRate : ℝ, ∀ D, minimum ≤ D →
      ∃ (N : ℕ) (fan : Fin (142081+2) ↪ Fin N) (R : Type) (host : R → Pr R N Q prime U)
        (code : Pr R N Q prime U) (setup : Pr Empty (N+7) Q prime U) (rate base swaps : J → ℕ),
      ∀ (c : CutoffNodeInput) blocks, c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
        c.root.beforeH = blocks*prime^(64*c.root.width) → 49*(c.w+1) ≤ 64*c.cutoff →
      let p := c.wideCopy
      ∀ shared : Stacks (142081+2) prime, ∃ prepared : Stacks N prime, embStk fan prepared = shared ∧
      PhaseSeedExec setup fan Copy.lifecycles.length p prepared ∧
      let w := c.w+1
      let B := (prime^w)^112*c.B
      let V := (prime^w)^16*p.stageWidth
      let cell := fun i z => (interleaveCopyStreams w B c.stageFactor 142080 (i,z)).cast
        (show (prime^w)^16*(B*prime^(64*(w*64))*(c.stageFactor*142080)) = V by
          change _ = (prime^w)^16*(B*prime^(64*(w*64))*p.stageFactor)
          rw [wideCopyFactor])
      let bill := fun j : J =>
        let child := scheduledChild prime p.node (copyChildPosition (stage,run,j))
        cutoffTreeBudget D leafRate c.cutoff (c.depth-(c.path.length+1)) child+
          (rate j+base j+swaps j*swapVolumeRate c.w)*(c.cells*142080)+653
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan fan x S → PrivateTapes fan prepared S →
        ∃ z F t out, Exec host code (mk u S) t (mk z F) ∧ z.user = u.user ∧
          CleanupBound S F (t+tapeCharge cleanupWeight (frameSlots fan) F)
            ((List.ofFn bill).sum+1+tapeCharge cleanupWeight (frameSlots fan) S) ∧
          HelperFan fan out F ∧ ∀ i, InvocationComponentEffect stage run w B c.stageFactor 1
            (fun k z => x k (cell i z)) (fun k z => out k (cell i z)) := by
  intro J
  obtain ⟨states,compile⟩ := selectedBandCopySweep (U := U) stage run
  refine ⟨states,?_⟩
  intro Q enough
  obtain ⟨minimum,leaf,build⟩ := compile enough
  refine ⟨minimum,leaf,?_⟩
  intro D large
  obtain ⟨N,fan,R,host,code,setup,rate,base,swaps,execute⟩ := build D large
  refine ⟨N,fan,R,host,code,setup,rate,base,swaps,?_⟩
  intro c blocks root rows label band p shared
  have positive : p.root.Positive := ⟨root.1,root.2.1,root.2.2.1,root.2.2.2.1,Nat.mul_pos root.2.2.2.2 (by decide)⟩
  obtain ⟨prepared,view,load,perform⟩ := execute p blocks positive rows label band shared
  refine ⟨prepared,view,load,?_⟩
  intro w B V cell bill x u S live clean
  obtain ⟨z,F,t,out,exec,user,paid,done,effect⟩ := perform x u S live clean
  have mass : V = c.cells*142080 := p.stageCells.trans (wideCopyCells c)
  refine ⟨z,F,t,out,exec,user,?_,done,wideBandStreams (w := w) (B := B) (wideCopyFactor c) stage run x out effect⟩
  simp only [bill,← mass,Nat.add_mul,Nat.add_assoc] at paid ⊢
  exact paid

end IntegerMultBounds.MathlibTM2.M6.BitNode
