module

public import IntegerMultBounds.MathlibTM2.M6.BitWideStageControls

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)

/-- Install the archive on the stage's 273 header tapes. Only the first 86
tapes are additional setup workspace. -/
theorem placedWideStageControls {P U : Type} {Z L T Q : ℕ}
    (parent : Fin T ↪ Fin Z) (external : Fin 7 ↪ Fin Z)
    (separate : ∀ i j, external i ≠ parent j)
    (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T) (cut : Fin T)
    (count : Fin 9 ↪ Fin T) (tmp buf : Fin T) (source : Fin 12 → Fin T)
    (capacity : (fun {q : ℕ} (_ : Program 38 q prime) => q) (RecursiveRowsNodeHeaders.program 142080) ≤ Q) :
    let H := 80+((Z+273)+L)
    let suffix := Fin.natAddEmb 6 (m := H)
    let stage := (Fin.natAddEmb 80 (m := (Z+273)+L)).trans suffix
    let pad := (Fin.castAddEmb L (n := Z+273)).trans stage
    let place := (Fin.castAddEmb 273 (n := Z)).trans pad
    let archive := (archiveSetupPlacement 80 Z L).trans suffix
    ∀ body : P → Pr P (6+H) Q prime U, ∃ code rate, ∀ (c : CutoffNodeInput) u S,
      MoveControls c r fields cut count tmp buf (embStk (parent.trans place) S) →
      (∀ i, S.R (place (parent (source i))) = nodeSeedWords c i) →
      (∀ i, S.L (archive i) = [] ∧ S.R (archive i) = []) →
      (∀ i : Fin 6, S.R (i.castAdd H) = []) → (∀ i, S.R (place (external i)) = []) →
      ∃ z F t, Exec body code (mk u S) t (mk z F) ∧ z.user = u.user ∧ CleanupBound S F t (rate*c.cells) ∧
        (∀ i j, F.R (pad (borrowedHeaders Z i j)) =
          (Routines.hdr (helperAdjacentView (c.w+1) 1 (c.B*prime^(64*((c.w+1)*64))*c.stageFactor) i) j).map bitSymbol) ∧
        StagePhaseControls c r fields cut count tmp buf parent external (embStk place F) ∧
        F.L (place (external 4)) = S.L (place (external 4)) ∧
        (∀ k, (∀ i, external i ≠ k) → F.L (place k) = S.L (place k) ∧ F.R (place k) = S.R (place k)) ∧
        ∀ k : Fin L, F.L (stage (k.natAdd (Z+273))) = S.L (stage (k.natAdd (Z+273))) ∧
          F.R (stage (k.natAdd (Z+273))) = S.R (stage (k.natAdd (Z+273))) := by
  intro H suffix stage pad place archive body
  let outer := Fin.castAddEmb H (n := 6)
  have outerOff (i : Fin 6) (j : Fin H) : outer i ≠ suffix j := by
    intro eq
    have h := congrArg Fin.val eq
    change i.val = 6+j.val at h
    omega
  have ar i k : archive i ≠ place k := suffix.injective.ne ((archiveSetupPlacement_frame i).1 k)
  obtain ⟨code,rate,load⟩ := loadWideStageControls body archive outer (external.trans place)
    (parent.trans place) r fields cut count tmp buf (fun i => place (parent (source i)))
    (fun i => place.injective.ne (separate 6 _).symm) (fun i j => ar i _) capacity
    (fun i j => outerOff i _) (fun i j => (ar j _).symm) (fun i j => outerOff i _)
    (fun i j => ar i _) (fun i j => outerOff i _) (fun i j => place.injective.ne (separate i j))
  refine ⟨code,rate,?_⟩
  intro c u S controls words free clear empty
  obtain ⟨z,F,t,exec,user,paid,headers,left,ready,frame⟩ := load c u S controls words free clear empty
  refine ⟨z,F,t,exec,user,paid,?_,?_,left,?_,?_⟩
  · intro i j
    have atHeader : archive (borrowedHeaders 80 i j) = pad (borrowedHeaders Z i j) :=
      congrArg suffix (archiveSetupPlacement_header 80 Z L i j)
    rw [← atHeader]
    exact headers i j
  · exact ⟨ready.controls,ready.modulus,ready.spectator,ready.unit,ready.atom,ready.temp,ready.saved,ready.cutoff⟩
  · intro k off
    exact frame _ (fun i => ar i k) (fun i => outerOff i _) (fun i => place.injective.ne (off i))
  · intro k
    apply frame _ (fun i => suffix.injective.ne ((archiveSetupPlacement_frame i).2 k)) (fun i => outerOff i _)
    intro i eq
    have h := congrArg Fin.val eq
    change 6+(80+(external i).val) = 6+(80+((Z+273)+k.val)) at h
    have := (external i).isLt
    omega

/-- Run the stage immediately after setup. The worker consumes its archive,
control and scratch conditions on its own tapes, while the setup charge and
worker charge are both measured on the caller. -/
theorem runWithWideStageControls {P U : Type} {Z L T Q : ℕ}
    (parent : Fin T ↪ Fin Z) (external : Fin 7 ↪ Fin Z)
    (separate : ∀ i j, external i ≠ parent j)
    (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T) (cut : Fin T)
    (count : Fin 9 ↪ Fin T) (tmp buf : Fin T) (source : Fin 12 → Fin T)
    (capacity : (fun {q : ℕ} (_ : Program 38 q prime) => q) (RecursiveRowsNodeHeaders.program 142080) ≤ Q)
    (body : P → Pr P ((Z+273)+L) Q prime U) (worker : Pr P ((Z+273)+L) Q prime U) :
    let H := 80+((Z+273)+L)
    let suffix := Fin.natAddEmb 6 (m := H)
    let stage := (Fin.natAddEmb 80 (m := (Z+273)+L)).trans suffix
    let pad := Fin.castAddEmb L (n := Z+273)
    let core := (Fin.castAddEmb 273 (n := Z)).trans pad
    let place := core.trans stage
    let archive := (archiveSetupPlacement 80 Z L).trans suffix
    let host := fun f => embProg stage id (body f)
    ∃ code rate, ∀ (c : CutoffNodeInput) u S,
      MoveControls c r fields cut count tmp buf (embStk (parent.trans place) S) →
      (∀ i, S.R (place (parent (source i))) = nodeSeedWords c i) →
      (∀ i, S.L (archive i) = [] ∧ S.R (archive i) = []) →
      (∀ i : Fin 6, S.R (i.castAdd H) = []) → (∀ i, S.R (place (external i)) = []) →
      S.L (place (external 4)) = [] →
      (∀ i : Fin L, S.L (stage (i.natAdd (Z+273))) = [] ∧ S.R (stage (i.natAdd (Z+273))) = []) →
      ∀ (price : ℕ) (result : Stacks ((Z+273)+L) prime → Prop),
      (∀ v D, StagePhaseControls c r fields cut count tmp buf parent external (embStk core D) →
        (∀ i j, D.R (pad (borrowedHeaders Z i j)) =
          (Routines.hdr (helperAdjacentView (c.w+1) 1 (c.B*prime^(64*((c.w+1)*64))*c.stageFactor) i) j).map bitSymbol) →
        D.L (core (external 4)) = [] →
        (∀ i : Fin L, D.L (i.natAdd (Z+273)) = [] ∧ D.R (i.natAdd (Z+273)) = []) →
        (∀ k, (∀ i, external i ≠ k) → D.L (core k) = S.L (place k) ∧ D.R (core k) = S.R (place k)) →
        ∃ z F t, Exec body worker (mk v D) t (mk z F) ∧ z.user = v.user ∧ CleanupBound D F t price ∧ result F) →
      ∃ z F t, Exec host code (mk u S) t (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F t (rate*c.cells+price) ∧ result (embStk stage F) := by
  intro H suffix stage pad core place archive host
  obtain ⟨setup,rate,load⟩ := placedWideStageControls (L := L) parent external separate r fields cut count tmp buf source capacity host
  refine ⟨setup.seq (embProg stage id worker),rate,?_⟩
  intro c u S controls words vacant outer dims scratch leaf price result run
  obtain ⟨v,D,a,start,user,setupPaid,headers,ready,left,kept,free⟩ := load c u S controls words vacant outer dims
  obtain ⟨z,F,b,finish,same,paid,out⟩ := run (embDn stage v) (embStk stage D) ready headers (left.trans scratch)
    (fun i => ⟨(free i).1.trans (leaf i).1,(free i).2.trans (leaf i).2⟩) kept
  obtain ⟨q,G,placed,_,last,view,off⟩ := exec_emb (body' := host) (ι := id) stage.injective
    (fun _ => rfl) finish v rfl D rfl
  subst F
  exact ⟨q,G,a+b,start.seq placed,last.trans (same.trans user),setupPaid.seq (CleanupBound.place stage off paid),out⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
