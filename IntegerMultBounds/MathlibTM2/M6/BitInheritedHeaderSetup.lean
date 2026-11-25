module

public import IntegerMultBounds.MathlibTM2.M6.BitInheritedHeaderBank
public import IntegerMultBounds.MathlibTM2.M6.BitInheritedAtomClock

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Node Cover
open RecursiveInterchangeLayout M8.RevMachine
open Shared50ModularControl (prime)

def controlPorts : Fin 11 ↪ Fin 25 := ⟨![16,0,17,1,18,19,20,21,22,23,24],by decide⟩

inductive HeaderSelection where
  | interval
  | digits (ij : Fin 64 × Fin 64)
  | rank (r : Fin 65)

noncomputable def headerView (v : Descriptor) (lo hi w : ℕ) : HeaderSelection → Descriptor
  | .interval => inheritedInterval v (lo*w) ((hi-lo)*w) ((64-hi)*w)
  | .digits (i,j) => {(RecursiveInterchangeLayout.child (prime^w) 1 1 v i j) with width := w}
  | .rank r => {(Fallback.rankDescriptor (prime^w) r (64-r.val) v) with width := r.val*w}

noncomputable def inheritedHeaderProgram {P U : Type} {T Q : ℕ} (r : Fin 25 ↪ Fin T)
    (lo hi : ℕ) (selection : HeaderSelection := .interval) : Pr P T Q prime U :=
  let controls := controlPorts.trans r
  let fields := (Fin.castAddEmb 9 (n := 16)).trans r
  let power := unaryModulusWord ((Fin.castAddEmb 1).trans controls)
  let setup := (inheritedAtomClock (atomClockPorts.trans controls)).seq (power.seq (uclear (controls 2)))
  let programs := match selection with
    | .interval => inheritedFieldPrograms fields lo hi
    | .digits (i,j) => viewFieldPrograms fields 1 ![i.val,63-i.val+j.val,63-j.val]
    | .rank r => viewFieldPrograms fields r.val ![0,(64-r.val)+(64-r.val),0]
  setup.seq (LabelTraversal.sequence programs (List.finRange 4))

/-- Prepare the interval-specific headers from the parent width and its three
spectator dimensions. All four writes share one atom clock and one modulus. -/
theorem prepareInheritedHeaders {P U : Type} {T Q : ℕ} (body : P → Pr P T Q prime U)
    (r : Fin 25 ↪ Fin T) (v : Descriptor) (lo hi w : ℕ) (width : v.width = 64*w)
    (ordered : lo ≤ hi) (fits : hi ≤ 64) (positive : 0 < volume prime v) (selection : HeaderSelection := .interval) :
    let controls := controlPorts.trans r
    let fields := (Fin.castAddEmb 9 (n := 16)).trans r
    let child := headerView v lo hi w selection
    ∀ (u : HS T Q prime U) (S : Stacks T prime),
    (S.R (controls 0)).length = 1 → S.R (controls 10) = (Routines.hdr v 3).map bitSymbol →
    (∀ j, S.R (fields (parentDimPort j)) = (Routines.hdr v (dimensionField j)).map bitSymbol) →
    (∀ j : Fin 11, 1 ≤ j.val → j.val ≤ 9 → S.R (controls j) = []) →
    (∀ k : Fin 16, 5 ≤ k.val → S.R (fields k) = []) →
    ∃ z D n, z.user = u.user ∧ n ≤ 4000093*volume prime v ∧
      Exec body (inheritedHeaderProgram r lo hi selection)
        (mk u S) n (mk z D) ∧ D.L = S.L ∧
      (∀ j, D.R (fields (changedPorts j)) = (Routines.hdr child (Fin.cases 3 dimensionField j)).map bitSymbol) ∧
      ∀ k, k ≠ fields 0 → k ≠ fields 1 → (∀ j, k ≠ fields (changedPorts j)) → D.R k = S.R k := by
  intro controls fields child u S one input parent free scratch
  obtain ⟨a,n,user,price,run⟩ := inheritedAtomControls_exec body controls v w width u S one input free
  let B := {S with R := Function.update (Function.update S.R (fields 0) (List.replicate w tick)) (fields 1) (binSyms (prime^w).size (prime^w))}
  have keep k (h : k ≠ fields 0) (g : k ≠ fields 1) : B.R k = S.R k := by simp [B,h,g]
  have ready (k : Fin 16) (h : 2 ≤ k.val) : B.R (fields k) = S.R (fields k) :=
    keep _ (fields.injective.ne (by intro eq; subst k; contradiction)) (fields.injective.ne (by intro eq; subst k; contradiction))
  have atom : (B.R (fields 0)).length = w := by simp [B]
  have modulus : B.R (fields 1) = binSyms (prime^w).size (prime^w) := by simp [B]
  have inputs j := (ready _ ((by decide : ∀ j, 2 ≤ (parentDimPort j).val) j)).trans (parent j)
  have spare (k : Fin 16) (h : 9 ≤ k.val) := (ready k (by omega)).trans (scratch k (by omega))
  have fresh j := (ready _ ((by decide : ∀ j, 2 ≤ (changedPorts j).val) j)).trans
      (scratch _ ((by decide : ∀ j, 5 ≤ (changedPorts j).val) j))
  have bound := price.trans (inheritedAtomControls_cost v w width positive)
  cases selection with
  | interval =>
    obtain ⟨z,D,m,last,cost,write,left,done,frame⟩ := inheritedFieldBank_exec body fields v lo hi w
      width ordered fits positive a B atom modulus inputs spare fresh
    exact ⟨z,D,n+m,last.trans user,by omega,run.seq write,left,done,
      fun k h g outside => (frame k outside).trans (keep k h g)⟩
  | digits ij =>
    obtain ⟨z,D,m,last,cost,write,left,done,frame⟩ := digitPairFieldBank_exec body fields v ij.1 ij.2 w
      width positive a B atom modulus inputs spare fresh
    exact ⟨z,D,n+m,last.trans user,by omega,run.seq write,left,done,
      fun k h g outside => (frame k outside).trans (keep k h g)⟩
  | rank rnk =>
    obtain ⟨z,D,m,last,cost,write,left,done,frame⟩ := rankFieldBank_exec body fields v rnk w
      width positive a B atom modulus inputs spare fresh
    exact ⟨z,D,n+m,last.trans user,by omega,run.seq write,left,done,
      fun k h g outside => (frame k outside).trans (keep k h g)⟩

def headerScratch : Fin 6 ↪ Fin 28 := ⟨![0,1,5,6,7,8],by decide⟩

def parentHeaderSources : Fin 7 ↪ Fin 28 := ⟨![25,26,27,2,24,3,4],by decide⟩
def childHeaderSources : Fin 7 ↪ Fin 28 := ⟨![25,26,27,6,5,7,8],by decide⟩

private theorem childSourceWords {α : Type} (initial final : Fin 28 → α) (before after : Fin 6 → α) (cut : α)
    (sources : ∀ j, initial (parentHeaderSources j) = Fin.cases cut before j)
    (same : ∀ i : Fin 2, before (i.castAdd 4) = after (i.castAdd 4))
    (keep : ∀ k : Fin 28, 25 ≤ k.val → final k = initial k)
    (done : ∀ j, final (((changedPorts j).castAdd 9).castAdd 3) = after (Fin.cases 3 dimensionField j)) :
    ∀ j, final (childHeaderSources j) = Fin.cases cut after j := by
  intro j
  fin_cases j
  · exact (keep 25 (by decide)).trans (sources 0)
  · exact (keep 26 (by decide)).trans ((sources 1).trans (same 0))
  · exact (keep 27 (by decide)).trans ((sources 2).trans (same 1))
  · exact done 1
  · exact done 0
  · exact done 2
  · exact done 3

/-- Route the cutoff and the first two descriptor fields through unchanged.
The remaining four loader inputs come from the generated dimension bank. -/
theorem inheritedHeaderSources_exec {P U : Type} {T Q : ℕ} (body : P → Pr P T Q prime U)
    (r : Fin 28 ↪ Fin T) (lo hi : ℕ) (ordered : lo ≤ hi) (fits : hi ≤ 64) (selection : HeaderSelection := .interval) :
    ∃ code, ∀ (v : Descriptor) (w : ℕ) (_ : v.width = 64*w) (_ : 0 < volume prime v)
      (cut : List (Fin (prime+4))) (u : HS T Q prime U) (S : Stacks T prime),
    let child := headerView v lo hi w selection
    (∀ j, S.R (r (parentHeaderSources j)) = Fin.cases cut (fun i => (Routines.hdr v i).map bitSymbol) j) →
    (S.R (r 16)).length = 1 →
    (∀ k : Fin 28, k ≠ 16 → (∀ j, k ≠ parentHeaderSources j) → S.R (r k) = []) →
    ∃ z D n, z.user = u.user ∧ n ≤ 4000093*volume prime v ∧ Exec body code (mk u S) n (mk z D) ∧
      D.L = S.L ∧ (∀ j, D.R (r (childHeaderSources j)) =
        Fin.cases cut (fun i => (Routines.hdr child i).map bitSymbol) j) ∧
      ∀ k, (∀ j, k ≠ r (headerScratch j)) → D.R k = S.R k := by
  let bank := (Fin.castAddEmb 3 (n := 25)).trans r
  refine ⟨inheritedHeaderProgram bank lo hi selection,?_⟩
  intro v w width positive cut u S child sources unit empty
  obtain ⟨z,D,n,user,paid,run,left,done,off⟩ := prepareInheritedHeaders body bank v lo hi w width ordered fits positive selection
    u S unit (sources 4) (fun j => by fin_cases j; exact sources 3; exact sources 5; exact sources 6)
    (fun j lo hi => empty _ (((by decide +kernel : ∀ j : Fin 11, 1 ≤ j.val → j.val ≤ 9 →
      (controlPorts j).castAdd 3 ≠ 16 ∧ ∀ k, (controlPorts j).castAdd 3 ≠ parentHeaderSources k) j lo hi).1)
      (((by decide +kernel : ∀ j : Fin 11, 1 ≤ j.val → j.val ≤ 9 → ∀ k, (controlPorts j).castAdd 3 ≠ parentHeaderSources k) j lo hi)))
    (fun j h => empty _ (((by decide +kernel : ∀ j : Fin 16, 5 ≤ j.val → (j.castAdd 9).castAdd 3 ≠ 16) j h))
      ((by decide +kernel : ∀ j : Fin 16, 5 ≤ j.val → ∀ k, (j.castAdd 9).castAdd 3 ≠ parentHeaderSources k) j h))
  have keep (j : Fin 28) (a : j ≠ 0) (b : j ≠ 1)
      (c : ∀ k, j ≠ ((changedPorts k).castAdd 9).castAdd 3) :=
    off (r j) (r.injective.ne a) (r.injective.ne b) (fun k => r.injective.ne (c k))
  refine ⟨z,D,n,user,paid,run,left,?_,fun k h => off k (h 0) (h 1) (fun j => by fin_cases j <;> first | exact h 2 | exact h 3 | exact h 4 | exact h 5)⟩
  apply childSourceWords (fun k => S.R (r k)) (fun k => D.R (r k)) _ (fun i => (Routines.hdr child i).map bitSymbol) cut sources _ _ done
  · intro i
    apply congrArg (fun n => (FlatCoordinateSchedule.bits n).map (bitSymbol (a := prime)))
    cases selection <;> fin_cases i <;> simp [child,headerView,inheritedInterval,Fallback.rankDescriptor,
      RecursiveInterchangeLayout.child,RecursiveDimensionBank.values]
  · intro k hi
    exact keep k (by intro eq; subst k; contradiction) (by intro eq; subst k; contradiction)
      ((by decide +kernel : ∀ k : Fin 28, 25 ≤ k.val → ∀ j, k ≠ ((changedPorts j).castAdd 9).castAdd 3) k hi)

end IntegerMultBounds.MathlibTM2.M6.BitNode
