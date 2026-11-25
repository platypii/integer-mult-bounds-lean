module

public import Mathlib.Data.Fin.Tuple.Embedding
public import IntegerMultBounds.MathlibTM2.M6.BitRoleCutoff
public import IntegerMultBounds.MathlibTM2.M6.BitInheritedAtomClock
public import IntegerMultBounds.MathlibTM2.M6.BitDistributedHeaderSeed
public import IntegerMultBounds.MathlibTM2.M6.BitParentSeededWindow

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host
open Shared50ModularControl (prime)
open RecursiveInterchangeLayout

private theorem trailingSeedWord (v : Descriptor) (cut : List (Fin (prime+4))) :
    intervalSeedWords v cut 6 = (M8.RevMachine.Routines.hdr v 5).map bitSymbol := rfl

private theorem keepDimension (v : Descriptor) (d : ℕ) (j : Fin 6) (keep : j.succ ≠ 6) :
    RecursiveDimensionBank.values {v with afterD := d} j = RecursiveDimensionBank.values v j := by
  unfold RecursiveDimensionBank.values
  iterate 5
    induction j using Fin.cases <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_succ]
    rename_i j
  have zero := Subsingleton.elim j (0 : Fin 1)
  subst j
  exact (keep rfl).elim

private theorem keepPrefix {α : Type} (x : α) (f g : Fin 6 → α)
    (same : ∀ j, j.succ ≠ 6 → f j = g j) (i : Fin 7) (keep : i ≠ 6) :
    Fin.cases (motive := fun _ => α) x f i = Fin.cases (motive := fun _ => α) x g i := by
  induction i using Fin.cases with
  | zero => rfl
  | succ j => exact same j keep

private theorem wideSeedWord (v : Descriptor) (cut : List (Fin (prime+4))) (i : Fin 7)
    (keep : i ≠ 6) : intervalSeedWords (wideLane v) cut i = intervalSeedWords v cut i := by
  unfold intervalSeedWords
  exact keepPrefix _ _ _ (fun j hj => congrArg
    (fun n => (FlatCoordinateSchedule.bits n).map (bitSymbol (a := prime))) (keepDimension v (v.afterD*142080) j hj)) i keep

/-- Supply the seven narrow parent words to the loader from the caller's wide
descriptor. The cutoff and first five dimensions stay on their original tapes. -/
theorem narrowWindowSources {P U : Type} {T Q : ℕ} (body : P → Pr P T Q prime U)
    (r : Fin 9 ↪ Fin T) (source : Fin 7 → Fin T) (last : r 0 = source 6)
    (apart : ∀ i, r 6 ≠ source i) :
    ∃ code, ∀ (v : Descriptor) (cut : List (Fin (prime+4))) u (S : Stacks T prime),
      0 < volume prime (wideLane v) →
      (∀ i, S.R (source i) = intervalSeedWords (wideLane v) cut i) →
      (∀ j, j ≠ 0 → S.R (r j) = []) →
      ∃ z F t, Exec body code (mk u S) t (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F t (72*volume prime (wideLane v)) ∧
        (∀ i, F.R (Function.update source 6 (r 6) i) = intervalSeedWords v cut i) ∧
        F = {S with R := Function.update S.R (r 6) (intervalSeedWords v cut 6)} := by
  refine ⟨quotientHeader r 142080,?_⟩
  intro v cut u S live words free
  obtain ⟨z,t,user,cost,run⟩ := narrowTrailingHeader_exec body r v u S (wideLane v) rfl live
    (by rw [last,← trailingSeedWord _ cut]; exact words 6) free
  rw [← trailingSeedWord v cut] at run
  have word : intervalSeedWords v cut 6 = binSyms v.afterD.size v.afterD :=
    (trailingSeedWord v cut).trans (Cover.Fallback.canonicalBits_symbols _)
  have length : (intervalSeedWords v cut 6).length ≤ volume prime (wideLane v) := by
    rw [word,length_binSyms]
    have fits : (wideLane v).afterD ≤ volume prime (wideLane v) := Nat.le_of_dvd live (dvd_mul_left _ _)
    change v.afterD*142080 ≤ _ at fits
    have digits : v.afterD.size ≤ v.afterD := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  refine ⟨z,_,t,run,user,?_,?_,rfl⟩
  · intro js nd
    have growth := prependedWordCharge S (r 6) (intervalSeedWords v cut 6) js nd
    simp only [free 6 (by decide),List.append_nil] at growth
    change t+tapeCharge cleanupWeight js _ ≤ tapeCharge cleanupWeight js S+_
    exact (Nat.add_le_add cost growth).trans (by omega)
  intro i
  by_cases hit : i = 6
  · subst i
    simp only [Function.update_self]
  · rw [Function.update_of_ne hit]
    change Function.update S.R (r 6) _ (source i) = _
    rw [Function.update_of_ne (apart i).symm]
    exact (words i).trans (wideSeedWord v cut i hit)

/-- The worker keeps its original bank. The eight temporary tapes retain only
the decoded trailing dimension when the seed is ready. -/
def wideWindowSeed {H : ℕ} (seed : Stacks H prime) (word : List (Fin (prime+4))) :
    Stacks (H+8) prime :=
  ⟨seed.inp,seed.out,Fin.addCases seed.L (fun _ => []),
    Fin.addCases seed.R (fun i => if i = 5 then word else [])⟩

theorem wideWindowLoader {Config : Type} {H : ℕ} (v : Config → Descriptor)
    (cut : Config → List (Fin (prime+4))) (seed : Config → Stacks H prime)
    (live : ∀ c, 0 < volume prime (v c))
    (load : LoadsPackedSeed (fun c => intervalSeedWords (v c) (cut c)) (fun c => volume prime (v c)) seed) :
    LoadsPackedSeed (fun c => intervalSeedWords (wideLane (v c)) (cut c))
      (fun c => volume prime (wideLane (v c)))
      (fun c => wideWindowSeed (seed c) (intervalSeedWords (v c) (cut c) 6)) := by
  obtain ⟨rate,load⟩ := load
  refine ⟨72+rate,?_⟩
  intro P U T Q body bank source disjoint
  let worker := (Fin.castAddEmb 8).trans bank
  let scratch := (Fin.natAddEmb H).trans bank
  let r : Fin 9 ↪ Fin T := Fin.Embedding.cons scratch (a := source 6)
    (by rintro ⟨i,hi⟩; exact disjoint _ _ hi)
  have output : r 6 = scratch 5 := rfl
  have apart (j : Fin H) (k : Fin 8) : worker j ≠ scratch k := by
    apply bank.injective.ne
    intro e
    have h := congrArg Fin.val e
    change j.val = H+k.val at h
    omega
  obtain ⟨decode,decoded⟩ := narrowWindowSources body r source rfl (fun i => disjoint _ _)
  obtain ⟨install,installed⟩ := load body worker (Function.update source 6 (r 6)) (by
    intro j i
    by_cases h : i = 6
    · subst i; simpa only [Function.update_self,output] using apart j 5
    · rw [Function.update_of_ne h]; exact disjoint _ _)
  refine ⟨decode.seq install,?_⟩
  intro c u S words empty
  have size : volume prime (wideLane (v c)) = volume prime (v c)*142080 := by
    simp only [volume,wideLane,Nat.mul_assoc]
  obtain ⟨a,D,n,first,au,bill,inputs,eq⟩ := decoded (v c) (cut c) u S
    (size ▸ Nat.mul_pos (live c) (by decide)) words (by
      intro j; induction j using Fin.cases with
      | zero => simp
      | succ k => exact fun _ => (empty (k.natAdd H)).2)
  subst D
  obtain ⟨z,F,m,second,za,cost,ready,frame⟩ := installed c a _ inputs (by
    intro j
    exact ⟨(empty _).1,(Function.update_of_ne (apart j 5) ..).trans (empty _).2⟩)
  refine ⟨z,F,_,first.seq second,za.trans au,?_,?_,?_⟩
  · intro js nd
    apply (bill.seq cost js nd).trans
    have le : volume prime (v c) ≤ volume prime (wideLane (v c)) := by rw [size]; omega
    dsimp only
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left rate le) _) _
  · intro i
    induction i using Fin.addCases with
    | left j =>
      simp only [wideWindowSeed,Fin.addCases_left]
      exact ready j
    | right k =>
      obtain ⟨l,h⟩ := frame (scratch k) (fun j => apart j k)
      simp only [wideWindowSeed,Fin.addCases_right]
      refine ⟨l.trans (empty _).1, h.trans ?_⟩
      by_cases eq : k = 5
      · subst k; simp [output]
      · simp only [output,Function.update_of_ne (scratch.injective.ne eq),ite_eq_right (fun h => (eq h).elim)]
        exact (empty _).2
  · intro j off
    obtain ⟨l,h⟩ := frame j (fun i => off _)
    exact ⟨l,h.trans (Function.update_of_ne (off _).symm ..)⟩

/-- Every private owner seed uses the same master words, even when its
executable interval and its recursive price differ. -/
theorem parentWindowLoader {Config Job : Type} {N H : ℕ}
    (origin : Fin H → Option (Σ _ : Job, Fin (29+(72+N))))
    (free : ∃ a b, a ≠ b ∧ origin a = none ∧ origin b = none)
    (v : Config → Descriptor) (cut : Config → List (Fin (prime+4))) (L : ℕ)
    (live : ∀ c, 0 < volume prime (v c)) (cutFits : ∀ c, (cut c).length ≤ L*volume prime (v c)) :
    LoadsPackedSeed (fun c => intervalSeedWords (v c) (cut c)) (fun c => volume prime (v c))
      (fun c => idleWindowSeed origin (fun _ => parentOwnerSeed N (v c) (cut c))) := by
  classical
  let src := parentHeaderSources.trans (ownerHeaderBank N)
  let label := Function.extend src (some : Fin 7 → Option (Fin 7)) (fun _ => none)
  let select j := (origin j).bind (fun p => label p.2)
  let unit (j : Fin (29+(72+N))) : List (Fin (prime+4)) := if j.val = 16 then [blank] else []
  let fixed j := (origin j).elim [] (fun p => unit p.2)
  have unitFree i : unit (src i) = [] := by
    change (if (parentHeaderSources i).val = 16 then _ else _) = []
    simp only [((by decide : ∀ i, (parentHeaderSources i).val ≠ 16) i),ite_false]
  have clean j i (h : select j = some i) : fixed j = [] := by
    cases eq : origin j with
    | none => simp [select,eq] at h
    | some p =>
      change (origin j).elim [] _ = []
      rw [eq]
      by_cases hit : ∃ k, src k = p.2
      · obtain ⟨k,hk⟩ := hit
        change unit p.2 = []
        exact hk ▸ unitFree k
      · simp [select,eq,label,Function.extend_apply' _ _ _ hit] at h
  obtain ⟨tmp,saved,ne,a,b⟩ := free
  have load := distributedHeaderSeed (fun c => intervalSeedWords (v c) (cut c)) _ live select fixed tmp saved ne
    (by simp [select,fixed,a]) (by simp [select,fixed,b]) clean (139+8*L) (fun c => by
      have bound := inheritedHeaderBill (v c) (live c) (cut c)
      have limit := Nat.mul_le_mul_left 8 (cutFits c)
      have pos := live c
      rw [Nat.add_mul,Nat.mul_assoc]
      omega)
  convert load using 2
  rename_i c
  apply congrArg₂ (fun l r => Stacks.mk [] [] l r)
  · funext j
    change (origin j).elim [] _ = []
    cases origin j <;> rfl
  · funext j
    cases eq : origin j with
    | none => simp [select,fixed,eq]
    | some p =>
      simp only [select,fixed,eq,Option.bind_some,Option.elim_some]
      change Function.extend src (intervalSeedWords (v c) (cut c)) unit p.2 =
        (label p.2).elim (unit p.2) _
      by_cases hit : ∃ k, src k = p.2
      · obtain ⟨k,hk⟩ := hit
        rw [← hk,src.injective.extend_apply]
        simp [label,src.injective.extend_apply]
      · simp [label,Function.extend_apply' _ _ _ hit]

open Certificates.PR589.Nine in
/-- The parent seed loader and window program share the same layout. -/
theorem loadedParentWindow {Config P U : Type} {N Q : ℕ} (i : Fin 9)
    (v : Config → Descriptor) (w : Config → ℕ) (width : ∀ c, (v c).width = 64*w c)
    (live : ∀ c, 0 < volume prime (v c)) (cut : Config → List (Fin (prime+4)))
    (L : ℕ) (cutFits : ∀ c, (cut c).length ≤ L*volume prime (v c))
    (body : P → Pr P (72+N) Q prime U) (entry : P) :
    let Job := (Fin 32 × Fin 5) × Fin 222
    ∀ budget : Config → Job → ℕ,
    (∀ c k, IntervalWorkerExec body entry (idleLane (v c) (w c) i k.2) 0 0 (budget c k) (cut c)) →
    ∃ (rate : ℕ) (H : ℕ) (host : (Σ _ : Job, P) → Pr (Σ _ : Job, P) H Q prime U)
      (code : Pr (Σ _ : Job, P) H Q prime U) (src dst : Fin (142081+2) ↪ Fin H)
      (seed : Config → Stacks H prime),
      LoadsPackedSeed (fun c => intervalSeedWords (wideLane (v c)) (cut c)) (fun c => volume prime (wideLane (v c))) seed ∧
      ∀ c, let parent := wideLane (v c)
        let V := volume prime parent
        PackedPieceHandoffWithCharge cleanupWeight V (fun x y => ∀ j,
          let addr := fun z => inheritedWindowAddress parent (w c) (width c) j (windowState (w c) z)
          readRoles addr y = (Piece.remainder i.val).run (readRoles addr x))
          host code src dst (seed c) ((idleCopies.map (budget c)).sum+rate*volume prime (v c)+1+(142081*(10*V+10)+1)) := by
  intro Job budget workers
  obtain ⟨rate,H,host,code,src,dst,origin,free,run⟩ :=
    parentSeededWindow i v w width live cut L cutFits body entry budget workers
  let bank := Fin.castAddEmb 8 (n := H)
  let seed c := idleWindowSeed origin (fun _ => parentOwnerSeed N (v c) (cut c))
  let prepared c := wideWindowSeed (seed c) (intervalSeedWords (v c) (cut c) 6)
  refine ⟨rate,H+8,fun f => embProg bank id (host f),embProg bank id code,src.trans bank,
    dst.trans bank,prepared,wideWindowLoader v cut seed live (parentWindowLoader origin free v cut L live cutFits),?_⟩
  intro c
  apply placeHandoffWithCharge bank id host _ (fun _ => rfl) src dst _ (fun _ => rfl)
    (seed c) (prepared c) _ (run c)
  intro j _
  simp only [prepared,wideWindowSeed,bank,Fin.castAddEmb_apply,Fin.addCases_left,and_self]


end IntegerMultBounds.MathlibTM2.M6.BitNode
