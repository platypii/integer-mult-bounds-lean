module

public import IntegerMultBounds.MathlibTM2.M6.BitDistributedHeaderSeed
public import IntegerMultBounds.MathlibTM2.M6.BitParentSeededWindow

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host
open Shared50ModularControl (prime)
open RecursiveInterchangeLayout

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
      LoadsPackedSeed (fun c => intervalSeedWords (v c) (cut c)) (fun c => volume prime (v c)) seed ∧
      ∀ c, let parent := wideLane (v c)
        let V := volume prime parent
        PackedPieceHandoffWithCharge cleanupWeight V (fun x y => ∀ j,
          let addr := fun z => inheritedWindowAddress parent (w c) (width c) j (windowState (w c) z)
          readRoles addr y = (Piece.remainder i.val).run (readRoles addr x))
          host code src dst (seed c) ((idleCopies.map (budget c)).sum+rate*volume prime (v c)+1+(142081*(10*V+10)+1)) := by
  intro Job budget workers
  obtain ⟨rate,H,host,code,src,dst,origin,free,run⟩ :=
    parentSeededWindow i v w width live cut L cutFits body entry budget workers
  exact ⟨rate,H,host,code,src,dst,_,parentWindowLoader origin free v cut L live cutFits,run⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
