module

public import IntegerMultBounds.MathlibTM2.M6.BitInheritedWorkerSeed
public import IntegerMultBounds.MathlibTM2.M6.BitInheritedWindowRead
public import IntegerMultBounds.MathlibTM2.M6.BitIdleChartHandoff

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open RecursiveInterchangeLayout Certificates.PR589.Nine
open Shared50ModularControl (prime)

def wideLane (v : Descriptor) : Descriptor := {v with afterD := v.afterD*142080}
noncomputable def idleLane (v : Descriptor) (w : ℕ) (i : Fin 9) (k : Fin 222) :=
  let e := idleInterval i k
  inheritedInterval v ((e.1+1)*w) (((e.2+1)-(e.1+1))*w) ((64-(e.2+1))*w)

theorem laneSize (v : Descriptor) (w : ℕ) (width : v.width = 64*w) (i k) :
    volume prime (wideLane (idleLane v w i k)) = volume prime (wideLane v) := by
  unfold idleLane wideLane
  rw [← inheritedInterval_trailingRows]
  apply inheritedInterval_volume
  obtain ⟨a,b⟩ := idleBounds i k
  change v.width = _
  rw [← Nat.add_mul,← Nat.add_mul,width]
  congr 1
  omega

private theorem childReadAtVolume {P U : Type} {N Q price V : ℕ} (lane : Descriptor)
    (size : volume prime (wideLane lane) = V) (cut : List (Fin (prime+4)))
    (body : P → Pr P (72+N) Q prime U) (entry : P) (run : IntervalWorkerExec body entry lane 0 0 price cut) :
    let slot := (24 : Fin 72).castAdd N
    let seed := inheritedWorkerSeed N lane cut
    ∀ (word : Fin V → ZMod 2) u D, D.L slot = [] →
      D.R slot = List.ofFn (fun k => SparseRoleCircuit.encode (word k)) →
      (∀ k, k ≠ slot → D.L k = seed.L k ∧ D.R k = seed.R k) →
      ∃ z F n y, Exec body (body entry) (mk u D) n (mk z F) ∧
        (∀ js : List _, js.Nodup → n+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js D+price) ∧
        z.user = u.user ∧ RecordPayload slot (fun _ => blank) 0 y F ∧
        ∀ a, y (a.cast size) = Shared50RecursiveNodeRows.transpose (one_dvd (wideLane lane).rows)
          (fun b => word (b.cast size)) a := by
  subst V
  intro slot seed word u D left right ready
  obtain ⟨z,F,n,exec,paid,user,out⟩ := seededInheritedWorker body entry lane cut run word u D
    (recordPayload_of_encodedWord slot word D left right) ready
  exact ⟨z,F,n,_,exec,paid,user,out,fun _ => rfl⟩

theorem windowEffect {A U : Type} {T Q V price : ℕ}
    {body : A → Pr A T Q prime U} {code src dst seed} {reads result}
    (run : PackedPieceHandoffWithReserve cleanupWeight (fun _ _ => 0) V reads body code src dst seed price)
    (interpret : ∀ x y, reads x y → result x y) :
    PackedPieceHandoffWithCharge cleanupWeight V result body code src dst seed price := by
  intro x u S stored fresh
  obtain ⟨z,F,n,y,exec,paid,user,out,acts⟩ := run x u S stored fresh
  exact ⟨z,F,n,y,exec,paid,user,out,interpret x y acts⟩

/-- Execute the nine possible remainder windows on the inherited tape bank.
Each scheduled interval contributes its own recursive price once. -/
theorem inheritedWorkerWindow {P U : Type} {N Q : ℕ} (i : Fin 9)
    (body : P → Pr P (72+N) Q prime U) (entry : P) :
    let Job := (Fin 32 × Fin 5) × Fin 222
    ∃ (H : ℕ) (host : (Σ _ : Job, P) → Pr (Σ _ : Job, P) H Q prime U)
      (code : Pr (Σ _ : Job, P) H Q prime U) (src dst : Fin (142081+2) ↪ Fin H)
      (origin : Fin H → Option (Σ _ : Job, Fin (72+N))),
      (∃ a b, a ≠ b ∧ origin a = none ∧ origin b = none) ∧
      ∀ (v : Descriptor) (w : ℕ) (width : v.width = 64*w) (cut : List (Fin (prime+4)))
        (budget : Job → ℕ),
      (∀ k : Job, IntervalWorkerExec body entry (idleLane v w i k.2) 0 0
        (budget k) cut) →
      let parent := wideLane v
      let V := volume prime parent
      let seed := idleWindowSeed origin (fun k => inheritedWorkerSeed N (idleLane v w i k.2) cut)
      PackedPieceHandoffWithCharge cleanupWeight V (fun x y => ∀ j,
        let addr := fun z => inheritedWindowAddress parent w width j (windowState w z)
        readRoles addr y = (Piece.remainder i.val).run (readRoles addr x))
        host code src dst seed ((idleCopies.map budget).sum+1+(142081*(10*V+10)+1)) := by
  intro Job
  obtain ⟨H,host,code,src,dst,origin,free,dispatch⟩ := uniformIdleWordHandoff i (fun _ _ => 0)
    (fun _ => 72+N) (fun _ => P) (fun _ => (24 : Fin 72).castAdd N) (fun _ => body) (fun _ => body entry)
  refine ⟨H,host,code,src,dst,origin,free,?_⟩
  intro v w width cut budget children parent V seed
  let effect := fun (k : Job) (a b : Fin V → ZMod 2) =>
    ∀ j, b (j.cast (laneSize v w width i k.2)) = Shared50RecursiveNodeRows.transpose
      (one_dvd (wideLane (idleLane v w i k.2)).rows) (fun l => a (l.cast (laneSize v w width i k.2))) j
  apply windowEffect (dispatch V effect _ budget
    (fun k => childReadAtVolume _ (laneSize v w width i k.2) cut body entry (children k)))
  intro x y acts
  exact inheritedWorkerWindow_read v w width i x y acts.1 acts.2

end IntegerMultBounds.MathlibTM2.M6.BitNode
