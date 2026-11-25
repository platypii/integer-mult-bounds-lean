module

public import IntegerMultBounds.MathlibTM2.M6.BitParentSeededOwner
public import IntegerMultBounds.MathlibTM2.M6.BitInheritedWorkerWindow

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open RecursiveInterchangeLayout Certificates.PR589.Nine
open Shared50ModularControl (prime)

private theorem ownerRead {P U : Type} {T Q price V : ℕ} {body : P → Pr P T Q prime U}
    {code slot} (seed : Stacks T prime) (lane : Descriptor) (size : volume prime (wideLane lane) = V)
    (run : ∀ word u S, RecordPayload slot (fun _ => blank) 0 word S →
      (∀ j, j ≠ slot → S.L j = seed.L j ∧ S.R j = seed.R j) →
      ∃ z F n, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧ CleanupBound S F n price ∧
        RecordPayload slot (fun _ => blank) 0 (Shared50RecursiveNodeRows.transpose (one_dvd (wideLane lane).rows) word) F ∧
        ∀ j, j ≠ slot → F.L j = S.L j ∧ F.R j = S.R j) :
    ∀ (word : Fin V → ZMod 2) u S, S.L slot = [] →
      S.R slot = List.ofFn (fun k => SparseRoleCircuit.encode (word k)) →
      (∀ j, j ≠ slot → S.L j = seed.L j ∧ S.R j = seed.R j) →
      ∃ z F n y, Exec body code (mk u S) n (mk z F) ∧ CleanupBound S F n price ∧ z.user = u.user ∧
        RecordPayload slot (fun _ => blank) 0 y F ∧ ∀ a, y (a.cast size) =
          Shared50RecursiveNodeRows.transpose (one_dvd (wideLane lane).rows) (fun b => word (b.cast size)) a := by
  subst V
  intro word u S left right ready
  obtain ⟨z,F,n,exec,user,paid,out,_⟩ := run word u S (recordPayload_of_encodedWord slot word S left right) ready
  exact ⟨z,F,n,_,exec,paid,user,out,fun _ => rfl⟩

private theorem sumOwnerCosts {J : Type} (jobs : List J) (rate budget : J → ℕ) (V : ℕ) :
    (jobs.map (fun k => rate k*V+budget k)).sum = (jobs.map budget).sum+(jobs.map rate).sum*V := by
  induction jobs with
  | nil => simp
  | cons k jobs ih => simp only [List.map_cons,List.sum_cons,ih,Nat.add_mul]; omega

/-- A window executes all its owner calls from copies of the same parent
seed. Each recursive budget appears once in the schedule sum. -/
theorem parentSeededWindow {Config P U : Type} {N Q : ℕ} (i : Fin 9)
    (v : Config → Descriptor) (w : Config → ℕ) (width : ∀ c, (v c).width = 64*w c)
    (live : ∀ c, 0 < volume prime (v c)) (cut : Config → List (Fin (prime+4)))
    (L : ℕ) (cutFits : ∀ c, (cut c).length ≤ L*volume prime (v c))
    (body : P → Pr P (72+N) Q prime U) (entry : P) :
    let Job := (Fin 32 × Fin 5) × Fin 222
    ∀ budget : Config → Job → ℕ,
    (∀ c k, IntervalWorkerExec body entry (idleLane (v c) (w c) i k.2) 0 0 (budget c k) (cut c)) →
    ∃ (rate : ℕ) (H : ℕ) (host : (Σ _ : Job, P) → Pr (Σ _ : Job, P) H Q prime U)
      (code : Pr (Σ _ : Job, P) H Q prime U) (src dst : Fin (142081+2) ↪ Fin H)
      (origin : Fin H → Option (Σ _ : Job, Fin (29+(72+N)))),
      (∃ a b, a ≠ b ∧ origin a = none ∧ origin b = none) ∧
      ∀ c, let parent := wideLane (v c)
        let V := volume prime parent
        let seed := idleWindowSeed origin (fun _ => parentOwnerSeed N (v c) (cut c))
        PackedPieceHandoffWithCharge cleanupWeight V (fun x y => ∀ j,
          let addr := fun z => inheritedWindowAddress parent (w c) (width c) j (windowState (w c) z)
          readRoles addr y = (Piece.remainder i.val).run (readRoles addr x))
          host code src dst seed ((idleCopies.map (budget c)).sum+rate*volume prime (v c)+1+(142081*(10*V+10)+1)) := by
  intro Job budget workers
  classical
  let bank := Fin.natAddEmb 29 (m := 72+N)
  let slot := bank ((24 : Fin 72).castAdd N)
  let inner := fun p => embProg bank id (body p)
  have owner (k : Job) := parentSeededOwner ((idleInterval i k.2).1+1) ((idleInterval i k.2).2+1)
    (Nat.succ_le_succ (idleBounds i k.2).1) (Nat.succ_le_succ (idleBounds i k.2).2)
    v w width live cut L cutFits body entry (fun c => budget c k) .interval (fun c => workers c k)
  choose rate program run using owner
  obtain ⟨H,host,code,src,dst,origin,free,dispatch⟩ := uniformIdleWordHandoff i (fun _ _ => 0)
    (fun _ => 29+(72+N)) (fun _ => P) (fun _ => slot) (fun _ => inner) program
  refine ⟨(idleCopies.map rate).sum,H,host,code,src,dst,origin,free,?_⟩
  intro c parent V seed
  let child := fun k : Job => idleLane (v c) (w c) i k.2
  let size := fun k : Job => laneSize (v c) (w c) (width c) i k.2
  let reads := fun (k : Job) (x y : Fin V → ZMod 2) => ∀ a, y (a.cast (size k)) =
    Shared50RecursiveNodeRows.transpose (one_dvd (wideLane (child k)).rows) (fun b => x (b.cast (size k))) a
  rw [← sumOwnerCosts idleCopies rate (budget c) (volume prime (v c))]
  apply windowEffect (dispatch V reads _ _ (fun k => ownerRead _ (child k) (size k) (run k c)))
  intro x y acts
  exact inheritedWorkerWindow_read (v c) (w c) (width c) i x y acts.1 acts.2

end IntegerMultBounds.MathlibTM2.M6.BitNode
