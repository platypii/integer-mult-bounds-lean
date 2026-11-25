module

public import IntegerMultBounds.MathlibTM2.M6.BitInheritedOwnerCall

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

def ownerHeaderBank (N : ℕ) : Fin 28 ↪ Fin (29+(72+N)) :=
  (Fin.castAddEmb 1).trans (Fin.castAddEmb (72+N))

noncomputable def parentOwnerSeed (N : ℕ) (v : Descriptor) (cut : List (Fin (prime+4))) :
    Stacks (29+(72+N)) prime :=
  let inputs := parentHeaderSources.trans (ownerHeaderBank N)
  ⟨[],[],fun _ => [],Function.extend inputs (intervalSeedWords v cut)
    (fun j => if j.val = 16 then [blank] else [])⟩

/-- Each interval code starts from the same parent words. Its selected owner
tape can already contain the input, independently of every private tape. -/
theorem parentSeededOwner {Config P U : Type} {N Q : ℕ} (lo hi : ℕ)
    (ordered : lo ≤ hi) (fits : hi ≤ 64) (v : Config → Descriptor) (w : Config → ℕ)
    (width : ∀ c, (v c).width = 64*w c) (live : ∀ c, 0 < volume prime (v c))
    (cut : Config → List (Fin (prime+4))) (L : ℕ) (cutFits : ∀ c, (cut c).length ≤ L*volume prime (v c))
    (body : P → Pr P (72+N) Q prime U) (entry : P) (budget : Config → ℕ) :
    let lane := fun c => inheritedInterval (v c) (lo*w c) ((hi-lo)*w c) ((64-hi)*w c)
    let wide := fun c => {lane c with afterD := (lane c).afterD*142080}
    let bank := Fin.natAddEmb 29 (m := 72+N)
    let slot := bank ((24 : Fin 72).castAdd N)
    let host := fun p => embProg bank id (body p)
    (∀ c, IntervalWorkerExec body entry (lane c) 0 0 (budget c) (cut c)) →
    ∃ rate code, ∀ c (word : Fin (volume prime (wide c)) → ZMod 2) u S,
      S.L slot = [] → S.R slot = List.ofFn (fun k => SparseRoleCircuit.encode (word k)) →
      (∀ j, j ≠ slot → S.L j = (parentOwnerSeed N (v c) (cut c)).L j ∧
        S.R j = (parentOwnerSeed N (v c) (cut c)).R j) →
      ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (rate*volume prime (v c)+budget c) ∧ RecordPayload slot (fun _ => blank) 0
          (Shared50RecursiveNodeRows.transpose (one_dvd (wide c).rows) word) F := by
  intro lane wide bank slot host workers
  let r := ownerHeaderBank N
  let spare := (28 : Fin 29).castAdd (72+N)
  have apart (i j) : bank i ≠ r j := by
    intro h; have bad := congrArg Fin.val h; change 29+i.val = j.val at bad; omega
  have outside i : bank i ≠ spare := by
    intro h; have bad := congrArg Fin.val h; change 29+i.val = 28 at bad; omega
  have freeSpare j : spare ≠ r j := by
    intro h; have bad := congrArg Fin.val h; change 28 = j.val at bad; omega
  obtain ⟨rate,compile⟩ := inheritedOwnerCall lo hi ordered fits v w width live cut L cutFits body entry budget none workers
  obtain ⟨code,run⟩ := compile r bank spare apart outside freeSpare
  refine ⟨rate,code,?_⟩
  intro c word u S left right ready
  let inputs := parentHeaderSources.trans r
  let base := fun j : Fin (29+(72+N)) => if j.val = 16 then [blank (a := prime)] else []
  have member j := (ready (inputs j) (apart _ _).symm).2
  have headers j : S.R (inputs j) = intervalSeedWords (v c) (cut c) j :=
    (member j).trans (inputs.injective.extend_apply (intervalSeedWords (v c) (cut c)) base j)
  have rest j (ne : j ≠ slot) (miss : ∀ i, inputs i ≠ j) :
      S.L j = [] ∧ S.R j = (if j.val = 16 then [blank] else []) := by
    obtain ⟨l,h⟩ := ready j ne
    exact ⟨l,h.trans (Function.extend_apply' (intervalSeedWords (v c) (cut c)) base j (not_exists.mpr miss))⟩
  have unit := (rest (r 16) (apart _ _).symm (fun i =>
    r.injective.ne ((by decide : ∀ i, parentHeaderSources i ≠ 16) i))).2
  refine (run c word u S headers (by rw [unit]; rfl) ?_ ?_ ?_
    (recordPayload_of_encodedWord slot word S left right)).elim ?_
  · intro k ne miss
    have h := (rest (r k) (apart _ _).symm (fun i => r.injective.ne (miss i).symm)).2
    change S.R (r k) = (if k.val = 16 then _ else _) at h
    have hv : k.val ≠ 16 := fun eq => ne (Fin.ext eq)
    simpa only [hv,ite_false] using h
  · intro i ne
    have h := rest (bank i) (bank.injective.ne ne) (fun j => (apart i _).symm)
    simpa only [show (bank i).val ≠ 16 by change 29+i.val ≠ 16; omega,ite_false] using h
  · exact rest spare (outside _).symm (fun j => (freeSpare _).symm)
  · rintro z ⟨F,n,exec,user,paid,out,_⟩
    exact ⟨z,F,n,exec,user,paid,out⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
