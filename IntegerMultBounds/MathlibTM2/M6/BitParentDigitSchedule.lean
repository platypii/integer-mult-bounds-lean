module

public import IntegerMultBounds.MathlibTM2.M6.BitParentSeededOwner

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

private theorem recordPayload_cast {T m n : ℕ} (size : m = n) (slot : Fin T)
    (x : Fin n → ZMod 2) (S : Stacks T prime) :
    RecordPayload slot (fun _ => blank) 0 (fun i => x (i.cast size)) S ↔
      RecordPayload slot (fun _ => blank) 0 x S := by
  subst n; rfl

private theorem recordPayload_reindex {T m n : ℕ} (size : m = n) (slot : Fin T)
    (y : Fin m → ZMod 2) (S : Stacks T prime) (out : RecordPayload slot (fun _ => blank) 0 y S) :
    RecordPayload slot (fun _ => blank) 0 (fun j => y (j.cast size.symm)) S := by
  subst n; exact out

theorem wideDigitVolume (v : Descriptor) (w : ℕ) (width : v.width = 64*w) (ij : Fin 64 × Fin 64)
    (copies : ℕ) :
    let wide := fun d : Descriptor => {d with afterD := d.afterD*copies}
    volume prime (wide (headerView v 0 0 w (.digits ij))) = volume prime (wide v) := by
  intro wide
  dsimp only [wide]
  rw [← digitPairView_widen v 0 0 w copies ij]
  exact digitPairView_volume (wide v) 0 0 w width ij

/-- Run a list of digit exchanges on one owner. Each recursive price enters
once, and the restored parent headers serve the entire list. -/
theorem parentDigitSchedule {Config P U : Type} {N Q : ℕ}
    (v : Config → Descriptor) (w : Config → ℕ) (width : ∀ c, (v c).width = 64*w c)
    (live : ∀ c, 0 < volume prime (v c)) (cut : Config → List (Fin (prime+4)))
    (L : ℕ) (cutFits : ∀ c, (cut c).length ≤ L*volume prime (v c))
    (body : P → Pr P (72+N) Q prime U) (entry : P) (ops : List (Fin 64 × Fin 64))
    (budget : Config → (Fin 64 × Fin 64) → ℕ) :
    let lane := fun c ij => headerView (v c) 0 0 (w c) (.digits ij)
    let wide := fun d : Descriptor => {d with afterD := d.afterD*142080}
    let V := fun c => volume prime (wide (v c))
    let bank := Fin.natAddEmb 29 (m := 72+N)
    let slot := bank ((24 : Fin 72).castAdd N)
    let host := fun p => embProg bank id (body p)
    let size : ∀ c ij, volume prime (wide (lane c ij)) = V c :=
      fun c ij => wideDigitVolume (v c) (w c) (width c) ij 142080
    let act := fun c (x : Fin (V c) → ZMod 2) ij (j : Fin (V c)) =>
      Shared50RecursiveNodeRows.transpose (one_dvd (wide (lane c ij)).rows)
        (fun k => x (k.cast (size c ij))) (j.cast (size c ij).symm)
    (∀ ij ∈ ops, ∀ c, IntervalWorkerExec body entry (lane c ij) 0 0 (budget c ij) (cut c)) →
    ∃ rate code, ∀ c x u S, RecordPayload slot (fun _ => blank) 0 x S →
      (∀ j, j ≠ slot → S.L j = (parentOwnerSeed N (v c) (cut c)).L j ∧
        S.R j = (parentOwnerSeed N (v c) (cut c)).R j) →
      ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (rate*volume prime (v c)+(ops.map (budget c)).sum+1) ∧
        RecordPayload slot (fun _ => blank) 0 (ops.foldl (act c) x) F ∧
        ∀ j, j ≠ slot → F.L j = S.L j ∧ F.R j = S.R j := by
  intro lane wide V bank slot host size act
  induction ops with
  | nil =>
    intro _
    refine ⟨0,.act .done,?_⟩
    intro c x u S stored _
    refine ⟨u,S,1,Exec.act _ _,rfl,?_,stored,fun _ _ => ⟨rfl,rfl⟩⟩
    intro js _; simp [Nat.add_comm]
  | cons ij ops ih =>
    intro workers
    obtain ⟨rate,code,run⟩ := parentSeededOwner 0 0 le_rfl (Nat.zero_le _) v w width live cut L cutFits body entry
      (fun c => budget c ij) (.digits ij) (workers ij List.mem_cons_self)
    obtain ⟨tailRate,tail,rest⟩ := ih (fun k hk => workers k (List.mem_cons_of_mem _ hk))
    refine ⟨rate+tailRate,code.seq tail,?_⟩
    intro c x u S stored ready
    obtain ⟨a,D,n,exec,user,paid,out,frame⟩ := run c _ u S ((recordPayload_cast (size c ij) slot x S).mpr stored) ready
    have next : RecordPayload slot (fun _ => blank) 0 (act c x ij) D :=
      recordPayload_reindex (size c ij) slot _ D out
    obtain ⟨z,F,m,last,same,cost,result,keep⟩ := rest c _ a D next (fun j h =>
      ⟨(frame j h).1.trans (ready j h).1,(frame j h).2.trans (ready j h).2⟩)
    refine ⟨z,F,_,exec.seq last,same.trans user,?_,result,fun j h =>
      ⟨(keep j h).1.trans (frame j h).1,(keep j h).2.trans (frame j h).2⟩⟩
    have price : rate*volume prime (v c)+budget c ij+
        (tailRate*volume prime (v c)+(ops.map (budget c)).sum+1) =
        (rate+tailRate)*volume prime (v c)+((ij::ops).map (budget c)).sum+1 := by
      simp only [Nat.add_mul,List.map_cons,List.sum_cons]; omega
    exact price ▸ paid.seq cost

end IntegerMultBounds.MathlibTM2.M6.BitNode
