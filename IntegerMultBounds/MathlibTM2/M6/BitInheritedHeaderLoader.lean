module

public import IntegerMultBounds.MathlibTM2.M6.BitInheritedWorkerSeed

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)
open RecursiveInterchangeLayout

theorem inheritedHeaderBill (v : Descriptor) (positive : 0 < volume prime v)
    (cut : List (Fin (prime+4))) :
    seedLoadBill (intervalSeedWords v cut) ≤ 133*volume prime v+8*cut.length+6 := by
  have descriptor := descriptorSeedBill v positive
  unfold seedLoadBill at descriptor ⊢
  dsimp only at descriptor
  rw [Fin.sum_univ_succ]
  simp only [intervalSeedWords,Fin.cases_zero,Fin.cases_succ]
  omega

/-- Write the live child headers over the fixed dispatch controls and pay
for both the copies and their eventual cleanup. -/
theorem inheritedWorkerLoader {Config : Type} (N : ℕ) (lane : Config → Descriptor)
    (cut : Config → List (Fin (prime+4))) (V : Config → ℕ) (positive : ∀ c, 0 < V c)
    (rate : ℕ) (bill : ∀ c, seedLoadBill (intervalSeedWords (lane c) (cut c)) ≤ rate*V c) :
    LoadsPackedSeed (fun c => intervalSeedWords (lane c) (cut c)) V
      (fun c => inheritedWorkerSeed N (lane c) (cut c)) := by
  let bank := Fin.castAddEmb N (n := 72)
  let slots := inheritedHeaderPort.trans bank
  let words c := intervalSeedWords (lane c) (cut c)
  let base : Stacks (72+N) prime := ⟨[],[],fun _ => [],fun j =>
    if j.val = 2 ∨ j.val = 28 then binSyms 1 1 else if j.val = 53 then binSyms 0 0 else []⟩
  let seed c := inheritedWorkerSeed N (lane c) (cut c)
  have header c i : (seed c).R (slots i) = words c i :=
    slots.injective.extend_apply (words c) base.R i
  obtain ⟨fixed,install⟩ := LoadsPackedSeed.fixed words V positive base
  refine ⟨fixed+rate,?_⟩
  intro P U T Q body place source apart
  obtain ⟨init,initRun⟩ := install body place source apart
  let tmp := bank 59
  let saved := bank 60
  have clean (i : Fin 7) : base.R (slots i) = [] := by
    change (if (inheritedHeaderPort i).val = 2 ∨ (inheritedHeaderPort i).val = 28
      then binSyms 1 1 else if (inheritedHeaderPort i).val = 53 then binSyms 0 0 else []) = []
    fin_cases i <;> rfl
  obtain ⟨copy,run⟩ := installChildSeed body place slots source (place tmp) (place saved)
    (fun i j => apart _ _) (fun i => by
      have a : slots i ≠ tmp := bank.injective.ne ((by decide : ∀ i, inheritedHeaderPort i ≠ 59) i)
      have b : slots i ≠ saved := bank.injective.ne ((by decide : ∀ i, inheritedHeaderPort i ≠ 60) i)
      have d : tmp ≠ saved := bank.injective.ne (by decide)
      simp [List.nodup_cons,(apart _ _).symm,place.injective.ne a,place.injective.ne b,place.injective.ne d])
  refine ⟨init.seq copy,?_⟩
  intro c u S inputs empty
  obtain ⟨v,D,n,ran,user,paid,set,off⟩ := initRun c u S inputs empty
  obtain ⟨z,R,m,exec,same,cost,loaded,frame⟩ := run (seed c) v D
    (fun i => (off _ (fun j => apart j i)).2.trans ((inputs i).trans (header c i).symm))
    (fun i => (set _).2.trans (clean i)) (by exact (set tmp).2) (by exact (set saved).2)
  refine ⟨z,_,_,ran.seq exec,same.trans user,?_,?_,?_⟩
  · intro js nd
    have a := paid js nd
    have b := cost js nd
    simp only [header] at b
    change n+tapeCharge cleanupWeight js D ≤ tapeCharge cleanupWeight js S+fixed*V c at a
    change n+m+tapeCharge cleanupWeight js {D with R := R} ≤ tapeCharge cleanupWeight js S+(fixed+rate)*V c
    change m+_ ≤ _+seedLoadBill (words c) at b
    have bound := bill c
    change seedLoadBill (words c) ≤ rate*V c at bound
    rw [Nat.add_mul]
    omega
  · intro j
    refine ⟨(set j).1,loaded j (fun outside => ?_)⟩
    exact (set j).2.trans (Function.extend_apply' (words c) base.R j (by
      rintro ⟨i,rfl⟩; exact outside i rfl)).symm
  · intro j outside
    exact ⟨(off j outside).1,(frame j (fun i => outside _)).trans (off j outside).2⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
