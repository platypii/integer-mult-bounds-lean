module

public import IntegerMultBounds.MathlibTM2.M6.BitParentDigitSchedule
public import IntegerMultBounds.MathlibTM2.M6.BitDigitPackSchedule
public import IntegerMultBounds.MathlibTM2.M6.BitDescriptorRowLeaf

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open RecursiveInterchangeLayout
open Shared50ModularControl (prime)

/-- The selected rank's packing pass runs on one seeded owner. All atoms use
the same descriptor-driven leaf program, priced at the atom width. -/
theorem parentDigitPacking [M8.Machine.Net] {Config U : Type} {Q : ℕ}
    (capacity : columnCapacity ≤ Q) (mergeCap : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (v : Config → Descriptor) (w : Config → ℕ) (width : ∀ c, (v c).width = 64*w c)
    (live : ∀ c, 0 < volume prime (v c)) (pos : ∀ c, 0 < w c)
    (cut : Config → List (Fin (prime+4))) (L : ℕ) (fits : ∀ c, (cut c).length ≤ L*volume prime (v c)) :
    ∃ (C : ℝ) (localRate N : ℕ) (table : Option (Empty ⊕ Empty) → Pr (Option (Empty ⊕ Empty)) (72+N) Q prime U),
    0 ≤ C ∧ ∀ (r : Fin 65) (unpack : Bool),
    let route := (goodChildPackSchedule r.val (64-r.val)).flatMap adjacentDigitPairs
    let ops := if unpack then route.reverse else route
    let lane := fun c ij => headerView (v c) 0 0 (w c) (some ij)
    let wide := fun d : Descriptor => {d with afterD := d.afterD*142080}
    let V := fun c => volume prime (wide (v c))
    let bank := Fin.natAddEmb 29 (m := 72+N)
    let slot := bank ((24 : Fin 72).castAdd N)
    let host := fun p => embProg bank id (table p)
    let act := fun c (x : Fin (V c) → ZMod 2) ij (j : Fin (V c)) =>
      let size := wideDigitVolume (v c) (w c) (width c) ij 142080
      Shared50RecursiveNodeRows.transpose (one_dvd (wide (lane c ij)).rows) (fun k => x (k.cast size)) (j.cast size.symm)
    ∃ rate code, ∀ c x u S, RecordPayload slot (fun _ => blank) 0 x S →
      (∀ j, j ≠ slot → S.L j = (parentOwnerSeed N (v c) (cut c)).L j ∧
        S.R j = (parentOwnerSeed N (v c) (cut c)).R j) →
      let cells := volume prime (v c)
      let atomCost := ⌊(C*(w c : ℝ)^M8.Machine.BudgetBound.tau)*(cells*142080 : ℕ)⌋₊
      ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (rate*cells+ops.length*(atomCost+localRate*cells+16*(cut c).length)+1) ∧
        RecordPayload slot (fun _ => blank) 0 (ops.foldl (act c) x) F ∧
        ∀ j, j ≠ slot → F.L j = S.L j ∧ F.R j = S.R j := by
  obtain ⟨C,localRate,N,table,nonneg,leaf⟩ := descriptorIntervalLeaf (U := U) capacity mergeCap
  refine ⟨C,localRate,N,table,nonneg,?_⟩
  intro r unpack route ops lane wide V bank slot host act
  let price := fun c => ⌊(C*(w c : ℝ)^M8.Machine.BudgetBound.tau)*(volume prime (v c)*142080 : ℕ)⌋₊+
    localRate*volume prime (v c)+16*(cut c).length
  have worker (ij : Fin 64 × Fin 64) (c : Config) :
      IntervalWorkerExec table none (lane c ij) 0 0 (price c) (cut c) := by
    have sz := digitPairView_volume (v c) 0 0 (w c) (width c) ij
    have run := leaf (lane c ij) (sz ▸ live c) (pos c) 0 0 (cut c)
    have atom : (lane c ij).width = w c := by cases ij; rfl
    simpa only [atom,lane,sz,price] using run
  obtain ⟨rate,code,run⟩ := parentDigitSchedule v w width live cut L fits table none ops (fun c _ => price c)
    (fun ij _ => worker ij)
  refine ⟨rate,code,?_⟩
  intro c x u S stored ready cells atomCost
  obtain ⟨z,F,n,exec,user,paid,out,frame⟩ := run c x u S stored ready
  refine ⟨z,F,n,exec,user,?_,out,frame⟩
  simpa only [List.map_const',List.sum_replicate_nat] using paid

end IntegerMultBounds.MathlibTM2.M6.BitNode
