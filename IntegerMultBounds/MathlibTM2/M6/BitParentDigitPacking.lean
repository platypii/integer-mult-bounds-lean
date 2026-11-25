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
    0 ≤ C ∧ ∀ {P : Type} {M : ℕ} (place : Fin (72+N) ↪ Fin (72+M))
      (label : Option (Empty ⊕ Empty) → P) (caller : P → Pr P (72+M) Q prime U),
    (∀ f, caller (label f) = embProg place label (table f)) →
    (∀ i : Fin 72, place (i.castAdd N) = i.castAdd M) →
    ∀ (r : Fin 65) (unpack : Bool),
    let route := (goodChildPackSchedule r.val (64-r.val)).flatMap adjacentDigitPairs
    let ops := if unpack then route.reverse else route
    let lane := fun c ij => headerView (v c) 0 0 (w c) (.digits ij)
    let wide := fun d : Descriptor => {d with afterD := d.afterD*142080}
    let V := fun c => volume prime (wide (v c))
    let bank := Fin.natAddEmb 29 (m := 72+M)
    let slot := bank ((24 : Fin 72).castAdd M)
    let host := fun p => embProg bank id (caller p)
    let act := fun c (x : Fin (V c) → ZMod 2) ij (j : Fin (V c)) =>
      let size := wideDigitVolume (v c) (w c) (width c) ij 142080
      Shared50RecursiveNodeRows.transpose (one_dvd (wide (lane c ij)).rows) (fun k => x (k.cast size)) (j.cast size.symm)
    ∃ rate code, ∀ c x u S, RecordPayload slot (fun _ => blank) 0 x S →
      (∀ j, j ≠ slot → S.L j = (parentOwnerSeed M (v c) (cut c)).L j ∧
        S.R j = (parentOwnerSeed M (v c) (cut c)).R j) →
      let cells := volume prime (v c)
      let atomCost := ⌊(C*(w c : ℝ)^M8.Machine.BudgetBound.tau)*(cells*142080 : ℕ)⌋₊
      ∃ z F n, Exec host code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (rate*cells+ops.length*(atomCost+localRate*cells+16*(cut c).length)+1) ∧
        RecordPayload slot (fun _ => blank) 0 (ops.foldl (act c) x) F ∧
        ∀ j, j ≠ slot → F.L j = S.L j ∧ F.R j = S.R j := by
  obtain ⟨C,localRate,N,table,nonneg,leaf⟩ := descriptorIntervalLeaf (U := U) capacity mergeCap
  refine ⟨C,localRate,N,table,nonneg,?_⟩
  intro P M place label caller calls front r unpack route ops lane wide V bank slot host act
  let price := fun c => ⌊(C*(w c : ℝ)^M8.Machine.BudgetBound.tau)*(volume prime (v c)*142080 : ℕ)⌋₊+
    localRate*volume prime (v c)+16*(cut c).length
  have worker (ij : Fin 64 × Fin 64) (c : Config) :
      IntervalWorkerExec table none (lane c ij) 0 0 (price c) (cut c) := by
    have sz := digitPairView_volume (v c) 0 0 (w c) (width c) ij
    have run := leaf (lane c ij) (sz ▸ live c) (pos c) 0 0 (cut c)
    have atom : (lane c ij).width = w c := by cases ij; rfl
    simpa only [atom,lane,sz,price] using run
  obtain ⟨rate,code,run⟩ := parentDigitSchedule v w width live cut L fits caller (label none) ops (fun c _ => price c)
    (fun ij _ c => (worker ij c).place place label table caller calls front)
  refine ⟨rate,code,?_⟩
  intro c x u S stored ready cells atomCost
  obtain ⟨z,F,n,exec,user,paid,out,frame⟩ := run c x u S stored ready
  refine ⟨z,F,n,exec,user,?_,out,frame⟩
  simpa only [List.map_const',List.sum_replicate_nat] using paid

/-- Call a worker on the packed word, then undo the packing on its output.
The child price appears once in the running-time bound. -/
theorem withParentDigitPacking [M8.Machine.Net] {Config U : Type} {Q : ℕ}
    (capacity : columnCapacity ≤ Q) (mergeCap : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    (v : Config → Descriptor) (w : Config → ℕ) (width : ∀ c, (v c).width = 64*w c)
    (live : ∀ c, 0 < volume prime (v c)) (pos : ∀ c, 0 < w c)
    (cut : Config → List (Fin (prime+4))) (L : ℕ) (fits : ∀ c, (cut c).length ≤ L*volume prime (v c)) :
    ∃ (C : ℝ) (localRate N : ℕ) (table : Option (Empty ⊕ Empty) → Pr (Option (Empty ⊕ Empty)) (72+N) Q prime U),
    0 ≤ C ∧ ∀ {P : Type} {M : ℕ} (place : Fin (72+N) ↪ Fin (72+M))
      (label : Option (Empty ⊕ Empty) → P) (caller : P → Pr P (72+M) Q prime U),
    (∀ f, caller (label f) = embProg place label (table f)) →
    (∀ i : Fin 72, place (i.castAdd N) = i.castAdd M) →
    ∀ r : Fin 65,
    let route := (goodChildPackSchedule r.val (64-r.val)).flatMap adjacentDigitPairs
    let lane := fun c ij => headerView (v c) 0 0 (w c) (.digits ij)
    let wide := fun d : Descriptor => {d with afterD := d.afterD*142080}
    let V := fun c => volume prime (wide (v c))
    let bank := Fin.natAddEmb 29 (m := 72+M)
    let slot := bank ((24 : Fin 72).castAdd M)
    let host := fun p => embProg bank id (caller p)
    let act := fun c (x : Fin (V c) → ZMod 2) ij (j : Fin (V c)) =>
      let size := wideDigitVolume (v c) (w c) (width c) ij 142080
      Shared50RecursiveNodeRows.transpose (one_dvd (wide (lane c ij)).rows) (fun k => x (k.cast size)) (j.cast size.symm)
    ∃ (rate : ℕ) (pack unpack : Pr P (29+(72+M)) Q prime U), ∀ (child : Pr P (29+(72+M)) Q prime U)
      (price : Config → ℕ) (modify : ∀ c, (Fin (V c) → ZMod 2) → Fin (V c) → ZMod 2),
    let ready := fun c (S : Stacks (29+(72+M)) prime) => ∀ j, j ≠ slot →
      S.L j = (parentOwnerSeed M (v c) (cut c)).L j ∧ S.R j = (parentOwnerSeed M (v c) (cut c)).R j
    (∀ c x u S, RecordPayload slot (fun _ => blank) 0 x S → ready c S →
      ∃ z F n, Exec host child (mk u S) n (mk z F) ∧ z.user = u.user ∧ CleanupBound S F n (price c) ∧
        RecordPayload slot (fun _ => blank) 0 (modify c x) F ∧ ∀ j, j ≠ slot → F.L j = S.L j ∧ F.R j = S.R j) →
    ∀ c x u S, RecordPayload slot (fun _ => blank) 0 x S → ready c S →
      let cells := volume prime (v c)
      let atomCost := ⌊(C*(w c : ℝ)^M8.Machine.BudgetBound.tau)*(cells*142080 : ℕ)⌋₊
      let result := route.reverse.foldl (act c) (modify c (route.foldl (act c) x))
      ∃ z F n, Exec host ((pack.seq child).seq unpack) (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (rate*cells+2*(route.length*(atomCost+localRate*cells+16*(cut c).length)+1)+price c) ∧
        RecordPayload slot (fun _ => blank) 0 result F ∧
        ∀ j, j ≠ slot → F.L j = S.L j ∧ F.R j = S.R j := by
  obtain ⟨C,localRate,N,table,nonneg,compile⟩ := parentDigitPacking (U := U) capacity mergeCap v w width live pos cut L fits
  refine ⟨C,localRate,N,table,nonneg,?_⟩
  intro P M place label caller calls front r route lane wide V bank slot host act
  obtain ⟨rp,pack,forward⟩ := compile place label caller calls front r false
  obtain ⟨ru,unpack,backward⟩ := compile place label caller calls front r true
  refine ⟨rp+ru,pack,unpack,?_⟩
  intro child price modify ready run c x u S stored init cells atomCost result
  have transfer {D F : Stacks (29+(72+M)) prime} (h : ready c D)
      (frame : ∀ j, j ≠ slot → F.L j = D.L j ∧ F.R j = D.R j) : ready c F :=
    fun j hj => ⟨(frame j hj).1.trans (h j hj).1,(frame j hj).2.trans (h j hj).2⟩
  obtain ⟨a,D,n,fwd,ua,payA,packed,fa⟩ := forward c x u S stored init
  obtain ⟨b,E,m,call,ub,payB,changed,fb⟩ := run c _ a D packed (transfer init fa)
  obtain ⟨z,F,k,back,uz,payZ,out,fz⟩ := backward c _ b E changed (transfer (transfer init fa) fb)
  refine ⟨z,F,_,(fwd.seq call).seq back,uz.trans (ub.trans ua),?_,out,fun j h =>
    ⟨(fz j h).1.trans ((fb j h).1.trans (fa j h).1),(fz j h).2.trans ((fb j h).2.trans (fa j h).2)⟩⟩
  let work := route.length*(atomCost+localRate*cells+16*(cut c).length)
  change CleanupBound S D n (rp*cells+work+1) at payA
  change CleanupBound E F k (ru*cells+route.reverse.length*(atomCost+localRate*cells+16*(cut c).length)+1) at payZ
  rw [List.length_reverse] at payZ
  change CleanupBound E F k (ru*cells+work+1) at payZ
  have total := (payA.seq payB).seq payZ
  change CleanupBound S F _ ((rp+ru)*cells+2*(work+1)+price c)
  rw [show (rp+ru)*cells+2*(work+1)+price c = rp*cells+work+1+price c+(ru*cells+work+1) by
    rw [Nat.add_mul]; omega]
  exact total

end IntegerMultBounds.MathlibTM2.M6.BitNode
