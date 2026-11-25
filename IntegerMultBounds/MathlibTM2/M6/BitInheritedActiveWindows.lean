module

public import IntegerMultBounds.MathlibTM2.M6.BitActiveIntervalNode
public import IntegerMultBounds.MathlibTM2.M6.BitInheritedIdleDispatch
public import IntegerMultBounds.MathlibTM2.M6.BitParentWindowLoader

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host
open RecursiveInterchangeLayout Certificates.PR589.Nine
open Shared50ModularControl (prime)

/-- Read the canonical flat sweep coordinates directly from the inherited owner array. -/
private theorem inheritedSweepRead (lane : Descriptor) (w : ℕ) (width : lane.width = 64*w)
    (j : Fin (CopyChildLayout.spectators lane)) (x : Fin 142081 → Fin (volume prime lane) → ZMod 2) :
    let size : (prime^w)^128*CopyChildLayout.spectators lane = volume prime lane := by
      simp only [volume,CopyChildLayout.spectators,width,Nat.mul_comm 64 w,pow_mul]
      ring
    readRoles (fun z => inheritedWindowAddress lane w width j (windowState w z)) x =
      readRoles (fun z => (flatWindowEquiv w _ (windowState w z,j)).cast size)
        (fun t => x t ∘ (packedChildPosition lane rfl).symm) := by
  intro size
  funext role z
  exact congrArg (x _) (inheritedWindow_cell lane w width size (windowState w z) j).symm

/-- The stage workers consume and restore the live owner array at the flat
sweep addresses for this family of physical lanes. -/
def InheritedSweepWorkers {Config U : Type} (Q : ℕ) (lane : Config → Descriptor)
    (w : Config → ℕ) (cut : Config → List (Fin (prime+4))) (width : ∀ c, (lane c).width = 64*w c)
    (sweepCost : Config → Fin 9 → ℕ) : Prop :=
  ∀ i, ∃ (R : Type) (T : ℕ) (host : R → Pr R T Q prime U), ∃ (worker : Pr R T Q prime U) (fan : Fin (142081+2) ↪ Fin T) (seed : Config → Stacks T prime),
      LoadsPackedSeed (fun c => intervalSeedWords (lane c) (cut c)) (fun c => volume prime (lane c)) seed ∧
      ∀ c (x : Fin 142081 → Fin (volume prime (lane c)) → ZMod 2) u S, HelperFan fan x S →
      (∀ j, (∀ k, fan k ≠ j) → S.L j = (seed c).L j ∧ S.R j = (seed c).R j) →
      ∃ z F n y, Exec host worker (mk u S) n (mk z F) ∧ CleanupBound S F n (sweepCost c i) ∧
        z.user = u.user ∧ HelperFan fan y F ∧ ∀ j,
        let pos := (packedChildPosition (lane c) rfl).symm
        let size : (prime^(w c))^128*CopyChildLayout.spectators (lane c) = (volume prime (lane c)) := by
          dsimp only [volume,CopyChildLayout.spectators]
          rw [show (lane c).width = 64*w c from width c,Nat.mul_comm 64,pow_mul]
          ring
        let addr := fun z => (flatWindowEquiv (w c) _ (windowState (w c) z,j)).cast size
        readRoles addr (fun t => y t ∘ pos) = (Piece.stage i).run (readRoles addr (fun t => x t ∘ pos))

/-- Compile the active node with all nine remainder windows supplied by the
recursive interval worker. Each scheduled call contributes its budget once. -/
theorem activeNodeWithWindows {Config U : Type} :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    (let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) →
    ∀ (v : Config → Descriptor) (w : Config → ℕ) (cut : Config → List (Fin (prime+4)))
      (width : ∀ c, (v c).width = 64*w c), (∀ c, 0 < volume prime (v c)) →
    ∀ L : ℕ, (∀ c, (cut c).length ≤ L*volume prime (v c)) →
    let lane := fun c => wideLane (v c)
    let V := fun c => volume prime (lane c)
    let Job := (Fin 32 × Fin 5) × Fin 222
    ∀ {P : Type} {N : ℕ} (body : P → Pr P (72+N) Q prime U) (entry : P)
      (budget : Config → Fin 9 → Job → ℕ),
    (∀ c i k, IntervalWorkerExec body entry (idleLane (v c) (w c) i k.2) 0 0 (budget c i k) (cut c)) →
    ∀ sweepCost : Config → Fin 9 → ℕ,
    InheritedSweepWorkers (U := U) Q lane w cut width sweepCost →
    ∃ (C M : ℕ) (R : Type) (table : R → Pr R (72+M) Q prime U) (root : R),
      ∀ c a W, IntervalWorkerExec table root (lane c) a W
        ((∑ i, sweepCost c i)+(∑ i, (idleCopies.map (budget c i)).sum)+C*V c) (cut c) := by
  obtain ⟨states,assemble⟩ := activeIntervalNode (Config := Config) (U := U)
  refine ⟨states,?_⟩
  intro Q fits capacity v w cut width live L cutFits lane V Job P N body entry budget workers sweepCost sweeps
  classical
  choose rate H host code src dst seed load run using fun i =>
    loadedParentWindow i v w width live cut L cutFits body entry (fun c => budget c i) (fun c => workers c i)
  have size c : V c = volume prime (v c)*142080 := by simp only [V,lane,volume,wideLane,Nat.mul_assoc]
  have pos c : 0 < V c := size c ▸ Nat.mul_pos (live c) (by decide)
  let idleCost c i := (idleCopies.map (budget c i)).sum+rate i*volume prime (v c)+1+(142081*(10*V c+10)+1)
  let stageCost c i := sweepCost c i+(142081*(10*V c+10)+1)
  obtain ⟨C,M,R,table,root,exec⟩ := assemble fits capacity lane w cut width pos stageCost idleCost (by
    intro i
    obtain ⟨R,T,table,worker,fan,initial,setup,stage⟩ := sweeps i
    obtain ⟨program,finish⟩ := flatWordStageWithSeedCharge fan table worker
    let place := SweepFile.Exit.chart 0 T
    refine ⟨R,_,fun f => embProg place id (table f),program,fan.trans place,returnedFan fan,_,setup.flatStage,?_⟩
    intro c
    apply finish (initial c)
    intro x u S words fresh
    obtain ⟨z,F,n,y,ran,paid,user,out,acts⟩ := stage c x u S words.helperFan fresh
    refine ⟨z,F,n,y,ran,paid,user,out,?_⟩
    intro j
    exact (inheritedSweepRead (lane c) (w c) (width c) j y).trans ((acts j).trans
      (congrArg (Piece.stage i).run (inheritedSweepRead (lane c) (w c) (width c) j x).symm)))
    (fun i => ⟨_,H i,host i,code i,src i,dst i,seed i,load i,run i⟩)
  let overhead i := rate i + 2841622
  refine ⟨(∑ i, overhead i)+9*2841621+C,M,R,table,root,?_⟩
  intro c a W word u S radix suffix unit clock cutoff payload fields left spare blank
  obtain ⟨z,F,n,ran,paid,user,out,frame⟩ :=
    exec c a W word u S radix suffix unit clock cutoff payload fields left spare blank
  refine ⟨z,F,n,ran,?_,user,out,frame⟩
  intro js nd
  have localBound i : idleCost c i ≤ (idleCopies.map (budget c i)).sum+overhead i*V c := by
    have base : volume prime (v c) ≤ V c := by rw [size]; omega
    have limit := Nat.mul_le_mul_left (rate i) base
    have positive := pos c
    dsimp only [idleCost,overhead]
    rw [Nat.add_mul]
    omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => localBound i)
  conv_rhs at total => rw [Finset.sum_add_distrib,← Finset.sum_mul]
  have stageBound i : stageCost c i ≤ sweepCost c i+2841621*V c := by
    have positive := pos c
    dsimp only [stageCost]
    omega
  have stages := Finset.sum_le_sum (s := Finset.univ) (fun i _ => stageBound i)
  conv_rhs at stages => rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at stages
  apply (paid js nd).trans
  change _+((∑ i, stageCost c i)+(∑ i, idleCost c i)+C*V c) ≤
    _+((∑ i, sweepCost c i)+(∑ i, (idleCopies.map (budget c i)).sum)+((∑ i, overhead i)+9*2841621+C)*V c)
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

/-- Assemble all nine windows with one stopped program and a common leaf
coefficient. Only an above-cutoff child needs the recursive body. -/
theorem activeCutoffNode [M8.Machine.Net] {Config U : Type} :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q → Cover.Fallback.columnCapacity ≤ Q →
    (let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) →
    ∀ (v : Config → Descriptor) (w rootWidth cutoff : Config → ℕ)
      (width : ∀ c, (v c).width = 64*w c), (∀ c, (v c).Positive) →
    (∀ c, (v c).width ≤ rootWidth c) → (∀ c, (rootWidth c).size ≤ cutoff c) →
    (∀ c, cutoff c < (v c).width) →
    let cut := fun c => binSyms (A := prime) (rootWidth c).size (cutoff c)
    let lane := fun c => wideLane (v c)
    let Job := (Fin 32 × Fin 5) × Fin 222
    ∀ {P : Type} {N : ℕ} (body : P → Pr P (72+N) Q prime U) (entry : P)
      (budget : Config → Fin 9 → Job → ℕ),
    (∀ c i k, let child := idleLane (v c) (w c) i k.2
      cutoff c < child.width → IntervalWorkerExec body entry child 0 0 (budget c i k) (cut c)) →
    ∀ sweepCost : Config → Fin 9 → ℕ, InheritedSweepWorkers (U := U) Q lane w cut width sweepCost →
    ∃ (leafRate C M : ℕ) (R : Type) (table : R → Pr R (72+M) Q prime U) (root : R),
      ∀ c a W, let price := fun i (k : Job) => let child := idleLane (v c) (w c) i k.2
          if cutoff c < child.width then budget c i k else leafRate*child.width*(volume prime child*142080)
        IntervalWorkerExec table root (lane c) a W
          ((∑ i, sweepCost c i)+(∑ i, (idleCopies.map (price i)).sum)+C*volume prime (lane c)) (cut c) := by
  obtain ⟨states,assemble⟩ := activeNodeWithWindows (Config := Config) (U := U)
  refine ⟨states,?_⟩
  intro Q fits capacity merge v w rootWidth cutoff width positive below digits active cut lane Job P N body entry budget workers sweepCost sweeps
  obtain ⟨leafRate,B,S,dispatch,branch,run⟩ := inheritedIdleDispatch (U := U) capacity merge body entry
  let V c := volume prime (v c)
  let price c i (k : Job) := let child := idleLane (v c) (w c) i k.2
    if cutoff c < child.width then budget c i k else leafRate*child.width*(volume prime child*142080)
  obtain ⟨C,M,R,table,root,exec⟩ := assemble fits merge v w cut width
    (fun c => RecursiveAffinePrepare.volume_positive Shared50ModularControl.prime_prime.two_le _ (positive c)) 1
    (fun c => by simpa only [cut,length_binSyms,one_mul] using
      (digits c).trans ((active c).le.trans (M8.RevMachine.NodeCall.width_le_volume _ (positive c))))
    dispatch branch (fun c i k => 63*V c+price c i k)
    (fun c i k => run _ _ _ _ (positive c) (width c) (below c) (digits c) (active c) i k.2
      (budget c i k) (workers c i k)) sweepCost sweeps
  refine ⟨leafRate,9*(63*idleCopies.length)+C,M,R,table,root,?_⟩
  intro c a W prices word u D radix suffix unit clock cutWord payload fields left spare blank
  obtain ⟨z,F,n,ran,paid,user,out,frame⟩ := exec c a W word u D radix suffix unit clock cutWord payload fields left spare blank
  refine ⟨z,F,n,ran,?_,user,out,frame⟩
  intro js nd
  have sum (i) (ks : List Job) : (ks.map (fun k => 63*V c+price c i k)).sum =
      (ks.map (price c i)).sum+(63*ks.length)*V c := by
    induction ks with
    | nil => simp
    | cons k ks ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.mul_succ,Nat.add_mul]; omega
  have mass : V c ≤ volume prime (lane c) := by
    have eq : volume prime (lane c) = V c*142080 := by simp only [V,lane,volume,wideLane,Nat.mul_assoc]
    rw [eq]; omega
  apply (paid js nd).trans
  apply Nat.add_le_add_left
  change _ + (∑ i, (idleCopies.map (fun k => 63*V c+price c i k)).sum) + C*volume prime (lane c) ≤
    _ + (∑ i, (idleCopies.map (price c i)).sum) + (9*(63*idleCopies.length)+C)*volume prime (lane c)
  simp only [sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.add_mul]
  have h := Nat.mul_le_mul_left (63*idleCopies.length) mass
  rw [Nat.mul_assoc 9]
  omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
