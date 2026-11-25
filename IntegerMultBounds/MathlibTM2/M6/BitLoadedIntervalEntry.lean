module

public import IntegerMultBounds.MathlibTM2.M6.BitInheritedIntervalRecord
public import IntegerMultBounds.MathlibTM2.M6.BitPackedMoveCaller

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open Node Mult.PhaseCellToeplitz RecursiveInterchangeLayout
open Shared50ModularControl (prime)

private theorem suffix_ne_cast {a b : ℕ} (i : Fin b) (j : Fin a) :
    i.natAdd a ≠ j.castAdd b := by
  intro eq
  have h := congrArg Fin.val eq
  change a+i.val = j.val at h
  omega

/-- The seven caller words available to a recursive inherited row program. -/
noncomputable def intervalSeedWords (lane : Descriptor) (cut : List (Fin (prime+4))) : Fin 7 → List (Fin (prime+4)) :=
  Fin.cases cut (fun i => (M8.RevMachine.Routines.hdr lane i).map bitSymbol)

/-- Install a row program whose entire private state can be built from the
descriptor and cutoff, including a seed assembled from several scheduled pieces. -/
theorem loadedDescriptorIntervalEntry {Config P U : Type} {N Q : ℕ}
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    {body : P → Pr P N Q prime U} {code : Pr P N Q prime U} {src dst : Fin (142081+2) ↪ Fin N}
    (lane : Config → Descriptor) (cut : Config → List (Fin (prime+4))) (price : Config → ℕ)
    (seed : Config → Stacks N prime)
    (loadable : LoadsPackedSeed (fun c => intervalSeedWords (lane c) (cut c))
      (fun c => volume prime (lane c)) seed)
    (live : ∀ c, 0 < volume prime (lane c))
    (child : ∀ c, PackedPieceHandoffWithCharge cleanupWeight (volume prime (lane c))
      (fun x y => ∀ r : Fin 142080, y r.castSucc = Shared50RecursiveNodeRows.transpose
        (one_dvd (lane c).rows) (x r.castSucc)) body code src dst (seed c) (price c)) :
    let T := intervalSplitTapes
    let H := 142082+T+N
    ∃ (C : ℕ) (table : Option (Empty ⊕ P) → Pr (Option (Empty ⊕ P)) (72+H) Q prime U),
    ∀ c a W, IntervalWorkerExec table none (lane c) a W (price c+C*volume prime (lane c)) (cut c) := by
  intro T H
  let place := Fin.natAddEmb 72 (m := H)
  let bank := Fin.castAddEmb H (n := 72)
  let caller := ((Fin.natAddEmb 142082 (m := T)).trans (Fin.castAddEmb N)).trans place
  have apart (i : Fin H) (j : Fin 72) : place i ≠ bank j := by
    intro eq
    have h := congrArg Fin.val eq
    change 72+i.val = j.val at h
    omega
  have distinct : [bank 60,caller 0,bank 24,bank 61,bank 59].Nodup := by
    have h (j : Fin 72) : caller 0 ≠ bank j := apart _ j
    simp [h,Ne.symm (h 60),bank.injective.eq_iff]
  obtain ⟨host,prog,run⟩ := inheritedIntervalRecordFamily (body := body) (code := code) (src := src) (dst := dst) capacity place
    (bank 24) (bank 59) (bank 60) (bank 61) distinct (fun i => ⟨apart i _,apart i _,apart i _,apart i _⟩)
  let childBank := (Fin.natAddEmb (142082+T) (m := N)).trans place
  let fields : Fin 7 → Fin 72 := Fin.cases 6 IntervalDescriptor.descriptorPorts
  let master := bank ∘ fields
  obtain ⟨rate,install⟩ := loadable
  obtain ⟨loader,load⟩ := install host childBank master (fun i j => apart _ _)
  let idPort := Function.Embedding.refl (Fin (72+H))
  let table (j : Option (Empty ⊕ P)) := j.elim (embProg idPort some (loader.seq prog)) (fun f => embProg idPort some (host f))
  let split : Pr Empty T Q prime U := intervalPrepare.seq
    (foreign (liftQ (CyclicRowNormalized.splitProgram 142080 prime) capacity))
  let fee := 1+6*Fast.Main.mnProgPush split
  let C := 2*rate+4*H+10*142080+10+fee*((149*(T+5)+5)*142080+24)+
    142081*20+1+13*(149*142080*(T+5)+6)+18*142080+23
  refine ⟨C,table,?_⟩
  intro c a W word u S _ _ _ _ cutoff stored header tmpL scratch empty
  let V := volume prime (lane c)
  obtain ⟨v,D,m,loaded,vu,loadCost,ready,off⟩ := load c u S
    (Fin.cases cutoff (fun i => (header i).2)) (fun i => empty _)
  have keep j := off (bank j) (fun i => apart _ _)
  have stored' : RecordPayload (bank 24) (fun _ => blank) 0 word D := by
    intro k
    simpa only [(keep 24).1,(keep 24).2] using stored k
  have splitFresh (j : Fin T) := off (caller j) (fun i eq =>
    suffix_ne_cast i (j.natAdd 142082) (place.injective eq))
  have frontFresh (j : Fin 142082) := off (place ((j.castAdd T).castAdd N)) (fun i eq =>
    suffix_ne_cast i (j.castAdd T) (place.injective eq))
  obtain ⟨z,F,n,exec,user,out,paid,clean,frame⟩ := run (lane c) (seed c) (live c) (child c) word v D stored'
    ((keep 60).2.trans (scratch 60 (by decide) (by decide))) ((keep 61).2.trans (scratch 61 (by decide) (by decide)))
    ((keep 59).1.trans tmpL) ((keep 59).2.trans (scratch 59 (by decide) (by decide)))
    (fun i => ⟨(splitFresh i).1.trans (empty _).1,(splitFresh i).2.trans (empty _).2⟩)
    (fun i => ⟨(frontFresh i).1.trans (empty _).1,(frontFresh i).2.trans (empty _).2⟩) ready
  obtain ⟨y,G,called,_,same,view,_⟩ := exec_emb idPort.injective (body' := table) (ι := some)
    (fun _ => rfl) (loaded.seq exec) u (by cases u; simp [idPort,embDn,Function.comp_def]) S rfl
  change G = F at view
  subst G
  have stock : tapeCharge cleanupWeight (List.ofFn place) S = 4*H := by
    unfold tapeCharge
    rw [List.map_ofFn]
    have constant (i : Fin H) : cleanupWeight (S.L (place i)) (S.R (place i)) = 4 := by
      simp [cleanupWeight,(empty i).1,(empty i).2,place]
    simp only [Function.comp_def,constant,List.ofFn_const,List.sum_replicate_nat,Nat.mul_comm]
  have stockBound := loadCost (List.ofFn place) (List.nodup_ofFn.mpr place.injective)
  change m+tapeCharge cleanupWeight (List.ofFn place) D ≤ tapeCharge cleanupWeight (List.ofFn place) S+rate*V at stockBound
  rw [stock] at stockBound
  refine ⟨y,F,m+n,called,?_,same.trans (user.trans vu),out,?_⟩
  · intro js nd
    have x := paid js nd
    have y := loadCost js nd
    change m+tapeCharge cleanupWeight js D ≤ tapeCharge cleanupWeight js S+rate*V at y
    change m+tapeCharge cleanupWeight (List.ofFn place) D ≤ _ at stockBound
    change n+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js D+
      (tapeCharge cleanupWeight (List.ofFn place) D+(10*(V*142080)+10)+
      fee*((149*(T+5)+5)*(V*142080)+24)+(142081*(8*V+10+2*V)+1+price c)+
      13*(149*(V*142080)*(T+5)+6)+18*(V*142080)+23) at x
    let fixed := 4*H+10+fee*24+142081*10+1+13*6+23
    have absorb := Nat.le_mul_of_pos_right fixed (live c)
    change m+n+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js S+(price c+C*V)
    dsimp only [fixed,V,C] at absorb ⊢
    dsimp only [V] at x stockBound y
    ring_nf at x absorb stockBound y ⊢
    omega
  intro j ne
  by_cases inside : ∃ i, place i = j
  · obtain ⟨i,rfl⟩ := inside
    exact ⟨(clean i).1.trans (empty i).1.symm,(clean i).2.trans (empty i).2.symm⟩
  · have frame' := frame j ne (fun i eq => inside ⟨i,eq⟩)
    have old := off j (fun i eq => inside ⟨_,eq⟩)
    exact ⟨frame'.1.trans old.1,frame'.2.trans old.2⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
