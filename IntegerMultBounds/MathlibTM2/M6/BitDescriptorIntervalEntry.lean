module

public import IntegerMultBounds.MathlibTM2.M6.BitInheritedIntervalRecord
public import IntegerMultBounds.MathlibTM2.M6.BitParkedPackedChild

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

/-- Supply the recursive row program with the cutoff word and six runtime lane fields from the
idle caller and pay for copying and releasing the private descriptor. -/
theorem descriptorIntervalEntry {P U : Type} {N Q : ℕ} (slots : Fin 7 ↪ Fin N)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    {body : P → Pr P N Q prime U} {code : Pr P N Q prime U} {src dst : Fin (142081+2) ↪ Fin N} :
    let T := intervalSplitTapes
    let H := 142082+T+N
    ∃ (C : ℕ) (table : Option (Empty ⊕ P) → Pr (Option (Empty ⊕ P)) (72+H) Q prime U),
    ∀ (lane : Descriptor) {price : ℕ} (seed : Stacks N prime) (cut : List (Fin (prime+4))), (∀ i, seed.L i = []) →
    seed.R (slots 0) = cut →
    (∀ i : Fin 6, seed.R (slots i.succ) = (M8.RevMachine.Routines.hdr lane i).map bitSymbol) →
    (∀ j, (∀ i, slots i ≠ j) → seed.R j = []) →
    0 < volume prime lane →
    PackedPieceHandoffWithCharge cleanupWeight (volume prime lane)
      (fun x y => ∀ r : Fin 142080, y r.castSucc = Shared50RecursiveNodeRows.transpose
        (one_dvd lane.rows) (x r.castSucc)) body code src dst seed price →
    ∀ a W, IntervalWorkerExec table none lane a W (price+C*volume prime lane+16*cut.length) cut := by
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
  have different (i : Fin 7) : [master i,childBank (slots i),bank 62,bank 63].Nodup := by
    have fixed := ((by decide : ∀ i : Fin 7, [fields i,62,63].Nodup) i).map bank.injective
    simpa [master,Function.comp_apply,childBank,Function.Embedding.trans_apply,apart,Ne.symm (apart _ _)] using fixed
  obtain ⟨loader,load⟩ := installChildSeed host childBank slots master (bank 62) (bank 63)
    (fun i j => apart _ _) different
  let idPort := Function.Embedding.refl (Fin (72+H))
  let table (j : Option (Empty ⊕ P)) := j.elim (embProg idPort some (loader.seq prog)) (fun f => embProg idPort some (host f))
  let split : Pr Empty T Q prime U := intervalPrepare.seq
    (foreign (liftQ (CyclicRowNormalized.splitProgram 142080 prime) capacity))
  let fee := 1+6*Fast.Main.mnProgPush split
  let C := 266+12+4*H+10*142080+10+fee*((149*(T+5)+5)*142080+24)+
    142081*20+1+13*(149*142080*(T+5)+6)+18*142080+23
  refine ⟨C,table,?_⟩
  intro lane price seed cut left stop words vacant positive child a W word u S _ _ _ _ cutoff stored header tmpL scratch empty
  let V := volume prime lane
  obtain ⟨v,R,m,loaded,vu,loadCost,ready,off⟩ := load seed u S
    (Fin.cases (cutoff.trans stop.symm) (fun i => (header i).2.trans (words i).symm)) (fun i => (empty _).2)
    (scratch 62 (by decide) (by decide)) (scratch 63 (by decide) (by decide))
  let D := {S with R := R}
  have keep j := off (bank j) (fun i => apart _ _)
  have stored' : RecordPayload (bank 24) (fun _ => blank) 0 word D := by
    intro k
    simpa only [D,keep] using stored k
  have splitFresh (j : Fin T) : R (caller j) = S.R (caller j) := by
    apply off
    intro i eq
    exact suffix_ne_cast (slots i) (j.natAdd 142082) (place.injective eq)
  have frontFresh (j : Fin 142082) : R (place ((j.castAdd T).castAdd N)) = S.R (place ((j.castAdd T).castAdd N)) := by
    apply off
    intro i eq
    exact suffix_ne_cast (slots i) (j.castAdd T) (place.injective eq)
  obtain ⟨z,F,n,exec,user,out,paid,clean,frame⟩ := run lane seed positive child word v D stored'
    ((keep 60).trans (scratch 60 (by decide) (by decide))) ((keep 61).trans (scratch 61 (by decide) (by decide)))
    tmpL ((keep 59).trans (scratch 59 (by decide) (by decide)))
    (fun i => ⟨(empty _).1,(splitFresh i).trans (empty _).2⟩)
    (fun i => ⟨(empty _).1,(frontFresh i).trans (empty _).2⟩)
    (fun i => ⟨(empty _).1.trans (left i).symm,ready i (fun h => (empty _).2.trans (vacant i h).symm)⟩)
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
  have loadBound : seedLoadBill (fun i => seed.R (slots i)) ≤ 133*V+(8*cut.length+6) := by
    have bound := descriptorSeedBill lane positive
    unfold seedLoadBill at bound ⊢
    change (∑ i : Fin 6, (8*((M8.RevMachine.Routines.hdr lane i).map (bitSymbol (a := prime))).length+6))+1 ≤ 133*V at bound
    rw [Fin.sum_univ_succ]
    simp only [stop,words]
    omega
  have stockBound := loadCost (List.ofFn place) (List.nodup_ofFn.mpr place.injective)
  rw [stock] at stockBound
  refine ⟨y,F,m+n,called,?_,same.trans (user.trans vu),out,?_⟩
  · intro js nd
    have x := paid js nd
    have y := loadCost js nd
    change m+tapeCharge cleanupWeight js D ≤ _ at y
    change m+tapeCharge cleanupWeight (List.ofFn place) D ≤ _ at stockBound
    change n+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js D+
      (tapeCharge cleanupWeight (List.ofFn place) D+(10*(V*142080)+10)+
      fee*((149*(T+5)+5)*(V*142080)+24)+(142081*(8*V+10+2*V)+1+price)+
      13*(149*(V*142080)*(T+5)+6)+18*(V*142080)+23) at x
    let fixed := 12+4*H+10+fee*24+142081*10+1+13*6+23
    have absorb := Nat.le_mul_of_pos_right fixed positive
    change m+n+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js S+(price+C*V+16*cut.length)
    dsimp only [fixed,V,C] at absorb ⊢
    dsimp only [V] at x loadBound
    ring_nf at x absorb ⊢
    omega
  intro j ne
  by_cases inside : ∃ i, place i = j
  · obtain ⟨i,rfl⟩ := inside
    exact ⟨(clean i).1.trans (empty i).1.symm,(clean i).2.trans (empty i).2.symm⟩
  · have frame' := frame j ne (fun i eq => inside ⟨i,eq⟩)
    exact ⟨frame'.1,frame'.2.trans (off j (fun i eq => inside ⟨_,eq⟩))⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
