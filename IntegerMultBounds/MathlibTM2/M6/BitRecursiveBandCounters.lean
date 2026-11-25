module

public import IntegerMultBounds.MathlibTM2.M6.BitRecursiveBandParent

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)

/-- Read the volume once into private counters. Their entire initial cleanup
reserve is then paid by the entry, independently of padding on the caller tapes. -/
theorem preparePrivateCounters {P U : Type} {T Q : ℕ}
    (fan : Fin (142081+2) ↪ Fin T) (source tmp saved : Fin T)
    (ports : [source,fan ((1 : Fin 2).natAdd 142081),tmp,saved].Nodup) :
    ∃ code, ∀ (body : P → Pr P T Q prime U) V u (S : Stacks T prime), LengthControl (S.R source) V →
      (∀ j : Fin 2, S.L (fan (j.natAdd 142081)) = [separator] ∧ S.R (fan (j.natAdd 142081)) = []) →
      S.R tmp = [] → S.R saved = [] →
      let dst := fan ((1 : Fin 2).natAdd 142081)
      let F := {S with R := Function.update S.R dst (binSyms V.size V)}
      ∃ v, Exec body code (mk u S) (6*V.size+6) (mk v F) ∧ v.user = u.user ∧
        StageControls fan V F ∧ ∀ js : List (Fin T), js.Nodup →
          6*V.size+6+counterCharge fan F+tapeCharge cleanupWeight js F ≤
            tapeCharge cleanupWeight js S+10*V.size+22 := by
  obtain ⟨code,copy⟩ := copyLengthPrefix (P := P) (U := U) (Q := Q) _ _ _ _ ports
  refine ⟨code,?_⟩
  intro body V u S word fresh ht hs dst F
  obtain ⟨v,run,user⟩ := copy body V u S word (fresh 1).2 ht hs
  have right (j : Fin 2) : F.R (fan (j.natAdd 142081)) =
      if j = 0 then [] else binSyms V.size V := by
    fin_cases j
    · exact (Function.update_of_ne (fan.injective.ne (by decide)) ..).trans (fresh 0).2
    · exact Function.update_self ..
  have read (bs : List Bool) (z : ℤ) : CountedLoopReuseAlphabet.binary bs z =
      readAt (blank : Fin (prime+4)) [separator] (bs.map bitSymbol) (z-1) := by
    rw [← CountedLoopReuseAlphabet.encoding_binary]
    change RadixZeroFill.encodedBinary _ z = _
    rw [encodedBinary_eq,readAt_single]
  refine ⟨v,run,user,?_,?_⟩
  · intro j z
    rw [right,show F.L (fan (j.natAdd 142081)) = [separator] from (fresh j).1]
    split_ifs
    · exact read [] z
    · simpa only [canonicalBits_symbols] using read (FlatCoordinateSchedule.bits V) z
  intro js unique
  have growth := prependedWordCharge S dst (binSyms V.size V) js unique
  simp only [show S.R dst = [] from (fresh 1).2,List.append_nil,length_binSyms] at growth
  have charge : counterCharge fan F = 2*V.size+16 := by
    simp [counterCharge,Fin.sum_univ_two,right,show ∀ j : Fin 2, F.L (fan (j.natAdd 142081)) = [separator]
      from fun j => (fresh j).1,cleanupWeight,length_binSyms]
    omega
  rw [charge]
  change tapeCharge cleanupWeight js F ≤ _ at growth
  omega

/-- Run a packed child with a plain cost bound using private input controls.
The caller and child share the owner ports. -/
theorem runWithPrivateCounters {P U : Type} {T Q : ℕ} (body : P → Pr P T Q prime U)
    (caller src dst : Fin (142081+2) ↪ Fin T) (tmp saved : Fin T)
    (owners : ∀ i : Fin 142081, src (i.castAdd 2) = caller (i.castAdd 2))
    (ports : [caller ((1 : Fin 2).natAdd 142081),src ((1 : Fin 2).natAdd 142081),tmp,saved].Nodup)
    (worker : Pr P T Q prime U) :
    ∃ code, ∀ V effect seed price,
      PackedPieceHandoffWithReserve cleanupWeight (fun l r => ∑ j, cleanupWeight (l j) (r j))
        V effect body worker src dst seed price →
      ∀ x u S, ParentStageWords (fun i => caller (i.castAdd 2)) caller V x S →
      (∀ j : Fin 2, S.L (src (j.natAdd 142081)) = [separator] ∧ S.R (src (j.natAdd 142081)) = []) →
      S.R tmp = [] → S.R saved = [] →
      (∀ j, (∀ i, src i ≠ j) → S.L j = seed.L j ∧ S.R j = seed.R j) →
      ∃ z F steps y, Exec body code (mk u S) steps (mk z F) ∧
        CleanupBound S F steps (price+10*V.size+22) ∧ z.user = u.user ∧
        ParentStageWords (fun i => dst (i.castAdd 2)) dst V y F ∧ effect x y := by
  obtain ⟨prep,prepare⟩ := preparePrivateCounters (P := P) (U := U) (Q := Q) src _ tmp saved ports
  refine ⟨prep.seq worker,?_⟩
  intro V effect seed price child x u S words fresh ht hs privateTapes
  let j := src ((1 : Fin 2).natAdd 142081)
  let D := {S with R := Function.update S.R j (binSyms V.size V)}
  obtain ⟨v,setup,user,controls,entry⟩ := prepare body V u S (helperFan_lengthWord words.helperFan) fresh ht hs
  have input : ParentStageWords (fun i => src (i.castAdd 2)) src V x D := by
    refine ⟨fun i => owners i ▸ words.left i,?_,controls⟩
    intro i
    have apart : src (i.castAdd 2) ≠ j := src.injective.ne (by
      intro e
      have h := congrArg Fin.val e
      change i.val = 142081+1 at h
      omega)
    exact (Function.update_of_ne apart ..).trans (owners i ▸ words.right i)
  obtain ⟨z,F,t,y,run,bill,last,out,act⟩ := child x v D input (by
    intro a off
    exact ⟨(privateTapes a off).1,(Function.update_of_ne (off _).symm ..).trans (privateTapes a off).2⟩)
  refine ⟨z,F,_,y,setup.seq run,?_,last.trans user,out,act⟩
  intro js nd
  have a := entry js nd
  have b := bill js nd
  change _+counterCharge src D+tapeCharge cleanupWeight js D ≤ _ at a
  change t+counterCharge dst F+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js D+(price+counterCharge src D) at b
  change 6*V.size+6+t+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js S+(price+10*V.size+22)
  omega

/-- Move the worker's two input counters to private tapes, keeping the
caller ports in place. The remaining two private tapes are copy temporaries. -/
theorem privateCounterPlacement {T : ℕ} (src : Fin (142081+2) ↪ Fin T) :
    let caller := src.trans (Fin.castAddEmb 4)
    let extra := Fin.natAddEmb T (m := 4)
    ∃ place : Fin T ↪ Fin (T+4),
      (∀ i : Fin 142081, place (src (i.castAdd 2)) = caller (i.castAdd 2)) ∧
      (∀ j : Fin 2, place (src (j.natAdd 142081)) = extra (j.castAdd 2)) ∧
      (∀ a, (∀ i, src i ≠ a) → place a = a.castAdd 4) ∧
      [caller ((1 : Fin 2).natAdd 142081),place (src ((1 : Fin 2).natAdd 142081)),extra 2,extra 3].Nodup := by
  classical
  intro caller extra
  let ctrl (j : Fin 2) := src (j.natAdd 142081)
  let f (a : Fin T) := if a = ctrl 0 then extra 0 else if a = ctrl 1 then extra 1 else a.castAdd 4
  have apart (i : Fin T) (j : Fin 4) : i.castAdd 4 ≠ extra j := by
    intro e
    have h := congrArg Fin.val e
    change i.val = T+j.val at h
    omega
  have injective : Function.Injective f := by
    intro a b eq
    unfold f at eq
    split_ifs at eq <;> first
      | exact (Fin.castAddEmb 4).injective eq
      | exact False.elim (apart _ _ eq)
      | exact False.elim (apart _ _ eq.symm)
      | exact False.elim ((by decide : (0 : Fin 4) ≠ 1) (extra.injective eq))
      | exact False.elim ((by decide : (1 : Fin 4) ≠ 0) (extra.injective eq))
      | solve_by_elim [Eq.trans,Eq.symm]
  let place : Fin T ↪ Fin (T+4) := ⟨f,injective⟩
  have counters (j : Fin 2) : place (src (j.natAdd 142081)) = extra (j.castAdd 2) := by
    fin_cases j <;> simp [place,f,ctrl,src.injective.eq_iff]
  refine ⟨place,?_,counters,?_,?_⟩
  · intro i
    have off (j : Fin 2) : src (i.castAdd 2) ≠ ctrl j := src.injective.ne (by
      intro e
      have h := congrArg Fin.val e
      change i.val = 142081+j.val at h
      omega)
    simp [place,f,off,caller]
  · intro a away
    simp [place,f,ctrl,(away _).symm]
  · rw [counters]
    simp [List.nodup_cons,caller,apart,extra.injective.eq_iff]

/-- Extend the child to a larger host. Only the original private tapes need
to match its seed, so the external caller controls can carry arbitrary padding. -/
private theorem placeOnCaller {P U : Type} {T H Q V price : ℕ} {reserve effect}
    {body : P → Pr P T Q prime U} {code src dst seed}
    (child : PackedPieceHandoffWithReserve cleanupWeight reserve V effect body code src dst seed price)
    (place : Fin T ↪ Fin H) (initial : Stacks H prime)
    (loaded : ∀ j, (∀ i, src i ≠ j) → initial.L (place j) = seed.L j ∧ initial.R (place j) = seed.R j) :
    PackedPieceHandoffWithReserve cleanupWeight reserve V effect (fun f => embProg place id (body f))
      (embProg place id code) (src.trans place) (dst.trans place) initial price := by
  intro x u S words fresh
  obtain ⟨v,D,n,y,run,paid,user,out,action⟩ := child x (embDn place u) (embStk place S)
    (words.next place src (fun _ => rfl) (fun _ => rfl)) (by
      intro j off
      have h := fresh (place j) (fun i => place.injective.ne (off i))
      exact ⟨h.1.trans (loaded j off).1,h.2.trans (loaded j off).2⟩)
  obtain ⟨z,F,exec,_,same,view,frame⟩ := exec_emb (body' := fun f => embProg place id (body f))
    place.injective (ι := id) (fun _ => rfl) run u rfl S rfl
  rw [← view] at paid out
  exact ⟨z,F,n,y,exec,placedCleanup_cost_le place S F cleanupWeight _ _ frame paid,
    same.trans user,⟨out.left,out.right,out.controls⟩,action⟩

/-- Allocate and seed the four private entry tapes once for the entire input family. -/
theorem packedChildWithPrivateCounters {Config P U : Type} {T Q k : ℕ}
    (body : P → Pr P T Q prime U) (code : Pr P T Q prime U) (src dst : Fin (142081+2) ↪ Fin T)
    (words : Config → Fin k → List (Fin (prime+4))) (V : Config → ℕ) (positive : ∀ c, 0 < V c)
    (seed : Config → Stacks T prime) (load : LoadsPackedSeed words V seed) :
    ∃ (host : P → Pr P (T+4) Q prime U), ∃ program out initial, LoadsPackedSeed words V initial ∧
    ∀ c effect price, PackedPieceHandoffWithReserve cleanupWeight (fun l r => ∑ j, cleanupWeight (l j) (r j))
      (V c) effect body code src dst (seed c) price →
      PackedPieceHandoffWithCharge cleanupWeight (V c) effect host program (src.trans (Fin.castAddEmb 4))
        out (initial c) (price+10*(V c).size+22) := by
  let caller := src.trans (Fin.castAddEmb 4)
  let extra := Fin.natAddEmb T (m := 4)
  obtain ⟨place,owners,counters,privatePorts,ports⟩ := privateCounterPlacement src
  let host := fun f => embProg place id (body f)
  let stock : Stacks 4 prime := ⟨[],[],fun _ => [separator],fun _ => []⟩
  obtain ⟨program,run⟩ := runWithPrivateCounters host caller (src.trans place) (dst.trans place)
    (extra 2) (extra 3) owners ports (embProg place id code)
  refine ⟨host,program,dst.trans place,_,load.join (LoadsPackedSeed.fixed words V positive stock),?_⟩
  intro c effect price child x u S input fresh
  have stockAt (j : Fin 4) : S.L (extra j) = [separator] ∧ S.R (extra j) = [] := by
    have h := fresh (extra j) (fun i eq => by
      have a := congrArg Fin.val eq
      change (src i).val = T+j.val at a
      omega)
    simpa [extra,adjacentStageStacks,stock] using h
  have loaded j (off : ∀ i, src i ≠ j) :
      S.L (place j) = (seed c).L j ∧ S.R (place j) = (seed c).R j := by
    rw [privatePorts j off]
    have h := fresh (j.castAdd 4) (fun i eq => off i ((Fin.castAddEmb 4).injective eq))
    simpa [adjacentStageStacks] using h
  exact run (V c) effect S price (placeOnCaller child place S loaded) x u S input
    (fun j => by simpa only [Function.Embedding.trans_apply,counters] using stockAt (j.castAdd 2))
    (stockAt 2).2 (stockAt 3).2 (fun _ _ => ⟨rfl,rfl⟩)

end IntegerMultBounds.MathlibTM2.M6.BitNode
