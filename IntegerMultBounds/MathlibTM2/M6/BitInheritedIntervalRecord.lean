module

public import IntegerMultBounds.MathlibTM2.M6.BitScheduledIdleInterval
public import IntegerMultBounds.MathlibTM2.M6.BitWorkerIntervalRecord

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open Node Mult.PhaseCellToeplitz RecursiveInterchangeLayout
open Shared50ModularControl (prime)

private theorem split_ne_front {a t n : ℕ} (j : Fin t) (i : Fin a) :
    (j.natAdd a).castAdd n ≠ (i.castAdd t).castAdd n := by
  intro eq
  have h := congrArg Fin.val eq
  change a+j.val = i.val at h
  omega

private theorem split_ne_private {a t n : ℕ} (j : Fin t) (i : Fin n) :
    (j.natAdd a).castAdd n ≠ i.natAdd (a+t) := by
  intro eq
  have h := congrArg Fin.val eq
  change a+j.val = a+t+i.val at h
  omega

/-- Split and rejoin the trailing rows of an inherited interval directly from the caller's
payload, paying the row continuation once and clearing its private tapes. -/
theorem inheritedIntervalRecordFamily {P U : Type} {M N Q : ℕ}
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    {body : P → Pr P N Q prime U} {code} {src dst : Fin (142081+2) ↪ Fin N} :
    let T := intervalSplitTapes
    let H := 142082+T+N
    let split : Pr Empty T Q prime U := intervalPrepare.seq (foreign (liftQ (CyclicRowNormalized.splitProgram 142080 prime) capacity))
    ∀ (place : Fin H ↪ Fin M),
    let caller := ((Fin.natAddEmb 142082 (m := T)).trans (Fin.castAddEmb N)).trans place
    ∀ (payload tmp count saved : Fin M), [count,caller 0,payload,saved,tmp].Nodup →
    (∀ i, place i ≠ payload ∧ place i ≠ tmp ∧ place i ≠ count ∧ place i ≠ saved) →
    ∃ (host : Empty ⊕ P → Pr (Empty ⊕ P) M Q prime U) (program : Pr (Empty ⊕ P) M Q prime U),
    ∀ (lane : Descriptor) {price : ℕ} (seed : Stacks N prime), 0 < volume prime lane →
    PackedPieceHandoffWithCharge cleanupWeight (volume prime lane)
      (fun x y => ∀ r : Fin 142080, y r.castSucc = Shared50RecursiveNodeRows.transpose (one_dvd lane.rows) (x r.castSucc)) body code src dst seed price →
    let V := volume prime lane
    let wide := {lane with afterD := lane.afterD*142080}
    ∀ (word : Fin (volume prime wide) → ZMod 2) (u : HS M Q prime U) (S : Stacks M prime),
      RecordPayload payload (fun _ => blank) 0 word S → S.R count = [] → S.R saved = [] → S.L tmp = [] → S.R tmp = [] →
      (∀ i, S.L (caller i) = [] ∧ S.R (caller i) = []) →
      (∀ i : Fin 142082, let j := place ((i.castAdd T).castAdd N)
        S.L j = [] ∧ S.R j = []) →
      (∀ i : Fin N, let j := place (i.natAdd (142082+T))
        S.L j = seed.L i ∧ S.R j = seed.R i) →
      let changed := Shared50RecursiveNodeRows.transpose (one_dvd wide.rows) word
      let work := List.ofFn place
      ∃ z F n, Exec host program (mk u S) n (mk z F) ∧ z.user = u.user ∧
        RecordPayload payload (fun _ => blank) 0 changed F ∧
        (∀ js : List _, js.Nodup → n+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js S+
          (tapeCharge cleanupWeight work S+(10*(V*142080)+10)+
          (1+6*Fast.Main.mnProgPush split)*((149*(T+5)+5)*(V*142080)+24)+
          (142081*(8*V+10+2*V)+1+price)+13*(149*(V*142080)*(T+5)+6)+18*(V*142080)+23)) ∧
        (∀ i, F.L (place i) = [] ∧ F.R (place i) = []) ∧
        ∀ j, j ≠ payload → (∀ i, place i ≠ j) → F.L j = S.L j ∧ F.R j = S.R j := by
  intro T H split place caller payload tmp count saved apart off
  have distinct := apart
  regs_ne distinct
  obtain ⟨inner,worker,returned,target,run⟩ := inheritedIntervalFamily (body := body) (code := code) (src := src) (dst := dst) capacity
  let host := fun j => embProg place id (inner j)
  let bank := returned.trans place
  have shared : bank 0 = caller 0 := congrArg place target
  let program := (loadCompactWord payload tmp (caller 0)).seq (embProg place id worker)
  let work := List.ofFn place
  have unique : work.Nodup := List.nodup_ofFn.mpr place.injective
  have mem (j) : j ∈ work ↔ ∃ i, place i = j := List.mem_ofFn
  let write : Pr (Empty ⊕ P) M Q prime U := (loadCompactWord (bank 0) tmp count).seq
    (((usub count payload tmp).seq (movePrefix count (bank 0) payload saved tmp)).seq (bclear count))
  refine ⟨host,program.seq (write.seq (clearWorkTapes work)),?_⟩
  intro lane price seed positive child V wide word u S before hc hs hl hr empty fresh prepared changed _
  have size : V*142080 = volume prime wide := by simp [V,wide,volume,Nat.mul_assoc]
  let input := fun k => word (Fin.cast size k)
  have read : WordAtZero input (S.L payload) (S.R payload) := by
    have raw : WordAtZero word (S.L payload) (S.R payload) := by
      intro k
      rw [← encodedOwnerCell]
      simpa only [sub_zero,List.map_ofFn] using before k
    have transport {m n : ℕ} (h : m = n) (x : Fin n → ZMod 2) {l r} :
        WordAtZero x l r → WordAtZero (fun k => x (k.cast h)) l r := by subst n; exact id
    exact transport size word raw
  obtain ⟨v,vu,load⟩ := loadCompactWord_exec host payload tmp (caller 0)
    (by simp [‹payload ≠ tmp›]; exact ⟨(off _).1.symm,(off _).2.1.symm⟩) input u S read hl hr
  let xs := List.ofFn (SparseRoleCircuit.encode (a := prime) ∘ input)
  let D := {S with R := Function.update S.R (caller 0) (xs ++ S.R (caller 0))}
  obtain ⟨y,E,k,ran,paid,same,result⟩ := run lane seed positive child word (embDn place v) (embStk place D)
    (by change D.R (caller 0) = _; rw [show D.R (caller 0) = xs ++ S.R (caller 0) from Function.update_self ..,(empty 0).2,List.append_nil]; rfl) (fun i => (empty i).1)
    (fun i ne => (Function.update_of_ne (caller.injective.ne ne) ..).trans (empty i).2)
    (fun i => ⟨(fresh i).1,(Function.update_of_ne (place.injective.ne (split_ne_front 0 i)).symm ..).trans (fresh i).2⟩)
    (fun i => ⟨(prepared i).1,(Function.update_of_ne (place.injective.ne (split_ne_private 0 i)).symm ..).trans (prepared i).2⟩)
  obtain ⟨z,F,execute,_,user,view,frame⟩ := exec_emb (body' := host) (ι := id) place.injective
    (fun _ => rfl) ran v rfl D rfl
  subst E
  have outside j (away : ∀ i, place i ≠ j) : F.L j = S.L j ∧ F.R j = S.R j :=
    ⟨(frame j away).1,(frame j away).2.trans (Function.update_of_ne (away _).symm ..)⟩
  have original : RecordPayload payload (fun _ => blank) 0 word F := by
    have h := outside payload (fun i => (off i).1)
    intro i
    simpa only [h.1,h.2] using before i
  have newRecord := intervalOwnerPayload bank F _ _ result
  have merged := castPayload size (bank 0) F changed newRecord
  have temp := outside tmp (fun i => (off i).2.1)
  let fee := (1+6*Fast.Main.mnProgPush split)*((149*(T+5)+5)*(V*142080)+24)
  let handoff := 142081*(8*V+10+2*V)+1+price
  let merge := 13*(149*(V*142080)*(T+5)+6)
  change ∀ js, js.Nodup → k + tapeCharge cleanupWeight js (embStk place F) ≤
    tapeCharge cleanupWeight js (embStk place D)+fee+handoff+merge at paid
  have localBill js h := (paid js h).trans_eq (by
    exact (congrArg (·+merge) (Nat.add_assoc _ fee handoff)).trans (Nat.add_assoc _ (fee+handoff) merge))
  have charge := placedCleanup_cost_le place D F cleanupWeight k _ frame localBill work unique
  have copy := prependedWordCharge S (caller 0) xs work unique
  change tapeCharge cleanupWeight work D ≤ tapeCharge cleanupWeight work S+2*xs.length at copy
  simp only [xs,List.length_ofFn] at copy
  obtain ⟨last,G,n,done,cost,zu,out,lengths,clean,keep⟩ := returnIdleBankWithStock_exec host
    (src := bank 0) (by rw [shared]; exact apart)
    work unique ((mem _).2 ⟨_,rfl⟩) (fun h => by obtain ⟨i,e⟩ := (mem _).1 h; exact (off i).1 e)
    word changed z F original merged ((outside count (fun i => (off i).2.2.1)).2.trans hc)
    ((outside saved (fun i => (off i).2.2.2)).2.trans hs) (temp.1.trans hl) (temp.2.trans hr)
  have frameOut j (ne : j ≠ payload) (away : ∀ i, place i ≠ j) :
      G.L j = S.L j ∧ G.R j = S.R j := by
    have h := keep j ne (fun h => by obtain ⟨i,e⟩ := (mem _).1 h; exact away i e)
    exact ⟨h.1.trans (outside j away).1,h.2.trans (outside j away).2⟩
  refine ⟨last,G,_,(load.seq execute).seq done,zu.trans (user.trans (same.trans vu)),out,?_,
    fun i => clean _ ((mem _).2 ⟨i,rfl⟩),frameOut⟩
  intro js distinctPorts
  have weight j : cleanupWeight (G.L j) (G.R j) ≤ cleanupWeight (S.L j) (S.R j) := by
    by_cases hit : j ∈ work
    · obtain ⟨hl,hr⟩ := clean j hit
      simp [cleanupWeight,hl,hr]
    · have away i (eq : place i = j) := hit ((mem j).2 ⟨i,eq⟩)
      by_cases owner : j = payload
      · have h := lengths j
        have f := outside j away
        rw [f.1,f.2] at h
        unfold cleanupWeight
        omega
      · obtain ⟨l,r⟩ := frameOut j owner away
        rw [l,r]
  have shrink : tapeCharge cleanupWeight js G ≤ tapeCharge cleanupWeight js S := by
    induction js with
    | nil => exact le_rfl
    | cons j js ih => exact Nat.add_le_add (weight j) (ih distinctPorts.tail)
  change n ≤ 18*volume prime wide+23+tapeCharge cleanupWeight work F at cost
  rw [← size] at cost
  change 8*(V*142080)+10+k+n+tapeCharge cleanupWeight js G ≤ tapeCharge cleanupWeight js S+
    (tapeCharge cleanupWeight work S+(10*(V*142080)+10)+fee+handoff+merge+18*(V*142080)+23)
  clear localBill paid
  omega

theorem inheritedIntervalRecordClean {P U : Type} {M N Q price : ℕ} (lane : Descriptor)
    (positive : 0 < volume prime lane)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    {body : P → Pr P N Q prime U} {code} {src dst : Fin (142081+2) ↪ Fin N} {seed : Stacks N prime}
    (child : PackedPieceHandoffWithCharge cleanupWeight (volume prime lane)
      (fun x y => ∀ r : Fin 142080, y r.castSucc = Shared50RecursiveNodeRows.transpose (one_dvd lane.rows) (x r.castSucc)) body code src dst seed price) :
    let T := intervalSplitTapes
    let H := 142082+T+N
    let split : Pr Empty T Q prime U := intervalPrepare.seq (foreign (liftQ (CyclicRowNormalized.splitProgram 142080 prime) capacity))
    ∀ (place : Fin H ↪ Fin M),
    let caller := ((Fin.natAddEmb 142082 (m := T)).trans (Fin.castAddEmb N)).trans place
    let V := volume prime lane
    ∀ (payload tmp count saved : Fin M), [count,caller 0,payload,saved,tmp].Nodup →
    (∀ i, place i ≠ payload ∧ place i ≠ tmp ∧ place i ≠ count ∧ place i ≠ saved) →
    ∃ (host : Empty ⊕ P → Pr (Empty ⊕ P) M Q prime U) (program : Pr (Empty ⊕ P) M Q prime U),
    let wide := {lane with afterD := lane.afterD*142080}
    ∀ (word : Fin (volume prime wide) → ZMod 2) (u : HS M Q prime U) (S : Stacks M prime),
      RecordPayload payload (fun _ => blank) 0 word S → S.R count = [] → S.R saved = [] → S.L tmp = [] → S.R tmp = [] →
      (∀ i, S.L (caller i) = [] ∧ S.R (caller i) = []) →
      (∀ i : Fin 142082, let j := place ((i.castAdd T).castAdd N)
        S.L j = [] ∧ S.R j = []) →
      (∀ i : Fin N, let j := place (i.natAdd (142082+T))
        S.L j = seed.L i ∧ S.R j = seed.R i) →
      let changed := Shared50RecursiveNodeRows.transpose (one_dvd wide.rows) word
      let work := List.ofFn place
      ∃ z F n, Exec host program (mk u S) n (mk z F) ∧ z.user = u.user ∧
        RecordPayload payload (fun _ => blank) 0 changed F ∧
        (∀ js : List _, js.Nodup → n+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js S+
          (tapeCharge cleanupWeight work S+(10*(V*142080)+10)+
          (1+6*Fast.Main.mnProgPush split)*((149*(T+5)+5)*(V*142080)+24)+
          (142081*(8*V+10+2*V)+1+price)+13*(149*(V*142080)*(T+5)+6)+18*(V*142080)+23)) ∧
        (∀ i, F.L (place i) = [] ∧ F.R (place i) = []) ∧
        ∀ j, j ≠ payload → (∀ i, place i ≠ j) → F.L j = S.L j ∧ F.R j = S.R j := by
  intro T H split place caller V payload tmp count saved apart off
  obtain ⟨host,prog,run⟩ := inheritedIntervalRecordFamily (body := body) (code := code)
    (src := src) (dst := dst) capacity place payload tmp count saved apart off
  exact ⟨host,prog,run lane seed positive child⟩

/-- Install a blank-seeded row continuation on the inherited idle caller's 72-tape
directory. The recursive price occurs once; the rest is linear in the lane volume. -/
theorem inheritedIntervalEntryFamily {P U : Type} {N Q : ℕ}
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    {body : P → Pr P N Q prime U} {code : Pr P N Q prime U} {src dst : Fin (142081+2) ↪ Fin N} :
    let T := intervalSplitTapes
    let H := 142082+T+N
    ∃ table : Option (Empty ⊕ P) → Pr (Option (Empty ⊕ P)) (72+H) Q prime U,
    ∀ (lane : Descriptor) {price : ℕ} (seed : Stacks N prime), (∀ i, seed.L i = [] ∧ seed.R i = []) →
    0 < volume prime lane →
    PackedPieceHandoffWithCharge cleanupWeight (volume prime lane)
      (fun x y => ∀ r : Fin 142080, y r.castSucc = Shared50RecursiveNodeRows.transpose
        (one_dvd lane.rows) (x r.castSucc)) body code src dst seed price →
    let V := volume prime lane
    let split : Pr Empty T Q prime U := intervalPrepare.seq
      (foreign (liftQ (CyclicRowNormalized.splitProgram 142080 prime) capacity))
    let budget := 4*H+(10*(V*142080)+10)+
      (1+6*Fast.Main.mnProgPush split)*((149*(T+5)+5)*(V*142080)+24)+
      (142081*(8*V+10+2*V)+1+price)+13*(149*(V*142080)*(T+5)+6)+18*(V*142080)+23
    ∀ a W cut, IntervalWorkerExec table none lane a W budget cut := by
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
  let idPort := Function.Embedding.refl (Fin (72+H))
  let table (j : Option (Empty ⊕ P)) := j.elim (embProg idPort some prog) (fun f => embProg idPort some (host f))
  refine ⟨table,?_⟩
  intro lane price seed blankSeed positive child V split budget a W cut word u S _ _ _ _ _ stored _ tmpL scratch empty
  obtain ⟨z,F,n,exec,user,out,paid,clean,frame⟩ := run lane seed positive child word u S stored
    (scratch 60 (by decide) (by decide)) (scratch 61 (by decide) (by decide)) tmpL
    (scratch 59 (by decide) (by decide)) (fun i => empty _) (fun i => empty _)
    (fun i => ⟨(empty _).1.trans (blankSeed i).1.symm,(empty _).2.trans (blankSeed i).2.symm⟩)
  obtain ⟨y,G,called,_,same,view,_⟩ := exec_emb idPort.injective (body' := table) (ι := some)
    (fun _ => rfl) exec u (by cases u; simp [idPort,embDn,Function.comp_def]) S rfl
  change G = F at view
  subst G
  have stock : tapeCharge cleanupWeight (List.ofFn place) S = 4*H := by
    unfold tapeCharge
    rw [List.map_ofFn]
    have constant (i : Fin H) : cleanupWeight (S.L (place i)) (S.R (place i)) = 4 := by
      simp [cleanupWeight,(empty i).1,(empty i).2,place]
    simp only [Function.comp_def,constant,List.ofFn_const,List.sum_replicate_nat,Nat.mul_comm]
  refine ⟨y,F,n,called,?_,same.trans user,out,?_⟩
  · intro js nd
    simpa only [stock] using paid js nd
  intro j ne
  by_cases inside : ∃ i, place i = j
  · obtain ⟨i,rfl⟩ := inside
    exact ⟨(clean i).1.trans (empty i).1.symm,(clean i).2.trans (empty i).2.symm⟩
  · exact frame j ne (fun i eq => inside ⟨i,eq⟩)

theorem inheritedIntervalEntry {P U : Type} {N Q price : ℕ} (lane : Descriptor)
    (positive : 0 < volume prime lane)
    (capacity : let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q)
    {body : P → Pr P N Q prime U} {code src dst seed}
    (blankSeed : ∀ i, seed.L i = [] ∧ seed.R i = [])
    (child : PackedPieceHandoffWithCharge cleanupWeight (volume prime lane)
      (fun x y => ∀ r : Fin 142080, y r.castSucc = Shared50RecursiveNodeRows.transpose
        (one_dvd lane.rows) (x r.castSucc)) body code src dst seed price) :
    let T := intervalSplitTapes
    let H := 142082+T+N
    let V := volume prime lane
    let split : Pr Empty T Q prime U := intervalPrepare.seq
      (foreign (liftQ (CyclicRowNormalized.splitProgram 142080 prime) capacity))
    let budget := 4*H+(10*(V*142080)+10)+
      (1+6*Fast.Main.mnProgPush split)*((149*(T+5)+5)*(V*142080)+24)+
      (142081*(8*V+10+2*V)+1+price)+13*(149*(V*142080)*(T+5)+6)+18*(V*142080)+23
    ∃ table : Option (Empty ⊕ P) → Pr (Option (Empty ⊕ P)) (72+H) Q prime U,
      ∀ a W cut, IntervalWorkerExec table none lane a W budget cut := by
  obtain ⟨table,run⟩ := inheritedIntervalEntryFamily (body := body) (code := code)
    (src := src) (dst := dst) capacity
  exact ⟨table,run lane seed blankSeed positive child⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
