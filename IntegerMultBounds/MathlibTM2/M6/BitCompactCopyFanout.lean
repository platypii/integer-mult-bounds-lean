module

public import IntegerMultBounds.MathlibTM2.M6.BitCopyOwnerFrame

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)

/-- Restore a compact helper after a COPY window. The two new scratch tapes return
empty, and the next window inherits a helper of weight exactly twice its volume plus four. -/
theorem compactCopyFanout {T Q k V : ℕ} {P U : Type} (body : P → Pr P T Q prime U)
    (code : Pr P T Q prime U) (fan : Fin (k+2) ↪ Fin T) (helper : Fin k) :
    let place := Fin.castAddEmb 2 (n := T)
    let host := fun j => embProg place id (body j)
    let src := fan (helper.castAdd 2)
    let tmp := (0 : Fin 2).natAdd T
    let buf := (1 : Fin 2).natAdd T
    let full := fan.trans place
    ∀ (u : HS (T+2) Q prime U) (S : Stacks (T+2) prime) price
      (out : Fin k → Fin V → ZMod 2),
    (∀ j : Fin 2, S.L (j.natAdd T) = [] ∧ S.R (j.natAdd T) = []) →
    (∃ z D n, Exec body code (mk (embDn place u) (embStk place S)) n (mk z D) ∧
      z.user = u.user ∧ CleanupBound (embStk place S) D n
        (price+3*cleanupWeight (S.L (place src)) (S.R (place src))) ∧ HelperFan fan out D) →
    ∃ z F n, Exec host ((embProg place id code).seq (compactOwner (place src) tmp buf))
      (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n (price+4*cleanupWeight (S.L (place src)) (S.R (place src))+14*V+19) ∧
      HelperFan full out F ∧ cleanupWeight (F.L (place src)) (F.R (place src)) = 2*V+4 ∧
      ∀ j : Fin 2, F.L (j.natAdd T) = [] ∧ F.R (j.natAdd T) = [] := by
  intro place host src tmp buf full u S price out empty window
  obtain ⟨v,D,n,run,same,paid,live⟩ := window
  obtain ⟨w,E,exec,_,wu,view,frame⟩ := exec_emb (body' := host) (ι := id) place.injective
    (fun _ => rfl) run u rfl S rfl
  subst D
  have apart (i : Fin T) (j : Fin 2) : place i ≠ j.natAdd T := by
    intro eq
    have h := congrArg Fin.val eq
    change i.val = T+j.val at h
    omega
  have scratch j := And.intro ((frame _ (fun i => apart i j)).1.trans (empty j).1)
    ((frame _ (fun i => apart i j)).2.trans (empty j).2)
  have represented : HelperFan full out E := live
  have word : WordAtZero (out helper) (E.L (place src)) (E.R (place src)) := by
    intro j
    rw [← encodedOwnerCell]
    simpa only [sub_zero,full,src,Function.Embedding.trans_apply] using fanPayload represented helper j
  have regs : [place src,tmp,buf].Nodup := by
    simp [List.nodup_cons,tmp,buf,apart,Fin.natAdd_inj]
  obtain ⟨z,user,finish⟩ := compactOwner_exec host (place src) tmp buf regs (out helper) w E word
    (scratch 0).1 (scratch 0).2 (scratch 1).2
  let xs := List.ofFn fun i => SparseRoleCircuit.encode (a := prime) (out helper i)
  let F := {E with L := Function.update E.L (place src) [], R := Function.update E.R (place src) xs}
  have keep j (ne : j ≠ place src) : F.L j = E.L j ∧ F.R j = E.R j := by simp [F,ne]
  have l : F.L (place src) = [] := Function.update_self ..
  have r : F.R (place src) = xs := Function.update_self ..
  refine ⟨z,F,_,exec.seq finish,user.trans (wu.trans same),?_,?_,?_,?_⟩
  · have cost := compactCharge (place src) S E xs (CleanupBound.place place frame paid)
    simpa only [xs,List.length_ofFn,Nat.add_assoc,Nat.succ_mul, Nat.one_mul] using cost
  · have restored := fanUpdate helper (out helper) represented (F := F) (by
      intro j
      change readAt blank (F.L (place src)) (F.R (place src)) _ = _
      rw [l,r,sub_zero,encodedOwnerCell,readAt_nil_left,putWord_blank_zero])
      (fun j ne => keep _ (full.injective.ne ne))
    simpa only [Function.update_eq_self] using restored
  · simp [l,r,xs,cleanupWeight]
  · intro j
    obtain ⟨hl,hr⟩ := keep _ (apart src j).symm
    exact ⟨hl.trans (scratch j).1,hr.trans (scratch j).2⟩


/-- Materialize each returned owner word. A single amortized estimate for the
preceding computation pays for its final stacks, even across the whole bank. -/
theorem compactReturnedOwners {T Q k : ℕ} {P U : Type} (body : P → Pr P T Q prime U)
    (fan : Fin (k+2) ↪ Fin T) (tmp buf : Fin T)
    (regs : ∀ i : Fin k, [fan (i.castAdd 2),tmp,buf].Nodup)
    (owners : List (Fin k)) (distinct : owners.Nodup) :
    let port := fun i : Fin k => fan (i.castAdd 2)
    let code := owners.foldr (fun i tail => (compactOwner (port i) tmp buf).seq tail) (.act .done)
    ∀ {V} (x : Fin k → Fin V → ZMod 2) u (S D : Stacks T prime) steps price stock,
      CleanupBound S D steps price → HelperFan fan x D →
      (∀ i ∈ owners, cleanupWeight (S.L (port i)) (S.R (port i)) ≤ stock) →
      D.L tmp = [] → D.R tmp = [] → D.R buf = [] →
      ∃ z F n, Exec body code (mk u D) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F (steps+n) (price+owners.length*(stock+14*V+19)+1) ∧ HelperFan fan x F ∧
        (∀ i ∈ owners, F.L (port i) = [] ∧ F.R (port i) = List.ofFn (fun j => SparseRoleCircuit.encode (x i j))) ∧
        ∀ j, (∀ i ∈ owners, port i ≠ j) → F.L j = D.L j ∧ F.R j = D.R j := by
  induction owners with
  | nil =>
    intro port code V x u S D steps price stock cost live _ _ _ _
    refine ⟨u,D,1,Exec.act ..,rfl,?_,live,by simp,fun _ _ => ⟨rfl,rfl⟩⟩
    intro js nd
    have h := cost js nd
    simp only [List.length_nil,Nat.zero_mul,Nat.add_zero]
    omega
  | cons i is ih =>
    intro port code V x u S D steps price stock paid live bounded tl tr br
    let j := port i
    have word : WordAtZero (x i) (D.L j) (D.R j) := by
      intro h
      simpa only [encodedOwnerCell,sub_zero] using fanPayload live i h
    obtain ⟨v,same,run⟩ := compactOwner_exec body j tmp buf (regs i) (x i) u D word tl tr br
    let xs := List.ofFn fun l => SparseRoleCircuit.encode (a := prime) (x i l)
    let E := {D with L := Function.update D.L j [], R := Function.update D.R j xs}
    have l : E.L j = [] := Function.update_self ..
    have r : E.R j = xs := Function.update_self ..
    have held h (off : h ≠ j) : E.L h = D.L h ∧ E.R h = D.R h := by simp [E,off]
    have next : HelperFan fan x E := by
      have update := fanUpdate i (x i) live (F := E) (by
        intro z
        change readAt blank (E.L j) (E.R j) _ = _
        rw [l,r,sub_zero,encodedOwnerCell,readAt_nil_left,putWord_blank_zero])
        (fun a ne => held _ (fan.injective.ne ne))
      simpa only [Function.update_eq_self] using update
    have bill := compactCharge j S D xs paid
    simp only [xs,List.length_ofFn] at bill
    have separate := regs i
    change [j,tmp,buf].Nodup at separate
    regs_ne separate
    obtain ⟨z,F,n,rest,user,cost,done,packed,frame⟩ := ih distinct.of_cons x v S E _ _ stock bill next
      (fun h mem => bounded h (List.mem_cons_of_mem _ mem))
      ((held tmp ‹j ≠ tmp›.symm).1.trans tl) ((held tmp ‹j ≠ tmp›.symm).2.trans tr)
      ((held buf ‹j ≠ buf›.symm).2.trans br)
    refine ⟨z,F,_,run.seq rest,user.trans same,?_,done,?_,?_⟩
    · intro js nd
      have h := cost js nd
      have cap := bounded i List.mem_cons_self
      change cleanupWeight (S.L j) (S.R j) ≤ stock at cap
      rw [List.length_cons, Nat.add_mul is.length 1, Nat.one_mul]
      omega
    · intro a mem
      rcases List.mem_cons.mp mem with rfl | tail
      · obtain ⟨ll,rr⟩ := frame j (fun b hb => fan.injective.ne ((Fin.castAddEmb 2).injective.ne
          (fun eq => distinct.notMem (eq ▸ hb))))
        exact ⟨ll.trans l,rr.trans r⟩
      · exact packed a tail
    · intro h off
      obtain ⟨ll,rr⟩ := frame h (fun b hb => off b (List.mem_cons_of_mem _ hb))
      obtain ⟨hl,hr⟩ := held h (off i List.mem_cons_self).symm
      exact ⟨ll.trans hl,rr.trans hr⟩

/-- Release a phase's private tapes after a charged execution. Initially empty
workspace costs four units per tape, independently of the recursive work. -/
theorem releaseWindowBank {G Z Q k : ℕ} {P U : Type} (host : P → Pr P Z Q prime U)
    (arena : Fin G ↪ Fin Z) (fan : Fin k ↪ Fin G) :
    ∃ release : Pr P Z Q prime U, ∀ u (S D : Stacks Z prime) steps price,
      CleanupBound S D steps price →
      (∀ i, (∀ h, fan h ≠ i) → S.L (arena i) = [] ∧ S.R (arena i) = []) →
      (∀ l, (∀ i, arena i ≠ l) → D.L l = S.L l ∧ D.R l = S.R l) →
      ∃ z F t, Exec host release (mk u D) t (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F (steps+t) (price+4*G+1) ∧
        (∀ h, F.L (arena (fan h)) = D.L (arena (fan h)) ∧ F.R (arena (fan h)) = D.R (arena (fan h))) ∧
        ∀ l, (∀ h, arena (fan h) ≠ l) → F.L l = S.L l ∧ F.R l = S.R l := by
  classical
  let slots := ((List.finRange G).filter (fun l => ∀ i, fan i ≠ l)).map arena
  have unique : slots.Nodup := ((List.nodup_finRange G).filter _).map arena.injective
  have member (l) : l ∈ slots ↔ ∃ i, (∀ h, fan h ≠ i) ∧ arena i = l := by simp [slots]
  refine ⟨clearWorkTapes slots,?_⟩
  intro u S D steps price paid empty frame
  obtain ⟨z,user,exec⟩ := clearWorkTapes_exec host slots unique u D
  let F := {D with L := fun l => if l ∈ slots then [] else D.L l, R := fun l => if l ∈ slots then [] else D.R l}
  have clean l (hit : l ∈ slots) : F.L l = [] ∧ F.R l = [] := by simp [F,hit]
  have keep l (miss : l ∉ slots) : F.L l = D.L l ∧ F.R l = D.R l := by simp [F,miss]
  have initial l (hit : l ∈ slots) : S.L l = [] ∧ S.R l = [] := by
    obtain ⟨i,priv,rfl⟩ := (member l).mp hit
    exact empty i priv
  have size : slots.length ≤ G := by simpa only [slots,List.length_map,List.length_finRange] using
    (List.length_filter_le (fun l : Fin G => decide (∀ h, fan h ≠ l)) (List.finRange G))
  have stock : tapeCharge cleanupWeight slots S = 4*slots.length := by
    unfold tapeCharge
    rw [List.map_congr_left (g := fun _ => 4) (fun l h => by simp [cleanupWeight,(initial l h).1,(initial l h).2])]
    simp [List.map_const',Nat.mul_comm]
  have total := cleanupBound_clearBank slots unique paid (Nat.le_refl (tapeCharge cleanupWeight slots D+1))
    (F := F) clean (fun l => by by_cases hit : l ∈ slots <;> simp [F,hit])
  refine ⟨z,F,_,exec,user,?_,?_,?_⟩
  · intro js nd
    apply (total js nd).trans
    rw [stock]
    exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4 size) _) 1) _
  · intro h
    apply keep
    intro hit
    obtain ⟨i,off,eq⟩ := (member _).mp hit
    exact off h (arena.injective eq).symm
  · intro l off
    by_cases hit : l ∈ slots
    · exact ⟨(clean l hit).1.trans (initial l hit).1.symm,(clean l hit).2.trans (initial l hit).2.symm⟩
    · have away i : arena i ≠ l := by
        rintro rfl
        exact hit ((member _).mpr ⟨i,fun h eq => off h (congrArg arena eq),rfl⟩)
      exact ⟨(keep l hit).1.trans (frame l away).1,(keep l hit).2.trans (frame l away).2⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
