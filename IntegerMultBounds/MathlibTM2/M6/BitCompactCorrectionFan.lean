module

public import IntegerMultBounds.MathlibTM2.M6.BitCorrectionSchedule
public import IntegerMultBounds.MathlibTM2.M6.BitCompactCopyFanout

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover Cover.Fallback
open Matrix AffineFieldCoordinates IntegerMultBounds.Swap.Modular
open Shared50ModularControl (prime)
local instance (w : ℕ) : NeZero (prime^w) := ⟨(pow_pos Shared50ModularControl.prime_prime.pos _).ne'⟩

/-- Apply the stage correction and materialize only its affected owner words.
Every owner then satisfies the input bound of the restored stage. -/
theorem compactCorrectionFan [M8.Machine.Net] (n : Fin 9) (atExit : Bool) :
    ∃ states space : ℕ, ∀ {P U : Type} {T K Q : ℕ}
      (body : P → Pr P (T+(24+K)) Q prime U) (place : Fin (rowSwapBlock.tapes+35) ↪ Fin T)
      (fan : Fin (142081+2) ↪ Fin T) (caller : Fin 6 ↪ Fin T),
      let slots := activeCorrectionOwners n atExit
      let owners := slots.trans ((Fin.castAddEmb 2).trans fan)
      states ≤ Q → space ≤ K → (∀ i j, place i ≠ caller j) → (∀ i j, place i ≠ fan j) →
      (∀ r, caller 3 ≠ owners r) →
      ∃ code rate coreRate, ∀ w W, 0 < W →
      let M := prime^(w+1)
      let V := M^16*W
      let live := fan.trans (Fin.castAddEmb (24+K))
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u (S : Stacks (T+(24+K)) prime),
      S.R ((caller 0).castAdd _) = binSyms M.size M → S.R ((caller 1).castAdd _) = binSyms W.size W →
      S.R ((caller 2).castAdd _) = binSyms 1 1 → S.R ((caller 3).castAdd _) = binSyms (w+1).size (w+1) →
      S.R ((caller 4).castAdd _) = [] → S.R ((caller 5).castAdd _) = [] →
      (∀ i, i.val ≠ 24 → S.L ((place i).castAdd _) = [] ∧ S.R ((place i).castAdd _) = []) →
      HelperFan live x S →
      (∀ i : Fin 142081, let j := live (i.castAdd 2); cleanupWeight (S.L j) (S.R j) ≤ 2*V+4) →
      (∀ j : Fin (24+K), S.L (j.natAdd T) = [] ∧ S.R (j.natAdd T) = []) →
      ∃ y : Fin 142081 → Fin V → ZMod 2, ∃ z F n, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F n (rate*V+coreRate*M8.RevMachine.LeafCore.coreCost V (w+1)) ∧
        HelperFan live y F ∧
        (∀ i : Fin 142081, let j := live (i.castAdd 2); cleanupWeight (F.L j) (F.R j) ≤ 2*V+4) ∧
        (∀ r, PortCorrectionRead r.2 atExit w W (x (slots r)) (y (slots r))) ∧
        (∀ j, (∀ r, slots r ≠ j) → y j = x j) ∧
        (∀ j : Fin (24+K), F.L (j.natAdd T) = [] ∧ F.R (j.natAdd T) = []) ∧
        (∀ i, i.val ≠ 24 → let seed := moveRecordSeed w W [] [] []
          F.L ((place i).castAdd _) = seed.L i ∧ F.R ((place i).castAdd _) = seed.R i) ∧
        ∀ j : Fin T, (∀ r, j ≠ owners r) → (∀ i, place i ≠ j) →
          F.L (j.castAdd _) = S.L (j.castAdd _) ∧ F.R (j.castAdd _) = S.R (j.castAdd _) := by
  classical
  obtain ⟨states,space,build⟩ := correctionFan n atExit
  refine ⟨states,space,?_⟩
  intro P U T K Q body place fan caller slots owners cap room external apart clock
  obtain ⟨code,rate,coreRate,run⟩ := build body place fan caller cap room external apart clock
  let ext := Fin.castAddEmb (24+K) (n := T)
  let live := fan.trans ext
  let order := Fintype.equivFin (StageRun × Fin 111)
  let changed := List.ofFn (fun i => slots (order.symm i))
  have distinct : changed.Nodup := List.nodup_ofFn.mpr (slots.injective.comp order.symm.injective)
  let pad := Fin.castLEEmb (by omega : 2 ≤ 24+K)
  let tmp := (pad 0).natAdd T
  let buf := (pad 1).natAdd T
  have auxOff (i : Fin T) (j : Fin (24+K)) : ext i ≠ j.natAdd T := by
    intro eq
    have h := congrArg Fin.val eq
    change i.val = T+j.val at h
    omega
  have regs (i : Fin 142081) : [live (i.castAdd 2),tmp,buf].Nodup := by
    have ne : tmp ≠ buf := (Fin.natAddEmb T).injective.ne (pad.injective.ne (by decide : (0 : Fin 2) ≠ 1))
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,
      live,Function.Embedding.trans_apply,tmp,buf,auxOff,ne,not_false_eq_true,and_self]
  let compact := changed.foldr (fun i tail => (compactOwner (live (i.castAdd 2)) tmp buf).seq tail) (.act .done : Pr P _ Q prime U)
  refine ⟨code.seq compact,rate+17760*39+1,coreRate,?_⟩
  intro w W pos M V _ x u S modulus count unit prec ht hs vacant represented stock free
  obtain ⟨y,v,D,t,start,user,paid,out,read,away,empty,seed,frame⟩ := run w W pos x u S
    modulus count unit prec ht hs vacant represented free
  obtain ⟨z,F,m,finish,same,bill,ready,packed,keep⟩ := compactReturnedOwners body live tmp buf regs changed distinct
    y v S D t _ (2*V+4) paid out (fun i _ => stock i) (empty (pad 0)).1 (empty (pad 0)).2 (empty (pad 1)).2
  have kept (j : Fin T) (off : ∀ r, j ≠ owners r) := keep (ext j) (by
    intro i hi eq
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hi
    exact off (order.symm r) (ext.injective eq).symm)
  refine ⟨y,z,F,t+m,start.seq finish,same.trans user,?_,ready,?_,read,away,?_,?_,?_⟩
  · have size : changed.length = 17760 := by simp only [changed,List.length_ofFn,StageRun,Fintype.card_prod,Fintype.card_fin]
    have positive : 0 < V := Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _) pos
    intro js nd
    apply (bill js nd).trans
    apply Nat.add_le_add_left
    rw [size]
    change rate*V+coreRate*M8.RevMachine.LeafCore.coreCost V (w+1)+17760*(2*V+4+14*V+19)+1 ≤
      (rate+17760*39+1)*V+coreRate*M8.RevMachine.LeafCore.coreCost V (w+1)
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  · intro i
    by_cases hit : i ∈ changed
    · obtain ⟨l,r⟩ := packed i hit
      change cleanupWeight (F.L (live (i.castAdd 2))) (F.R (live (i.castAdd 2))) ≤ 2*V+4
      simp [l,r,cleanupWeight,V,M]
    · have off r : fan (i.castAdd 2) ≠ owners r := fun eq => hit
          (List.mem_ofFn.mpr ⟨order r,by simpa only [Equiv.symm_apply_apply] using ((Fin.castAddEmb 2).injective (fan.injective eq)).symm⟩)
      have h := kept _ off
      have f := frame _ off (fun l => apart l _)
      exact (show cleanupWeight _ _ = _ from congrArg₂ cleanupWeight (h.1.trans f.1) (h.2.trans f.2)).le.trans (stock i)
  · intro j
    have h := keep _ (fun i _ => auxOff _ j)
    exact ⟨h.1.trans (empty j).1,h.2.trans (empty j).2⟩
  · intro i ne
    have h := kept _ (fun _ => apart i _)
    exact ⟨h.1.trans (seed i ne).1,h.2.trans (seed i ne).2⟩
  · intro j off privatePort
    have h := kept j off
    exact ⟨h.1.trans (frame j off privatePort).1,h.2.trans (frame j off privatePort).2⟩

/-- Run the restored worker between the entry and exit port corrections. -/
theorem compactCorrectedFanWorker [M8.Machine.Net] (stage : Fin 9) :
    ∃ states space : ℕ, ∀ {P U : Type} {t T K Q : ℕ}
      (body : P → Pr P t Q prime U) (worker : Pr P t Q prime U)
      (localFan : Fin (142081+2) ↪ Fin t) (mid : Fin t ↪ Fin T)
      (entry ret : Fin (rowSwapBlock.tapes+35) ↪ Fin T) (caller : Fin 6 ↪ Fin T),
      let outer := mid.trans (Fin.castAddEmb (24+K))
      let host := fun f => embProg outer id (body f)
      states ≤ Q → space ≤ K → (∀ i j, entry i ≠ mid j) → (∀ i j, ret i ≠ mid j) →
      (∀ i j, caller i ≠ mid j) → (∀ i j, entry i ≠ caller j) →
      (∀ i j, ret i ≠ caller j) → (∀ i j, ret i ≠ entry j) →
      ∃ code rate coreRate, ∀ w B K', let M := prime^(w+1)
      let W := (M^112*B)*prime^(64*((w+1)*64))*K'
      let V := M^16*W
      0 < W → ∀ price (initial : Stacks t prime),
      (∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan localFan x S →
        (∀ i : Fin 142081, let j := localFan (i.castAdd 2); cleanupWeight (S.L j) (S.R j) ≤ 2*V+4) →
        (∀ j, (∀ i, localFan i ≠ j) → S.L j = initial.L j ∧ S.R j = initial.R j) →
        ∃ z F m y, Exec body worker (mk u S) m (mk z F) ∧ z.user = u.user ∧
          CleanupBound S F m price ∧ HelperFan localFan y F ∧
          (∀ i : Fin 142081, let j := localFan (i.castAdd 2); cleanupWeight (F.L j) (F.R j) ≤ 2*V+4) ∧
          (∀ j, (∀ i, localFan i ≠ j) → F.L j = S.L j ∧ F.R j = S.R j) ∧ RestoredBorrowedStage stage (w+1) B K' x y) →
      ∀ (x : Fin 142081 → Fin V → ZMod 2) u S, HelperFan (localFan.trans outer) x S →
      (∀ i : Fin 142081, let j := outer (localFan (i.castAdd 2)); cleanupWeight (S.L j) (S.R j) ≤ 2*V+4) →
      (∀ j, (∀ i, localFan i ≠ j) → S.L (outer j) = initial.L j ∧ S.R (outer j) = initial.R j) →
      S.R ((caller 0).castAdd _) = binSyms M.size M → S.R ((caller 1).castAdd _) = binSyms W.size W →
      S.R ((caller 2).castAdd _) = binSyms 1 1 → S.R ((caller 3).castAdd _) = binSyms (w+1).size (w+1) →
      S.R ((caller 4).castAdd _) = [] → S.R ((caller 5).castAdd _) = [] →
      (∀ i, i.val ≠ 24 → S.L ((entry i).castAdd _) = [] ∧ S.R ((entry i).castAdd _) = []) →
      (∀ i, i.val ≠ 24 → S.L ((ret i).castAdd _) = [] ∧ S.R ((ret i).castAdd _) = []) →
      (∀ j : Fin (24+K), S.L (j.natAdd T) = [] ∧ S.R (j.natAdd T) = []) →
      ∃ z F m y, Exec host code (mk u S) m (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F m (rate*V+coreRate*M8.RevMachine.LeafCore.coreCost V (w+1)+price) ∧
        HelperFan (localFan.trans outer) y F ∧
        (∀ i : Fin 142081, let j := outer (localFan (i.castAdd 2)); cleanupWeight (F.L j) (F.R j) ≤ 2*V+4) ∧
        (∀ j : Fin (24+K), F.L (j.natAdd T) = [] ∧ F.R (j.natAdd T) = []) ∧
        (∀ l, (∀ r, mid (localFan r) ≠ l) → (∀ i, entry i ≠ l) → (∀ i, ret i ≠ l) →
          F.L (l.castAdd _) = S.L (l.castAdd _) ∧ F.R (l.castAdd _) = S.R (l.castAdd _)) ∧
        ∀ (b : Fin B) (t : Fin K') (g : LabelPadding.Label 64 (w+1)), borrowedStageRead stage b t g y = (Piece.stage stage).run (borrowedStageRead stage b t g x) := by
  obtain ⟨a,b,enter⟩ := compactCorrectionFan stage false
  obtain ⟨c,d,leave⟩ := compactCorrectionFan stage true
  refine ⟨max a c,max b d,?_⟩
  intro P U t T K Q body worker localFan mid entry ret caller outer host cap room ea ra ca ec rc re
  let fan := localFan.trans mid
  obtain ⟨A,e,f,beginRun⟩ := enter host entry fan caller ((le_max_left ..).trans cap)
    ((le_max_left ..).trans room) ec (fun i j => ea i _) (fun r => ca 3 _)
  obtain ⟨D,g,h,endRun⟩ := leave host ret fan caller ((le_max_right ..).trans cap)
    ((le_max_right ..).trans room) rc (fun i j => ra i _) (fun r => ca 3 _)
  refine ⟨(A.seq (embProg outer id worker)).seq D,e+g,f+h,?_⟩
  intro w B K' M W V pos price initial execute x u S live compact stock modulus count unit prec tmp saved vacant fresh free
  obtain ⟨p,v,E,i,start,user,paid,inFan,inWeight,inAct,inOff,empty,_,frame⟩ :=
    beginRun w W pos x u S modulus count unit prec tmp saved vacant live compact free
  obtain ⟨v',L,j,q,call,same,bill,outFan,outWeight,workerFrame,action⟩ := execute p (embDn outer v) (embStk outer E) inFan inWeight (by
    intro l away
    have frozen := frame (mid l) (fun r => mid.injective.ne (away _).symm) (fun s => ea s l)
    exact ⟨frozen.1.trans (stock l away).1,frozen.2.trans (stock l away).2⟩)
  obtain ⟨z,G,middle,_,zu,project,off⟩ := exec_emb (body' := host) (ι := id) outer.injective
    (fun _ => rfl) call v rfl E rfl
  have ready : HelperFan (localFan.trans outer) q G := by
    rw [← project] at outFan
    exact outFan
  let ext := Fin.castAddEmb (n := T) (24+K)
  have preserved l (away : ∀ r, l ≠ mid r) (outside : ∀ s, entry s ≠ l) :
      G.L (ext l) = S.L (ext l) ∧ G.R (ext l) = S.R (ext l) := by
    have before := frame l (fun r => away _) outside
    have after := off (ext l) (fun i => ext.injective.ne (away i).symm)
    exact ⟨after.1.trans before.1,after.2.trans before.2⟩
  have headers l := (preserved (caller l) (ca l) (fun i => ec i l)).2
  obtain ⟨y,z',F,k,finish,last,cost,done,finalWeight,outAct,outOff,suffix,_,endFrame⟩ := endRun w W pos q z G
    ((headers 0).trans modulus) ((headers 1).trans count) ((headers 2).trans unit)
    ((headers 3).trans prec) ((headers 4).trans tmp) ((headers 5).trans saved) (by
      intro l ne
      have back := preserved (ret l) (ra l) (fun i => (re l i).symm)
      exact ⟨back.1.trans (fresh l ne).1,back.2.trans (fresh l ne).2⟩) ready (by rw [← project] at outWeight; exact outWeight) (by
      intro l
      have back := off (l.natAdd T) (fun i eq => by
        have val := congrArg Fin.val eq
        change (mid i).val = T+l.val at val
        have := (mid i).isLt
        omega)
      exact ⟨back.1.trans (empty l).1,back.2.trans (empty l).2⟩)
  refine ⟨z',F,i+j+k,y,(start.seq middle).seq finish,last.trans (zu.trans (same.trans user)),?_,
    done,finalWeight,suffix,?_,borrowedStageRead_of_ports stage (w+1) B K' x p q y action inOff outOff
      (correctedBorrowedPortReads stage w _ K' x p q y inAct outAct
        (fun r => inOff _ (fun l => source_ne_target stage l r))
        (fun r => outOff _ (fun l => (source_ne_target stage r l).symm)) action.1)⟩
  · rw [← project] at bill
    have total := (paid.seq (CleanupBound.place outer off bill)).seq cost
    convert total using 1
    dsimp only [V,M]
    ring
  · intro l outside notEntry notRet
    have first := frame l (fun _ => (outside _).symm) notEntry
    have lastFrame := endFrame l (fun _ => (outside _).symm) notRet
    have midFrame : G.L (ext l) = E.L (ext l) ∧ G.R (ext l) = E.R (ext l) := by
      by_cases hit : ∃ i, mid i = l
      · obtain ⟨i,rfl⟩ := hit
        rw [← project] at workerFrame
        exact workerFrame i (fun r eq => outside r (congrArg mid eq))
      · exact off _ (fun i eq => hit ⟨i,ext.injective eq⟩)
    exact ⟨lastFrame.1.trans (midFrame.1.trans first.1),lastFrame.2.trans (midFrame.2.trans first.2)⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
