module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledMove
public import IntegerMultBounds.MathlibTM2.M6.BitParkedPackedChild

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback
open Shared50ModularControl (prime)

open RecursiveInterchangeLayout M8.RevMachine

/-- The nonempty right stacks read at the next scheduled MOVE entry. -/
def parentMoveHeaders {T : ℕ} (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T) (cut : Fin T) :
    Fin 8 → Fin T := ![r 0,r 1,r 2,cut,fields 0,fields 1,fields 2,fields 5]

theorem parentMoveHeaderBill {T : ℕ} (p : CutoffNodeInput) (S : Stacks T prime)
    (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T) (cut : Fin T)
    (clock : (S.R (r 0)).length = p.w)
    (radix : S.R (r 1) = binSyms (prime^(p.w+1)).size (prime^(p.w+1)))
    (middle : S.R (r 2) = (Routines.hdr p.node 4).map bitSymbol)
    (stop : S.R cut = binSyms p.root.width.size p.cutoff)
    (inherited : ∀ j, j ≠ 3 → j ≠ 4 → S.R (fields j) = (Routines.hdr (role p.node 142080) j).map bitSymbol) :
    2*seedLoadBill (fun i => S.R (parentMoveHeaders r fields cut i))+4*8+1 ≤ 600*p.cells := by
  let v := role p.node 142080
  have positive : v.Positive := by
    have eq : v = {p.node with rows := p.rowsPerStage} := by
      unfold v role
      rw [p.rows,Nat.mul_div_cancel_left _ (by decide)]
      rfl
    exact eq ▸ p.stagePositive
  have volumeEq : volume prime v = p.cells := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 142080)
    rw [p.cells_share,role_volume_mul prime 142080 p.node ⟨_,p.rows⟩]
  have bound j := RecursiveRowsNode.header_length v positive _ (Routines.hdr_headers v) j
  simp only [volumeEq] at bound
  have sizes := p.remainderSetup_le 1
  have same : Routines.hdr p.node 4 = Routines.hdr v 4 := rfl
  have hw (j) (h : j ≠ 3) (g : j ≠ 4) : (S.R (fields j)).length ≤ 2*p.cells := by
    simpa only [inherited j h g,List.length_map] using bound j
  have h0 := hw 0 (by decide) (by decide)
  have h1 := hw 1 (by decide) (by decide)
  have h2 := hw 2 (by decide) (by decide)
  have h5 := hw 5 (by decide) (by decide)
  have hm := bound 4
  simp [seedLoadBill,Fin.sum_univ_succ,parentMoveHeaders,clock,radix,middle,stop,same,length_binSyms]
  omega

/-- Registers that must be vacant at the next occurrence. The first three
arithmetic registers carry parent words and are archived separately. -/
def parentMoveScratch {T : ℕ} (r : Fin 38 ↪ Fin T) (count : Fin 9 ↪ Fin T) (tmp buf : Fin T) :=
  [tmp,buf] ++ List.ofFn count.toFun ++ List.ofFn (fun j : Fin 35 => r (j.natAdd 3))

def parentMoveReset {T : ℕ} (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T) (cut : Fin T)
    (count : Fin 9 ↪ Fin T) (tmp buf : Fin T) :=
  List.ofFn (parentMoveHeaders r fields cut) ++ parentMoveScratch r count tmp buf

/-- Clearing the headers and scratch and subsequently saving and reloading
the headers all fit in a linear parent budget. -/
theorem parentMoveResetBill {T : ℕ} (p : CutoffNodeInput) (S : Stacks T prime)
    (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T) (cut : Fin T)
    (count : Fin 9 ↪ Fin T) (tmp buf : Fin T)
    (clock : (S.R (r 0)).length = p.w)
    (radix : S.R (r 1) = binSyms (prime^(p.w+1)).size (prime^(p.w+1)))
    (middle : S.R (r 2) = (Routines.hdr p.node 4).map bitSymbol)
    (stop : S.R cut = binSyms p.root.width.size p.cutoff)
    (inherited : ∀ j, j ≠ 3 → j ≠ 4 → S.R (fields j) = (Routines.hdr (role p.node 142080) j).map bitSymbol)
    (left : ∀ i, S.L (parentMoveHeaders r fields cut i) = [])
    (empty : ∀ j ∈ parentMoveScratch r count tmp buf, S.L j = [] ∧ S.R j = []) :
    tapeCharge cleanupWeight (parentMoveReset r fields cut count tmp buf) S + 600*p.cells ≤
      1100*p.cells := by
  let headers := parentMoveHeaders r fields cut
  let scratch := parentMoveScratch r count tmp buf
  have length : scratch.length = 46 := by simp [scratch,parentMoveScratch]
  have clean : tapeCharge cleanupWeight scratch S = 184 := by
    unfold tapeCharge
    rw [List.map_congr_left (g := fun _ => 4) (fun j h => by
      simp [cleanupWeight,(empty j h).1,(empty j h).2])]
    simp [List.map_const',length]
  have live : tapeCharge cleanupWeight (List.ofFn headers) S ≤ seedLoadBill (fun i => S.R (headers i)) := by
    unfold tapeCharge seedLoadBill
    rw [List.map_ofFn,List.sum_ofFn]
    apply Nat.le_trans _ (Nat.le_add_right _ 1)
    apply Finset.sum_le_sum
    intro i _
    have hl : S.L (headers i) = [] := left i
    simp only [Function.comp_apply,cleanupWeight,hl,List.length_nil,Nat.mul_zero,Nat.zero_add]
    omega
  have bound := parentMoveHeaderBill p S r fields cut clock radix middle stop inherited
  change 2*seedLoadBill (fun i => S.R (headers i))+4*8+1 ≤ 600*p.cells at bound
  change tapeCharge cleanupWeight (List.ofFn headers ++ scratch) S + _ ≤ _
  have split : tapeCharge cleanupWeight (List.ofFn headers ++ scratch) S =
      tapeCharge cleanupWeight (List.ofFn headers) S + tapeCharge cleanupWeight scratch S := by
    simp only [tapeCharge,List.map_append,List.sum_append]
  omega

/-- Reload archived headers after a worker running in the caller's procedure table.
Only the archived words and the two copy temporaries constrain the worker's frame. -/
theorem reloadAfterMove {P U : Type} {k H Q : ℕ} (move : Pr P H Q prime U)
    (headers : Fin k ↪ Fin H) (archive : Fin k → Fin H) (tmp saved : Fin H)
    (outside : ∀ i j, headers i ≠ archive j)
    (ports : ∀ i, [archive i,headers i,tmp,saved].Nodup) :
    ∃ code : Pr P H Q prime U, ∀ host u S a D n price,
      Exec host move (mk u S) n (mk a D) → CleanupBound S D n price →
      (∀ i, D.R (headers i) = []) → D.R tmp = [] → D.R saved = [] →
      ∃ z R t, Exec host code (mk u S) t (mk z {D with R := R}) ∧
        z.user = a.user ∧ CleanupBound S {D with R := R} t
          (price + seedLoadBill (fun i => D.R (archive i))) ∧
        (∀ i, R (headers i) = D.R (archive i)) ∧
        ∀ j, (∀ i, headers i ≠ j) → R j = D.R j := by
  obtain ⟨load,restore⟩ := installChildSeed (U := U) (Q := Q) (P := Empty)
    Empty.elim headers (Function.Embedding.refl _) archive tmp saved outside ports
  refine ⟨move.seq (stateMapProg id id Empty.elim load),?_⟩
  intro host u S a D n price run cost cleared ht hs
  let seed : Stacks k prime := ⟨[],[],fun _ => [],fun i => D.R (archive i)⟩
  obtain ⟨z,R,m,exec,user,bill,loaded,off⟩ := restore seed a D
    (fun _ => rfl) cleared ht hs
  have reload := stateMap_exec id id (fun _ => rfl) Empty.elim (body' := host)
    (fun f => nomatch f) exec
  exact ⟨z,R,_,run.seq reload,user,cost.seq bill,
    fun i => loaded i (fun h => False.elim (h i rfl)),off⟩

/-- Snapshot the parent's live right stacks before a MOVE. The worker runs in the enclosing table, and the reload restores every saved
header at twice the single-copy budget. -/
theorem saveNativeMoveHeaders {P U : Type} {k T H Q : ℕ}
    (move : Pr P H Q prime U)
    (place : Fin T ↪ Fin H) (headers : Fin k ↪ Fin T) (archive : Fin k ↪ Fin H)
    (tmp saved : Fin H) (outside : ∀ i j, place i ≠ archive j)
    (tmpOff : ∀ i, place i ≠ tmp) (savedOff : ∀ i, place i ≠ saved)
    (ports : ∀ i, [archive i,place (headers i),tmp,saved].Nodup) :
    ∃ code : Pr P H Q prime U, ∀ host : P → Pr P H Q prime U,
    ∀ u S price (post : Stacks T prime → Prop),
      (∀ a D, (a : HS H Q prime U).user = u.user → embStk place D = embStk place S →
        (∀ i, D.R (archive i) = S.R (place (headers i))) →
        D.R tmp = [] → D.R saved = [] →
        ∃ b F n, b.user = u.user ∧ Exec host move (mk a D) n (mk b F) ∧
          CleanupBound D F n price ∧ (∀ i, F.R (place (headers i)) = []) ∧
          post (embStk place F) ∧
          ∀ j, (∀ i, place i ≠ j) → F.L j = D.L j ∧ F.R j = D.R j) →
      (∀ i, S.L (archive i) = [] ∧ S.R (archive i) = []) →
      S.R tmp = [] → S.R saved = [] →
      ∃ z G t F, Exec host code (mk u S) t (mk z G) ∧ z.user = u.user ∧ post F ∧
        CleanupBound S G t (price+2*seedLoadBill (fun i => S.R (place (headers i)))+4*k+1) ∧
        (∀ i, G.R (place (headers i)) = S.R (place (headers i))) ∧
        (∀ j, G.L (place j) = F.L j) ∧
        (∀ j, (∀ i, headers i ≠ j) → G.R (place j) = F.R j) ∧
        ∀ j, (∀ i, place i ≠ j) → G.L j = S.L j ∧ G.R j = S.R j := by
  obtain ⟨back,restore⟩ := reloadAfterMove move (headers.trans place) archive tmp saved (fun i j => outside _ _) ports
  obtain ⟨save,copy⟩ := installChildSeed (U := U) (Q := Q) (P := Empty) Empty.elim archive (Function.Embedding.refl _) (place ∘ headers) tmp saved
    (fun i j => (outside _ _).symm) (fun i => List.Perm.nodup_iff (List.Perm.swap _ _ _ ) |>.mp (ports i))
  let slots := (List.finRange k).map archive
  have nd := (List.nodup_finRange k).map archive.injective
  refine ⟨((stateMapProg id id Empty.elim save).seq back).seq (clearWorkTapes slots),?_⟩
  intro host u S price post worker vacant ht hs
  let seed : Stacks k prime := ⟨[],[],fun _ => [],fun i => S.R (place (headers i))⟩
  obtain ⟨a,R,m,exec,same,bill,loaded,off⟩ := copy seed u S (fun _ => rfl) (fun i => (vacant i).2) ht hs
  have snapshot := stateMap_exec id id (fun _ => rfl) Empty.elim (body' := host) (fun f => nomatch f) exec
  let D := {S with R := R}
  have view : embStk place D = embStk place S := by
    unfold embStk
    congr 1
    funext j
    exact off _ (fun i => (outside j i).symm)
  have words i : R (archive i) = S.R (place (headers i)) :=
    loaded i (fun h => False.elim (h i rfl))
  have scratch i : archive i ≠ tmp ∧ archive i ≠ saved := by
    have h := (List.nodup_cons.mp (ports i)).1
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    exact h.2
  obtain ⟨b,F,n,user,run,cost,cleared,result,frame⟩ := worker a D same view words
    ((off _ (fun i => (scratch i).1)).trans ht) ((off _ (fun i => (scratch i).2)).trans hs)
  have archived i := (frame _ (fun j => outside j i)).2
  obtain ⟨z,R',t,ret,zu,paid,restored,right⟩ := restore host a D b F n price run cost cleared
    (((frame _ tmpOff).2.trans (off _ (fun i => (scratch i).1))).trans ht)
    (((frame _ savedOff).2.trans (off _ (fun i => (scratch i).2))).trans hs)
  let G := {F with R := R'}
  simp only [archived] at paid restored
  have both : CleanupBound S G (m+t) (price+2*seedLoadBill (fun i => S.R (place (headers i)))) := by
    intro js nd
    have h := paid js nd
    have c := bill js nd
    change _ + tapeCharge cleanupWeight js G ≤ tapeCharge cleanupWeight js D + (price + seedLoadBill (fun i => R (archive i))) at h
    simp only [words] at h
    change _ + tapeCharge cleanupWeight js D ≤ tapeCharge cleanupWeight js S + seedLoadBill (fun i => S.R (place (headers i))) at c
    change _ + tapeCharge cleanupWeight js G ≤ tapeCharge cleanupWeight js S + _
    omega
  obtain ⟨last,unchanged,erase⟩ := clearWorkTapes_exec host slots nd z G
  let E := {G with L := fun j => if j ∈ slots then [] else G.L j,
                   R := fun j => if j ∈ slots then [] else G.R j}
  have clean j (h : j ∈ slots) : E.L j = [] ∧ E.R j = [] := by simp [E,h]
  have total := cleanupBound_clearBank slots nd both (Nat.le_refl (tapeCharge cleanupWeight slots G+1))
    (F := E) clean (fun j => by by_cases h : j ∈ slots <;> simp [E,h])
  have stock : tapeCharge cleanupWeight slots S = 4*k := by
    simp [tapeCharge,slots,List.map_map,Function.comp_def,cleanupWeight,vacant,Nat.mul_comm]
  have inside j : place j ∉ slots := by
    intro h
    obtain ⟨i,_,eq⟩ := List.mem_map.mp h
    exact outside j i eq.symm
  refine ⟨last,E,_,embStk place F,(snapshot.seq ret).seq erase,unchanged.trans (zu.trans user),result,?_,?_,?_,?_,?_⟩
  · rw [stock] at total
    exact total
  · intro i
    simpa only [Function.Embedding.trans_apply,E,G,ite_eq_right (inside _)] using (restored i).trans (words i)
  · intro j
    simp [E,G,inside,embStk]
  · intro j h
    simpa only [Function.comp_apply,E,G,embStk,ite_eq_right (inside _)] using right _ (fun i => place.injective.ne (h i))
  · intro j outsidePlace
    by_cases h : j ∈ slots
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      simpa only [(vacant i).1,(vacant i).2] using clean _ h
    · have away (i) : archive i ≠ j := fun eq =>
        h (eq ▸ List.mem_map_of_mem (f := archive) (List.mem_finRange i))
      obtain ⟨l,r⟩ := frame j outsidePlace
      exact ⟨by simpa only [E,ite_eq_right h] using l,
        by simpa only [E,ite_eq_right h] using (right _ (fun i => outsidePlace _)).trans (r.trans (off _ away))⟩

/-- Reserve eight archive tapes and two copy temporaries once for the
scheduled MOVE table. Every invocation restores its eight live parent words
and releases the whole ten-tape suffix at a linear charge. -/
theorem scheduledNativeMoveHeaderReturn {P U : Type} {T Q : ℕ}
    (move : Pr P (T+10) Q prime U)
    (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T) (cut : Fin T)
    (distinct : Function.Injective (parentMoveHeaders r fields cut)) :
    let place := Fin.castAddEmb 10 (n := T)
    let headers := parentMoveHeaders r fields cut
    ∃ code : Pr P (T+10) Q prime U, ∀ host : P → Pr P (T+10) Q prime U,
    ∀ (p : CutoffNodeInput) u S price (post : Stacks T prime → Prop),
      let B := embStk place S
      (B.R (r 0)).length = p.w →
      B.R (r 1) = binSyms (prime^(p.w+1)).size (prime^(p.w+1)) →
      B.R (r 2) = (Routines.hdr p.node 4).map bitSymbol →
      B.R cut = binSyms p.root.width.size p.cutoff →
      (∀ j, j ≠ 3 → j ≠ 4 → B.R (fields j) = (Routines.hdr (role p.node 142080) j).map bitSymbol) →
      (∀ (a : HS (T+10) Q prime U) D, a.user = u.user → embStk place D = B →
        (∀ i : Fin 8, D.R ((i.castAdd 2).natAdd T) = B.R (headers i)) →
        D.R ((8 : Fin 10).natAdd T) = [] → D.R ((9 : Fin 10).natAdd T) = [] →
        ∃ b F n, b.user = u.user ∧
        Exec host move (mk a D) n (mk b F) ∧ CleanupBound D F n price ∧
        (∀ i, F.R (place (headers i)) = []) ∧ post (embStk place F) ∧
        ∀ j, (∀ i, place i ≠ j) → F.L j = D.L j ∧ F.R j = D.R j) →
      (∀ j : Fin 10, S.L (j.natAdd T) = [] ∧ S.R (j.natAdd T) = []) →
      ∃ z G t F, Exec host code (mk u S) t (mk z G) ∧ z.user = u.user ∧ post F ∧
        CleanupBound S G t (price+600*p.cells) ∧
        (∀ i, G.R (place (headers i)) = B.R (headers i)) ∧
        (∀ j, G.L (place j) = F.L j) ∧
        (∀ j, (∀ i, headers i ≠ j) → G.R (place j) = F.R j) ∧
        ∀ j : Fin 10, G.L (j.natAdd T) = [] ∧ G.R (j.natAdd T) = [] := by
  intro place headers
  let ext := Fin.natAddEmb T (m := 10)
  let archive := (Fin.castAddEmb 2 (n := 8)).trans ext
  have apart (i : Fin T) (j : Fin 10) : place i ≠ ext j := by
    intro eq
    have h := congrArg Fin.val eq
    change i.val = T+j.val at h
    omega
  have ports (i : Fin 8) : [archive i,place (headers i),ext 8,ext 9].Nodup := by
    have a : archive i ≠ ext 8 := ext.injective.ne (fun e => by have := congrArg Fin.val e; change i.val = 8 at this; omega)
    have b : archive i ≠ ext 9 := ext.injective.ne (fun e => by have := congrArg Fin.val e; change i.val = 9 at this; omega)
    have outside : archive i ≠ place (headers i) := (apart _ _).symm
    simp [a,b,apart,outside,show ext 8 ≠ ext 9 from ext.injective.ne (by decide)]
  obtain ⟨code,run⟩ := saveNativeMoveHeaders move place ⟨headers,distinct⟩ archive (ext 8) (ext 9)
    (fun i j => apart i _) (fun i => apart i _) (fun i => apart i _) ports
  refine ⟨code,?_⟩
  intro host p u S price post B clock radix middle cutoff inherited worker blank
  obtain ⟨z,G,t,F,exec,user,result,bill,restored,left,right,off⟩ := run host u S price post worker
    (fun i => blank (i.castAdd 2)) (blank 8).2 (blank 9).2
  have bound := parentMoveHeaderBill p B r fields cut clock radix middle cutoff inherited
  change 2*seedLoadBill (fun i => B.R (headers i))+4*8+1 ≤ 600*p.cells at bound
  refine ⟨z,G,t,F,exec,user,result,?_,restored,left,right,?_⟩
  · intro js unique
    apply (bill js unique).trans
    change _ + (price + 2*seedLoadBill (fun i => B.R (headers i))+4*8+1) ≤ _
    omega
  · intro j
    obtain ⟨l,r⟩ := off (ext j) (fun i => apart i j)
    exact ⟨l.trans (blank j).1,r.trans (blank j).2⟩

/-- Combine the installed worker's reset charge with header restoration.
The full reset bank now agrees with its entry state, while the payload and
every other worker tape retain their computed result. -/
theorem scheduledNativeMoveResetReturn {P U : Type} {T Q : ℕ}
    (move : Pr P (T+10) Q prime U)
    (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T) (cut : Fin T)
    (count : Fin 9 ↪ Fin T) (tmp buf : Fin T)
    (distinct : Function.Injective (parentMoveHeaders r fields cut)) :
    let place := Fin.castAddEmb 10 (n := T)
    let headers := parentMoveHeaders r fields cut
    let reset := parentMoveReset r fields cut count tmp buf
    ∃ code : Pr P (T+10) Q prime U, ∀ host : P → Pr P (T+10) Q prime U,
    ∀ (p : CutoffNodeInput) u S price (post : Stacks T prime → Prop),
      let B := embStk place S
      (B.R (r 0)).length = p.w →
      B.R (r 1) = binSyms (prime^(p.w+1)).size (prime^(p.w+1)) →
      B.R (r 2) = (Routines.hdr p.node 4).map bitSymbol →
      B.R cut = binSyms p.root.width.size p.cutoff →
      (∀ j, j ≠ 3 → j ≠ 4 → B.R (fields j) = (Routines.hdr (role p.node 142080) j).map bitSymbol) →
      (∀ i, B.L (headers i) = []) →
      (∀ j ∈ parentMoveScratch r count tmp buf, B.L j = [] ∧ B.R j = []) →
      (∀ (a : HS (T+10) Q prime U) D, a.user = u.user → embStk place D = B →
        (∀ i : Fin 8, D.R ((i.castAdd 2).natAdd T) = B.R (headers i)) →
        D.R ((8 : Fin 10).natAdd T) = [] → D.R ((9 : Fin 10).natAdd T) = [] →
        ∃ b F n, b.user = u.user ∧
        Exec host move (mk a D) n (mk b F) ∧ CleanupBound D F n (price+tapeCharge cleanupWeight reset B) ∧
        (∀ j ∈ reset, F.L (place j) = [] ∧ F.R (place j) = []) ∧ post (embStk place F) ∧
        ∀ j, (∀ i, place i ≠ j) → F.L j = D.L j ∧ F.R j = D.R j) →
      (∀ j : Fin 10, S.L (j.natAdd T) = [] ∧ S.R (j.natAdd T) = []) →
      ∃ z G t F, Exec host code (mk u S) t (mk z G) ∧ z.user = u.user ∧ post F ∧
        CleanupBound S G t (price+1100*p.cells) ∧
        (∀ j ∈ reset, G.L (place j) = B.L j ∧ G.R (place j) = B.R j) ∧
        (∀ j, j ∉ reset → G.L (place j) = F.L j ∧ G.R (place j) = F.R j) ∧
        ∀ j : Fin 10, G.L (j.natAdd T) = [] ∧ G.R (j.natAdd T) = [] := by
  intro place headers reset
  obtain ⟨code,run⟩ := scheduledNativeMoveHeaderReturn move r fields cut distinct
  refine ⟨code,?_⟩
  intro host p u S price post B clock radix middle cutoff inherited left vacant worker blank
  have mem i : headers i ∈ reset := List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  obtain ⟨z,G,t,F,exec,user,⟨clear,result⟩,bill,restored,ls,rs,free⟩ :=
    run host p u S (price+tapeCharge cleanupWeight reset B)
      (fun F => (∀ j ∈ reset, F.L j = [] ∧ F.R j = []) ∧ post F)
      clock radix middle cutoff inherited (fun a D same view archived ht hs => by
        obtain ⟨b,F,n,zu,exec,bill,clear,result,frame⟩ := worker a D same view archived ht hs
        exact ⟨b,F,n,zu,exec,bill,fun i => (clear _ (mem i)).2,⟨clear,result⟩,frame⟩) blank
  have cost := parentMoveResetBill p B r fields cut count tmp buf clock radix middle cutoff inherited left vacant
  change tapeCharge cleanupWeight reset B + _ ≤ _ at cost
  refine ⟨z,G,t,F,exec,user,result,?_,?_,?_,free⟩
  · intro js nd
    apply (bill js nd).trans
    omega
  · intro j hj
    by_cases h : ∃ i, headers i = j
    · obtain ⟨i,rfl⟩ := h
      exact ⟨(ls _).trans ((clear _ hj).1.trans (left i).symm),restored i⟩
    · have scratch := (List.mem_append.mp hj).resolve_left (fun m => h (List.mem_ofFn.mp m))
      exact ⟨(ls _).trans ((clear _ hj).1.trans (vacant _ scratch).1.symm),
        (rs _ (fun i eq => h ⟨i,eq⟩)).trans ((clear _ hj).2.trans (vacant _ scratch).2.symm)⟩
  · intro j hj
    exact ⟨ls j,rs j (fun i eq => hj (eq ▸ mem i))⟩


-- The earlier embedded-only header wrappers can be restored from 12dbea7d.
/-- Install an embedded worker in the native reset wrapper. -/
theorem scheduledMoveResetReturn {P U : Type} {T Q : ℕ}
    (move : Pr P T Q prime U)
    (r : Fin 38 ↪ Fin T) (fields : Fin 6 → Fin T) (cut : Fin T)
    (count : Fin 9 ↪ Fin T) (tmp buf : Fin T)
    (distinct : Function.Injective (parentMoveHeaders r fields cut)) :
    let place := Fin.castAddEmb 10 (n := T)
    let headers := parentMoveHeaders r fields cut
    let reset := parentMoveReset r fields cut count tmp buf
    ∃ code : Pr P (T+10) Q prime U, ∀ body : P → Pr P T Q prime U,
    let host := fun j => embProg place id (body j)
    ∀ (p : CutoffNodeInput) u S price (post : Stacks T prime → Prop),
      let B := embStk place S
      (B.R (r 0)).length = p.w →
      B.R (r 1) = binSyms (prime^(p.w+1)).size (prime^(p.w+1)) →
      B.R (r 2) = (Routines.hdr p.node 4).map bitSymbol →
      B.R cut = binSyms p.root.width.size p.cutoff →
      (∀ j, j ≠ 3 → j ≠ 4 → B.R (fields j) = (Routines.hdr (role p.node 142080) j).map bitSymbol) →
      (∀ i, B.L (headers i) = []) →
      (∀ j ∈ parentMoveScratch r count tmp buf, B.L j = [] ∧ B.R j = []) →
      (∀ a : HS T Q prime U, a.user = u.user → ∃ b F n, b.user = u.user ∧
        Exec body move (mk a B) n (mk b F) ∧ CleanupBound B F n (price+tapeCharge cleanupWeight reset B) ∧
        (∀ j ∈ reset, F.L j = [] ∧ F.R j = []) ∧ post F) →
      (∀ j : Fin 10, S.L (j.natAdd T) = [] ∧ S.R (j.natAdd T) = []) →
      ∃ z G t F, Exec host code (mk u S) t (mk z G) ∧ z.user = u.user ∧ post F ∧
        CleanupBound S G t (price+1100*p.cells) ∧
        (∀ j ∈ reset, G.L (place j) = B.L j ∧ G.R (place j) = B.R j) ∧
        (∀ j, j ∉ reset → G.L (place j) = F.L j ∧ G.R (place j) = F.R j) ∧
        ∀ j : Fin 10, G.L (j.natAdd T) = [] ∧ G.R (j.natAdd T) = [] := by
  intro place headers reset
  obtain ⟨code,run⟩ := scheduledNativeMoveResetReturn (embProg place id move)
    r fields cut count tmp buf distinct
  refine ⟨code,?_⟩
  intro body host p u S price post B clock radix middle cutoff inherited left vacant worker
  apply run host p u S price post clock radix middle cutoff inherited left vacant
  intro a D same view _ _ _
  obtain ⟨b,F,n,user,exec,cost,clear,result⟩ := worker (embDn place a) same
  change embStk place D = B at view
  rw [← view] at exec
  obtain ⟨v,G,placed,_,vu,projection,frame⟩ := exec_emb (body' := host)
    place.injective (fun _ => rfl) exec a rfl D rfl
  subst F
  exact ⟨v,G,n,vu.trans user,placed,CleanupBound.place place frame (view ▸ cost),
    clear,result,frame⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
