module

public import IntegerMultBounds.MathlibTM2.M6.BitWideRecordEntry
public import IntegerMultBounds.MathlibTM2.M6.BitSavedNodeRecord
public import IntegerMultBounds.MathlibTM2.M6.BitHeaderRowCall

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)

/-- Lift a charged packed result through a named procedure call. -/
theorem callPlacedRows {T H Q V : ℕ} {P A U : Type} {body : P → Pr P T Q prime U} {code}
    (loc : Fin T ↪ Fin H) (fan : Fin (142081+2) ↪ Fin T) {label : P → A}
    {host : A → Pr A H Q prime U} {entry : A} (installed : ∀ f, host (label f) = embProg loc label (body f))
    (named : host entry = embProg loc label code) (u : HS H Q prime U) (S : Stacks H prime)
    (price : ℕ) (effect : (Fin 142081 → Fin V → ZMod 2) → Prop)
    (run : ∃ v B n y, Exec body code (mk (embDn loc u) (embStk loc S)) n (mk v B) ∧
      CleanupBound (embStk loc S) B n price ∧ v.user = (embDn loc u).user ∧
      ParentStageWords (fun i => fan (i.castAdd 2)) fan V y B ∧ effect y) :
    ∃ z F n y, Exec host (.call entry) (mk u S) n (mk z F) ∧ CleanupBound S F n (price+2) ∧
      z.user = u.user ∧ ParentStageWords (fun i => loc (fan (i.castAdd 2))) (fan.trans loc) V y F ∧ effect y := by
  obtain ⟨v,B,n,y,ran,cost,same,out,act⟩ := run
  obtain ⟨z,F,lifted,_,user,view,frame⟩ := exec_emb loc.injective installed ran u rfl S rfl
  rw [← view] at cost out
  refine ⟨z,F,n+2,y,Exec.call (named ▸ lifted),?_,user.trans same,⟨out.left,out.right,out.controls⟩,act⟩
  intro js nd
  have charged := (cost.place loc frame) js nd
  omega

/-- Share the incoming fan with the dispatcher and copy its twelve headers
into the wide worker's private record before making the call. -/
theorem wideHeaderBranch {U : Type} {T H Q : ℕ} (fan out : Fin (142081+2) ↪ Fin H)
    (incoming : Fin (142081+2) ↪ Fin T) (fields : Fin 12 → Fin T) :
    let N := H+(12+(80+273))
    let work := Fin.castAddEmb (12+(80+273)) (n := H)
    let extra := Fin.natAddEmb H (m := 12+(80+273))
    let record := (Fin.castAddEmb (80+273) (n := 12)).trans extra
    let archive := (Fin.natAddEmb 12 (m := 80+273)).trans extra
    let caller := Fin.castAddEmb N (n := T)
    let bank := Fin.natAddEmb T (m := N)
    ∃ place : Fin N ↪ Fin (T+N), (∀ i, place (work (fan i)) = caller (incoming i)) ∧
      (∀ j, (∀ i, work (fan i) ≠ j) → place j = bank j) ∧
    ∃ save : Pr Empty (T+N) Q prime U, ∀ {P : Type} (host : P → Pr P (T+N) Q prime U) (entry : P), ∀ (p : CutoffNodeInput) price,
      (∀ x u S, ParentStageWords (fun i => place (work (fan (i.castAdd 2)))) ((fan.trans work).trans place) p.cells x S →
        (∀ i, S.R (place (record i)) = nodeSeedWords p i) →
        (∀ i, S.L (place (archive i)) = [] ∧ S.R (place (archive i)) = []) →
        (∀ j, (∀ i, fan i ≠ j) → S.L (place (work j)) = [] ∧ S.R (place (work j)) = []) →
        ∃ z F n y, Exec host (.call entry) (mk u S) n (mk z F) ∧ CleanupBound S F n price ∧ z.user = u.user ∧
          ParentStageWords (fun i => place (work (out (i.castAdd 2)))) ((out.trans work).trans place) p.cells y F ∧
          packedChildOutput (p.w+1) p.cells x y) →
      ∀ cmp, HeaderRowRun host ((stateMapProg id id Empty.elim save).seq (.call entry)) (incoming.trans caller) ((out.trans work).trans place)
        (caller ∘ fields) cmp (Set.range bank) p ((133*142080+65+142)*p.cells+price) := by
  intro N work extra record archive caller bank
  obtain ⟨place,shared,privateAt⟩ := adjacentStagePlacement incoming (fan.trans work)
  refine ⟨place,shared,privateAt,?_⟩
  have wx (j : Fin H) (i : Fin (12+(80+273))) : work j ≠ extra i := by
    intro eq
    have h := congrArg Fin.val eq
    change j.val = H+i.val at h
    omega
  have ar (j : Fin (80+273)) (i : Fin 12) : archive j ≠ record i := by
    apply extra.injective.ne
    intro eq
    have h := congrArg Fin.val eq
    change 12+j.val = i.val at h
    omega
  have sep (j : Fin N) (i : Fin T) : bank j ≠ caller i := by
    intro eq
    have h := congrArg Fin.val eq
    change T+j.val = i.val at h
    omega
  have recAt i := privateAt (record i) (fun j => wx _ _)
  have arcAt i := privateAt (archive i) (fun j => wx _ _)
  have recOff i j : place (record i) ≠ caller j := recAt i ▸ sep _ _
  have arcOff i j : place (archive i) ≠ caller j := arcAt i ▸ sep _ _
  obtain ⟨save,load⟩ := saveNodeRecord (U := U) (Q := Q) (P := Empty) Empty.elim (caller ∘ fields) (record.trans place)
    (place (archive 0)) (place (archive 1)) (fun i j => recOff i _) (by
      intro i
      simp only [Function.comp_apply,Function.Embedding.trans_apply,List.nodup_cons,List.mem_cons,
        not_or,List.not_mem_nil,not_false_eq_true,List.nodup_nil,and_true]
      exact ⟨⟨(recOff i _).symm,(arcOff 0 _).symm,(arcOff 1 _).symm⟩,
        ⟨place.injective.ne (ar 0 i).symm,place.injective.ne (ar 1 i).symm⟩,
        place.injective.ne (archive.injective.ne (by decide))⟩)
  refine ⟨save,?_⟩
  intro P host entry p price run cmp x u S vacant rows words _ _ _
  have blank j := vacant (bank j) ⟨j,rfl⟩
  obtain ⟨v,B,a,start,user,paid,same,saved,frame⟩ := load p u S words
    (fun i => recAt i ▸ (blank _).2) (arcAt 0 ▸ (blank _).2) (arcAt 1 ▸ (blank _).2)
  have kept j := frame (place (work j)) (fun i => place.injective.ne (wx j _).symm)
  have live : ParentStageWords (fun i => place (work (fan (i.castAdd 2)))) ((fan.trans work).trans place) p.cells x B := by
    refine ⟨fun i => (congrFun same _).trans (shared _ ▸ rows.left i),
      fun i => (kept _).trans (shared _ ▸ rows.right i),?_⟩
    intro j z
    change _ = readAt _ (B.L (place (work (fan _)))) (B.R (place (work (fan _)))) _
    have atCounter : place (work (fan (j.natAdd 142081))) = caller (incoming (j.natAdd 142081)) := shared _
    rw [same,kept,atCounter]
    exact rows.controls j z
  obtain ⟨z,F,n,y,exec,cost,last,outcome,effect⟩ := run x v B live saved (fun i => by
    have right := frame (place (archive i)) (fun k => place.injective.ne (ar i k).symm)
    exact ⟨(congrFun same _).trans (arcAt i ▸ (blank _).1),right.trans (arcAt i ▸ (blank _).2)⟩) (fun j off => by
    have eq := privateAt (work j) (fun i => work.injective.ne (off i))
    exact ⟨(congrFun same _).trans (eq ▸ (blank _).1),(kept _).trans (eq ▸ (blank _).2)⟩)
  exact ⟨z,F,_,(stateMap_exec id id (fun _ => rfl) Empty.elim (body' := host) (fun e => nomatch e) start).seq exec,last.trans user,paid.seq cost,y,outcome,effect⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
