module

public import IntegerMultBounds.MathlibTM2.M6.BitWideStageJoin

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Certificates.PR589.Nine
open Shared50ModularControl (prime)

/-- A segment shares its owners, controls and source words with its successor.
Its private tapes are used once. -/
def WideProgramRun {T Q P U b c} (body : P → Pr P T Q prime U) (code : Pr P T Q prime U)
    (fan : Fin (142081+2) ↪ Fin T) (parent : Fin b ↪ Fin T) (source : Fin c ↪ Fin T)
    (V : ℕ) (ready : Stacks b prime → Stacks c prime → Prop)
    (addresses : Set ((Axis ⊕ Axis → ℚ) → Fin V)) (ps : List Piece) (price : ℕ) : Prop :=
  ∀ x u S, HelperFan fan x S →
    (∀ i : Fin 142081, let k := fan (i.castAdd 2); cleanupWeight (S.L k) (S.R k) ≤ 2*V+4) →
    ready (embStk parent S) (embStk source S) →
    (∀ k, (∀ i, fan i ≠ k) → (∀ i, parent i ≠ k) → (∀ i, source i ≠ k) → S.L k = [] ∧ S.R k = []) →
    ∃ z F n y, Exec body code (mk u S) n (mk z F) ∧ z.user = u.user ∧ CleanupBound S F n price ∧
      HelperFan fan y F ∧
      (∀ i : Fin 142081, let k := fan (i.castAdd 2); cleanupWeight (F.L k) (F.R k) ≤ 2*V+4) ∧
      (∀ j, F.L (parent j) = S.L (parent j) ∧ F.R (parent j) = S.R (parent j)) ∧
      (∀ j, F.L (source j) = S.L (source j) ∧ F.R (source j) = S.R (source j)) ∧
      ∀ addr ∈ addresses, readRoles addr y = runPieces ps (readRoles addr x)

/-- Join arbitrary consecutive segments while allocating their private tapes separately. -/
theorem wideProgramJoin {m n b c Q : ℕ} {A B U : Type}
    (x : Fin (142081+2) ↪ Fin m) (p : Fin b ↪ Fin m) (s : Fin c ↪ Fin m)
    (y : Fin (142081+2) ↪ Fin n) (q : Fin b ↪ Fin n) (t : Fin c ↪ Fin n)
    (xp : ∀ i j, x i ≠ p j) (xs : ∀ i j, x i ≠ s j) (ps : ∀ i j, p i ≠ s j)
    (yq : ∀ i j, y i ≠ q j) (yt : ∀ i j, y i ≠ t j) (qt : ∀ i j, q i ≠ t j)
    (left : A → Pr A m Q prime U) (right : B → Pr B n Q prime U) (a : Pr A m Q prime U) (bprog : Pr B n Q prime U) :
    let front := Fin.castAddEmb n (n := m)
    ∃ place : Fin n ↪ Fin (m+n),
    let body := Sum.elim (fun f => embProg front Sum.inl (left f)) (fun f => embProg place Sum.inr (right f))
    ∀ V ready addresses first rest bill fee,
      (∀ {P P' : Stacks b prime} {S S' : Stacks c prime},
        (∀ j, P'.L j = P.L j ∧ P'.R j = P.R j) → (∀ j, S'.L j = S.L j ∧ S'.R j = S.R j) →
        ready P S → ready P' S') →
      WideProgramRun left a x p s V ready addresses first bill →
      WideProgramRun right bprog y q t V ready addresses rest fee →
      WideProgramRun body ((embProg front Sum.inl a).seq (embProg place Sum.inr bprog))
        (x.trans front) (p.trans front) (s.trans front) V ready addresses (first++rest) (bill+fee) := by
  intro front
  obtain ⟨place,owners,parents,sources,privateTape⟩ := wideStageJoin x p s y q t xp xs ps yq yt qt
  refine ⟨place,?_⟩
  intro body V ready addresses first rest bill fee transport runA runB data u S live stock initial empty
  have disj (i : Fin m) (j : Fin n) : front i ≠ j.natAdd m := by
    intro eq
    have h := congrArg Fin.val eq
    change i.val = m+j.val at h
    omega
  obtain ⟨v,E,i,middle,start,same,paid,inFan,weight,holdP,holdS,actA⟩ :=
    runA data (embDn front u) (embStk front S) live stock initial
      (fun l ho hp hs => empty _ (fun i => front.injective.ne (ho i)) (fun i => front.injective.ne (hp i))
        (fun i => front.injective.ne (hs i)))
  obtain ⟨v',D,placedA,_,userA,viewA,awayA⟩ := exec_emb (body' := body) (ι := Sum.inl) front.injective
    (fun _ => rfl) start u rfl S rfl
  rw [← viewA] at inFan weight holdP holdS paid
  have own : y.trans place = x.trans front := Function.Embedding.ext owners
  have next : HelperFan (y.trans place) middle D := own ▸ inFan
  have pKeep j : D.L (place (q j)) = S.L (front (p j)) ∧ D.R (place (q j)) = S.R (front (p j)) := by
    rw [parents]; exact holdP j
  have sKeep j : D.L (place (t j)) = S.L (front (s j)) ∧ D.R (place (t j)) = S.R (front (s j)) := by
    rw [sources]; exact holdS j
  obtain ⟨z,F,j,result,finish,last,cost,out,compact,keepP,keepS,actB⟩ :=
    runB middle (embDn place v') (embStk place D) next (fun k => by
      change cleanupWeight (D.L (place (y _))) (D.R (place (y _))) ≤ _
      rw [owners]; exact weight k) (@transport (embStk (p.trans front) S) _ (embStk (s.trans front) S) _ pKeep sKeep initial)
      (fun l ho hp hs => by
        have old := awayA _ (fun i => disj i l)
        have blank := empty (l.natAdd m) (fun i => disj _ _) (fun i => disj _ _) (fun i => disj _ _)
        change D.L (place l) = [] ∧ D.R (place l) = []
        rw [privateTape l ho hp hs]
        exact ⟨old.1.trans blank.1,old.2.trans blank.2⟩)
  obtain ⟨z',G,placedB,_,userB,viewB,awayB⟩ := exec_emb (body' := body) (ι := Sum.inr) place.injective
    (fun _ => rfl) finish v' rfl D rfl
  rw [← viewB] at cost out compact keepP keepS
  have endpoint : HelperFan (y.trans place) result G := out
  refine ⟨z',G,i+j,result,placedA.seq placedB,userB.trans (last.trans (userA.trans same)),
    (CleanupBound.place front awayA paid).seq (CleanupBound.place place awayB cost),own ▸ endpoint,?_,?_,?_,?_⟩
  · intro k
    change cleanupWeight (G.L (front (x _))) (G.R (front (x _))) ≤ _
    rw [show front (x (k.castAdd 2)) = place (y (k.castAdd 2)) from (owners _).symm]; exact compact k
  · intro k
    change G.L (front (p k)) = _ ∧ G.R (front (p k)) = _
    rw [show front (p k) = place (q k) from (parents _).symm]
    exact ⟨(keepP k).1.trans (pKeep k).1,(keepP k).2.trans (pKeep k).2⟩
  · intro k
    change G.L (front (s k)) = _ ∧ G.R (front (s k)) = _
    rw [show front (s k) = place (t k) from (sources _).symm]
    exact ⟨(keepS k).1.trans (sKeep k).1,(keepS k).2.trans (sKeep k).2⟩
  · intro addr member
    rw [actB addr member,actA addr member]
    simp only [runPieces,List.foldl_append]

end IntegerMultBounds.MathlibTM2.M6.BitNode
