module

public import IntegerMultBounds.MathlibTM2.M6.BitInheritedHeaderLoader
import IntegerMultBounds.MathlibTM2.M6.BitIdleDispatchSeed

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host
open Shared50ModularControl (prime)

/-- On a fixed bank, initialize constant tapes and copy each selected word
from its master. Many private tapes may select the same master. -/
theorem distributedHeaderSeed {Config : Type} {H k : ℕ}
    (words : Config → Fin k → List (Fin (prime+4))) (V : Config → ℕ) (positive : ∀ c, 0 < V c)
    (select : Fin H → Option (Fin k)) (fixed : Fin H → List (Fin (prime+4)))
    (tmp saved : Fin H) (distinct : tmp ≠ saved) (tmpFree : select tmp = none ∧ fixed tmp = [])
    (savedFree : select saved = none ∧ fixed saved = [])
    (clean : ∀ j i, select j = some i → fixed j = [])
    (rate : ℕ) (bill : ∀ c, seedLoadBill (words c) ≤ rate*V c) :
    LoadsPackedSeed words V (fun c => ⟨[],[],fun _ => [],fun j => (select j).elim (fixed j) (words c)⟩) := by
  classical
  let number := Fintype.equivFin {j // (select j).isSome}
  let slots := number.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have live i : (select (slots i)).isSome := (number.symm i).property
  let field i := (select (slots i)).get (live i)
  have hit i : select (slots i) = some (field i) := (Option.some_get _).symm
  have away j (free : select j = none) i : slots i ≠ j := by
    intro h
    have eq := hit i
    rw [h,free] at eq
    contradiction
  let base : Stacks H prime := ⟨[],[],fun _ => [],fixed⟩
  let seed (c : Config) : Stacks H prime := ⟨[],[],fun _ => [],fun j => (select j).elim (fixed j) (words c)⟩
  have atSlot c i : (seed c).R (slots i) = words c (field i) := by simp [seed,hit]
  obtain ⟨a,install⟩ := LoadsPackedSeed.fixed words V positive base
  refine ⟨a+(H*rate+1),?_⟩
  intro P U T Q body bank source apart
  obtain ⟨init,initRun⟩ := install body bank source apart
  obtain ⟨copy,run⟩ := installChildSeed body bank slots (source ∘ field) (bank tmp) (bank saved)
    (fun i j => apart _ _) (fun i => by
      simp [List.nodup_cons,(apart _ _).symm,bank.injective.ne (away _ tmpFree.1 i),
        bank.injective.ne (away _ savedFree.1 i),bank.injective.ne distinct])
  refine ⟨init.seq copy,?_⟩
  intro c u S ready vacant
  obtain ⟨v,D,n,initExec,user,paid,set,off⟩ := initRun c u S ready vacant
  obtain ⟨z,R,m,exec,same,cost,loaded,frame⟩ := run (seed c) v D
    (fun i => (off _ (fun j => apart j _)).2.trans ((ready _).trans (atSlot c i).symm))
    (fun i => (set _).2.trans (clean _ _ (hit i))) ((set tmp).2.trans tmpFree.2) ((set saved).2.trans savedFree.2)
  refine ⟨z,_,_,initExec.seq exec,same.trans user,?_,?_,?_⟩
  · have each i : 8*(words c (field i)).length+6 ≤ rate*V c := by
      apply le_trans _ (bill c)
      have h := Finset.single_le_sum (f := fun j => 8*(words c j).length+6)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (field i))
      exact h.trans (Nat.le_succ _)
    have total := seedLoadBill_le slots _ each
    have liveV := positive c
    intro js nd
    have x := paid js nd
    have y := cost js nd
    simp only [atSlot] at y
    change n+tapeCharge cleanupWeight js D ≤ tapeCharge cleanupWeight js S+a*V c at x
    change n+m+tapeCharge cleanupWeight js {D with R := R} ≤ tapeCharge cleanupWeight js S+_
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  · intro j
    refine ⟨(set j).1,loaded j (fun miss => ?_)⟩
    have none : select j = none := by
      cases eq : select j with
      | none => rfl
      | some i =>
        let v : {t // (select t).isSome} := ⟨j,by simp [eq]⟩
        exact False.elim (miss (number v) (congrArg Subtype.val (number.symm_apply_apply v)))
    simpa only [seed,none,Option.elim_none] using (set j).2
  · intro j outside
    exact ⟨(off j outside).1,(frame j (fun i => outside _)).trans (off j outside).2⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
