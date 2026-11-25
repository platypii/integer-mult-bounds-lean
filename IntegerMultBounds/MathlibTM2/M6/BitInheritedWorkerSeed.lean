module

public import IntegerMultBounds.MathlibTM2.M6.BitLoadedIntervalEntry

/-! Install the seven descriptor and cutoff words for one recursive window owner. -/
@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout IntervalDescriptor
open Shared50ModularControl (prime)

def inheritedHeaderPort : Fin 7 ↪ Fin 72 :=
  ⟨Fin.cases 6 descriptorPorts,by decide⟩

noncomputable def inheritedWorkerSeed (N : ℕ) (lane : Descriptor) (cut : List (Fin (prime+4))) :
    Stacks (72+N) prime :=
  let ports := inheritedHeaderPort.trans (Fin.castAddEmb N)
  ⟨[],[],fun _ => [],Function.extend ports (intervalSeedWords lane cut)
    (fun i => if i.val = 2 ∨ i.val = 28 then binSyms 1 1 else
      if i.val = 53 then binSyms 0 0 else [])⟩

theorem recordPayload_of_encodedWord {T V : ℕ} (slot : Fin T) (word : Fin V → ZMod 2)
    (S : Stacks T prime) (left : S.L slot = [])
    (right : S.R slot = List.ofFn (fun k => SparseRoleCircuit.encode (word k))) :
    RecordPayload slot (fun _ => blank) 0 word S := by
  intro z
  rw [encodedOwnerCell,left,right,sub_zero,readAt_nil_left,putWord_blank_zero]

theorem seededInheritedWorker {P U : Type} {N Q budget : ℕ}
    (body : P → Pr P (72+N) Q prime U) (entry : P) (lane : Descriptor) (cut : List (Fin (prime+4)))
    (worker : IntervalWorkerExec body entry lane 0 0 budget cut) :
    let bank := Fin.castAddEmb N (n := 72)
    let slot := bank 24
    let wide := {lane with afterD := lane.afterD*142080}
    let seed := inheritedWorkerSeed N lane cut
    ∀ (word : Fin (volume prime wide) → ZMod 2) u D,
      RecordPayload slot (fun _ => blank) 0 word D →
      (∀ k, k ≠ slot → D.L k = seed.L k ∧ D.R k = seed.R k) →
      ∃ z F n, Exec body (body entry) (mk u D) n (mk z F) ∧
        (∀ js : List _, js.Nodup → n+tapeCharge cleanupWeight js F ≤ tapeCharge cleanupWeight js D+budget) ∧
        z.user = u.user ∧ RecordPayload slot (fun _ => blank) 0
          (Shared50RecursiveNodeRows.transpose (one_dvd wide.rows) word) F := by
  intro bank slot wide seed word u D stored privateTapes
  let ports := inheritedHeaderPort.trans bank
  have value (k : Fin 7) : D.R (ports k) = intervalSeedWords lane cut k := by
    have ne : ports k ≠ slot := bank.injective.ne (show inheritedHeaderPort k ≠ 24 from (by decide : ∀ k, inheritedHeaderPort k ≠ 24) k)
    rw [(privateTapes _ ne).2]
    simp only [seed,inheritedWorkerSeed,ports,bank,Function.Injective.extend_apply (inheritedHeaderPort.trans (Fin.castAddEmb N)).injective]
  have other (k : Fin (72+N)) (ne : k ≠ slot) (away : ∀ i, ports i ≠ k) :
      D.L k = [] ∧ D.R k = (if k.val = 2 ∨ k.val = 28 then binSyms 1 1 else
        if k.val = 53 then binSyms 0 0 else []) := by
    obtain ⟨l,r⟩ := privateTapes k ne
    exact ⟨l,by simpa only [seed,inheritedWorkerSeed,show inheritedHeaderPort.trans (Fin.castAddEmb N) = ports from rfl,Function.extend,not_exists.mpr away,dite_false] using r⟩
  have fixed (k : Fin 72) (ne : k ≠ 24) (away : ∀ i, inheritedHeaderPort i ≠ k) :=
    other (bank k) (bank.injective.ne ne) (fun i => bank.injective.ne (away i))
  apply Exists.imp (fun z h => ?_) (worker word u D (by simpa [bank] using (fixed 2 (by decide) (by decide)).2)
    (by simpa [bank] using (fixed 53 (by decide) (by decide)).2)
    (by simpa [bank] using (fixed 28 (by decide) (by decide)).2)
    (by rw [(fixed 71 (by decide) (by decide)).2]; rfl) (value 0) stored
    (fun i => ⟨(privateTapes _ (bank.injective.ne ((by decide : ∀ j, descriptorPorts j ≠ 24) i))).1,value i.succ⟩)
    (fixed 59 (by decide) (by decide)).1 (fun i lo hi => by
      have eq := (fixed i (by intro h; subst i; omega)
        ((by decide : ∀ k : Fin 72, 59 ≤ k.val → k.val ≤ 65 → ∀ j, inheritedHeaderPort j ≠ k) i lo hi)).2
      simpa [bank,show i.val ≠ 2 by omega,show i.val ≠ 28 by omega,show i.val ≠ 53 by omega] using eq)
    (fun j => by
      have apart (k : Fin 72) : bank k ≠ j.natAdd 72 := by
        intro h
        have bad := congrArg Fin.val h
        change k.val = 72+j.val at bad
        omega
      simpa [Fin.val_natAdd,show 72+j.val ≠ 2 by omega,show 72+j.val ≠ 28 by omega,show 72+j.val ≠ 53 by omega] using other (j.natAdd 72) (apart 24).symm (fun i => apart (inheritedHeaderPort i))))
  obtain ⟨F,n,run,paid,user,out,_⟩ := h
  exact ⟨F,n,run,paid,user,out⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
