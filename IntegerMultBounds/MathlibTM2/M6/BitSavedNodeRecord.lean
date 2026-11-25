module

public import IntegerMultBounds.MathlibTM2.M6.BitNodeSeedWords

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host
open Shared50ModularControl (prime)

private theorem nodeRecordBill (p : CutoffNodeInput) :
    seedLoadBill (nodeSeedWords p) ≤ (133*142080+65+142)*p.cells := by
  have archive := archiveSeedLoadCost p
  let fee := fun (w : List (Fin (prime+4))) => 8*w.length+6
  have split : seedLoadBill (nodeSeedWords p) =
      seedLoadBill (fun i => (parentArchiveSeed p.node p.w).R (parentArchivePorts i))+
      fee (binSyms p.root.width.size p.cutoff)+fee (binSyms p.idleWidth.size p.idleWidth)+
      fee (List.replicate (p.w+1) blank) := by
    unfold seedLoadBill
    rw [Fin.sum_univ_add (a := 10) (b := 2)]
    simp only [nodeSeedWords,Fin.addCases_left,Fin.addCases_right]
    rw [Fin.sum_univ_succ (n := 9),Fin.sum_univ_two]
    simp only [sweepSeedWords,Fin.cons_zero,Fin.cons_succ,Matrix.cons_val_zero,Matrix.cons_val_one,fee]
    omega
  rw [split]
  simp only [fee,binSyms,List.length_ofFn,List.length_replicate]
  have room := p.remainderSetup_le 1
  omega

/-- Save the incoming record before its registers become MOVE scratch. -/
theorem saveNodeRecord {P U : Type} {T Q : ℕ} (body : P → Pr P T Q prime U)
    (source : Fin 12 → Fin T) (record : Fin 12 ↪ Fin T) (tmp aux : Fin T)
    (apart : ∀ i j, record i ≠ source j) (ports : ∀ i, [source i,record i,tmp,aux].Nodup) :
    ∃ code, ∀ (p : CutoffNodeInput) u S,
      (∀ i, S.R (source i) = nodeSeedWords p i) → (∀ i, S.R (record i) = []) →
      S.R tmp = [] → S.R aux = [] →
      ∃ z F t, Exec body code (mk u S) t (mk z F) ∧ z.user = u.user ∧
        CleanupBound S F t ((133*142080+65+142)*p.cells) ∧ F.L = S.L ∧
        (∀ i, F.R (record i) = nodeSeedWords p i) ∧ ∀ k, (∀ i, record i ≠ k) → F.R k = S.R k := by
  obtain ⟨code,load⟩ := installChildSeed body record (Function.Embedding.refl _) source tmp aux apart ports
  refine ⟨code,?_⟩
  intro p u S words free ht ha
  let seed : Stacks 12 prime := ⟨[],[],fun _ => [],nodeSeedWords p⟩
  obtain ⟨z,R,t,exec,user,paid,filled,off⟩ := load seed u S words free ht ha
  exact ⟨z,_,t,exec,user,fun js nd => (paid js nd).trans (Nat.add_le_add_left (nodeRecordBill p) _),
    rfl,fun i => filled i (fun h => (h i rfl).elim),off⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
