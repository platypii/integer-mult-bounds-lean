module

public import IntegerMultBounds.MathlibTM2.M6.BitCompactCopyFanout
public import IntegerMultBounds.MathlibTM2.M6.BitOrdinaryIdleRead

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)

/-- Run a scheduled bridge or exchange on the parent's fan. Repacking the
owners after the addition preserves the linear bill for the next stage. -/
theorem wideBankPiece (piece : Piece) (scheduled : piece ∈ nodeProgram)
    (kind : (∃ d s, piece = .bridge d s) ∨ piece = .exchangeSides) :
    ∃ states : ℕ, ∀ {T Q : ℕ} {P U : Type} (body : P → Pr P T Q prime U)
      (fan : Fin (142081+2) ↪ Fin T) (tmp buf : Fin T),
      (∀ i, fan i ≠ tmp) → (∀ i, fan i ≠ buf) → tmp ≠ buf → states ≤ Q →
      ∃ code rate, ∀ {V : ℕ}, 0 < V → ∀ (x : Fin 142081 → Fin V → ZMod 2) u S,
        HelperFan fan x S →
        (∀ i : Fin 142081, let j := fan (i.castAdd 2); cleanupWeight (S.L j) (S.R j) ≤ 2*V+4) →
        S.L tmp = [] → S.R tmp = [] → S.R buf = [] →
        ∃ z F t y, Exec body code (mk u S) t (mk z F) ∧ z.user = u.user ∧
          CleanupBound S F t (rate*V) ∧ HelperFan fan y F ∧
          (∀ i : Fin 142081, let j := fan (i.castAdd 2); cleanupWeight (F.L j) (F.R j) ≤ 2*V+4) ∧
          (∀ j, (∀ i, fan i ≠ j) → F.L j = S.L j ∧ F.R j = S.R j) ∧
          ∀ addr, readRoles addr y = piece.run (readRoles addr x) := by
  obtain ⟨states,build⟩ := nodeBankPiece_host piece scheduled kind
  refine ⟨states,?_⟩
  intro T Q P U body fan tmp buf ht hb distinct fits
  let ports := Function.Embedding.refl (Fin (142081+2))
  let closed : Empty → Pr Empty (142081+2) Q prime U := Empty.elim
  obtain ⟨worker,run⟩ := build ports closed fits
  obtain ⟨rate,charge⟩ := placedClosedWorkerCost (P := P) fan worker true
  let ids := List.finRange 142081
  let port (i : Fin 142081) := fan (i.castAdd 2)
  let compact := ids.foldr (fun i tail => (compactOwner (port i) tmp buf).seq tail) (.act .done : Pr P T Q prime U)
  let coeff := 12*(76*17760*(142081+7)+6)+1
  refine ⟨(embProg fan Empty.elim worker).seq compact,rate*coeff+142081*39+1,?_⟩
  intro V pos x u S live stock tl tr br
  obtain ⟨v,D,n,y,start,bill,user,rep,reads,_,_⟩ := run pos x (embDn fan u) (embStk fan S) live
  obtain ⟨q,E,placed,_,same,view,off⟩ := exec_emb (body' := body) (ι := Empty.elim) fan.injective
    (fun e => nomatch e) start u rfl S rfl
  rw [← view] at rep
  have paid : CleanupBound S E n (rate*n) := charge body _ _ _ _ _ placed
  have regs i : [port i,tmp,buf].Nodup := by simp [port,List.nodup_cons,ht,hb,distinct]
  obtain ⟨z,F,k,finish,last,total,ready,packed,frame⟩ := compactReturnedOwners body fan tmp buf regs ids
    (List.nodup_finRange _) y q S E n _ (2*V+4) paid rep (fun i _ => stock i)
    ((off tmp ht).1.trans tl) ((off tmp ht).2.trans tr) ((off buf hb).2.trans br)
  have time : n ≤ coeff*V := by
    dsimp only [coeff]
    split at bill <;> omega
  refine ⟨z,F,n+k,y,placed.seq finish,last.trans (same.trans user),?_,ready,?_,?_,fun addr => reads (fun _ => addr)⟩
  · intro js nd
    apply (total js nd).trans
    apply Nat.add_le_add_left
    simp only [ids,List.length_finRange,Nat.add_mul, Nat.mul_assoc]
    have h := Nat.mul_le_mul_left rate time
    omega
  · intro i
    obtain ⟨l,r⟩ := packed i (List.mem_finRange i)
    change cleanupWeight (F.L (port i)) (F.R (port i)) ≤ _
    rw [l,r]
    simp [cleanupWeight]
  · intro j away
    have h := frame j (fun i _ => away _)
    exact ⟨h.1.trans (off j away).1,h.2.trans (off j away).2⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
