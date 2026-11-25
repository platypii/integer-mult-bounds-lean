module

public import IntegerMultBounds.MathlibTM2.M6.BitWideProgramJoin
public import IntegerMultBounds.MathlibTM2.M6.BitWideBankPiece

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)

/-- Append a scheduled bank operation using two private tapes. -/
theorem wideProgramBridge (piece : Piece) (scheduled : piece ∈ nodeProgram)
    (kind : (∃ d s, piece = .bridge d s) ∨ piece = .exchangeSides) :
    ∃ states : ℕ, ∀ {T Q b c : ℕ} {P U : Type} (body : P → Pr P T Q prime U)
      (program : Pr P T Q prime U) (fan : Fin (142081+2) ↪ Fin T)
      (parent : Fin b ↪ Fin T) (source : Fin c ↪ Fin T),
      (∀ i j, fan i ≠ parent j) → (∀ i j, fan i ≠ source j) → states ≤ Q →
      let front := Fin.castAddEmb 2 (n := T)
      let host := fun f => embProg front id (body f)
      ∃ code rate, ∀ V ready addresses ps price, 0 < V →
        WideProgramRun body program fan parent source V ready addresses ps price →
        WideProgramRun host code (fan.trans front) (parent.trans front) (source.trans front)
          V ready addresses (ps++[piece]) (price+rate*V) := by
  obtain ⟨states,build⟩ := wideBankPiece piece scheduled kind
  refine ⟨states,?_⟩
  intro T Q b c P U body program fan parent source fp fs room front host
  let pad := Fin.natAddEmb T (m := 2)
  have apart (i : Fin T) (j : Fin 2) : front i ≠ pad j := by
    intro eq
    have h := congrArg Fin.val eq
    change i.val = T+j.val at h
    omega
  obtain ⟨op,rate,applyOp⟩ := build host (fan.trans front) (pad 0) (pad 1)
    (fun i => apart _ _) (fun i => apart _ _) (pad.injective.ne (by decide)) room
  refine ⟨(embProg front id program).seq op,rate,?_⟩
  intro V ready addresses ps price pos run x u S live stock headers free
  obtain ⟨v,E,n,y,exec,same,bill,rep,compact,cp,sp,act⟩ :=
    run x (embDn front u) (embStk front S) live stock headers (fun k a b c =>
      free _ (fun i => front.injective.ne (a i)) (fun i => front.injective.ne (b i))
        (fun i => front.injective.ne (c i)))
  obtain ⟨q,D,placed,_,user,view,off⟩ := exec_emb (body' := host) (ι := id) front.injective
    (fun _ => rfl) exec u rfl S rfl
  rw [← view] at rep compact cp sp bill
  have blank j : D.L (pad j) = [] ∧ D.R (pad j) = [] := by
    have h := off _ (fun i => apart i j)
    have f := free (pad j) (fun i => apart _ _) (fun i => apart _ _) (fun i => apart _ _)
    exact ⟨h.1.trans f.1,h.2.trans f.2⟩
  obtain ⟨z,F,m,out,step,last,fee,done,weight,frame,effect⟩ :=
    applyOp pos y q D rep compact (blank 0).1 (blank 0).2 (blank 1).2
  refine ⟨z,F,n+m,out,placed.seq step,last.trans (user.trans same),(CleanupBound.place front off bill).seq fee,
    done,weight,?_,?_,?_⟩
  · intro j
    have h := frame _ (fun i => front.injective.ne (fp i j))
    exact ⟨h.1.trans (cp j).1,h.2.trans (cp j).2⟩
  · intro j
    have h := frame _ (fun i => front.injective.ne (fs i j))
    exact ⟨h.1.trans (sp j).1,h.2.trans (sp j).2⟩
  · intro addr member
    rw [effect,act addr member]
    simp only [runPieces,List.foldl_append,List.foldl_cons,List.foldl_nil]

end IntegerMultBounds.MathlibTM2.M6.BitNode
