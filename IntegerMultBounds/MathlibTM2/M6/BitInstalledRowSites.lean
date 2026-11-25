module

public import IntegerMultBounds.MathlibTM2.M6.BitFramedRowCall

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

def InstalledRowSite {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U) (entry route : P)
    (base : Fin rowT ↪ Fin T) (out src dst : Fin (142081+2) ↪ Fin T) (sourceHeader : Fin 12 → Fin T)
    (aux : Fin 2 ↪ Fin T) (slots : List (Fin T)) : Prop :=
    ∀ (p : CutoffNodeInput) price, MoveRowRun host (.call entry) base out p price →
    ∀ (x : Fin 142081 → Fin p.cells → ZMod 2) (u : HS T Q prime U) (S : Stacks T prime), ParentStageWords (fun i => src (i.castAdd 2)) src p.cells x S →
    (∀ i, S.L (base i) = [] ∧ S.R (base i) = []) →
    (∀ i, S.L (out i) = [] ∧ S.R (out i) = []) → (∀ i, S.L (dst i) = [] ∧ S.R (dst i) = []) →
    S.R (aux 0) = [] → S.R (aux 1) = [] →
    (∀ j, S.R (sourceHeader j) = nodeSeedWords p j) →
    let copyFee := 142081*(8*p.cells+6)+1+(11+(10*p.cells.size+22))
    ∃ (z : HS T Q prime U) (F : Stacks T prime) (n : ℕ) (y : Fin 142081 → Fin p.cells → ZMod 2), Exec host (.call route) (mk u S) n (mk z F) ∧ z.user = u.user ∧
      CleanupBound S F n (copyFee+(133*142080+65+142)*p.cells+(price+1+(prime+9)*tapeCharge cleanupWeight slots S)+copyFee+4*(rowT+(142081+2))+1+2) ∧
      ParentStageWords (fun i => dst (i.castAdd 2)) dst p.cells y F ∧ packedChildOutput (p.w+1) p.cells x y ∧
      ∀ j, j ∉ Set.range dst → F.L j = S.L j ∧ F.R j = S.R j

/-- All scheduled sites use one frame table and one recursive dispatch label.
Each site supplies only its own input layout and its destination fan. -/
theorem installRowSites {I W U : Type} {T Q : ℕ}
    (site : I → Fin rowT ↪ Fin T) (result : I → Fin (142081+2) ↪ Fin T) :
    let B := rowT+((142081+2)+2)
    let caller := Fin.castAddEmb B (n := T)
    let privateBank := Fin.natAddEmb T (m := B)
    let base := (Fin.castAddEmb ((142081+2)+2) (n := rowT)).trans privateBank
    let rest := (Fin.natAddEmb rowT (m := (142081+2)+2)).trans privateBank
    let out := (Fin.castAddEmb 2 (n := 142081+2)).trans rest
    let aux := (Fin.natAddEmb (142081+2) (m := 2)).trans rest
    ∃ (k : ℕ) (ports : Fin k ↪ Fin (T+B)),
    (∀ j, j ∈ frameSlots ports ↔ j ∉ Set.range base ∧ j ∉ Set.range out) ∧
    let Label := Option ((I ⊕ W) ⊕ (Fin k × Bool))
    let Prog := Pr Label (T+B) Q prime U
    let slots := frameSlots ports
    let entry : Label := none
    let frame := fun f : Fin k × Bool => some (Sum.inr f) (α := (I ⊕ W) ⊕ (Fin k × Bool))
    let child : Prog := ((.call entry) : Prog).seq (clearWorkTapes slots)
    ∃ code : I → Prog, ∀ (wide band : Prog) (workers : W → Prog),
    let host : Label → Prog := fun l => l.elim (recursiveBandDispatch (rowCompare.trans base) wide band)
      (Sum.elim (Sum.elim code workers) (frameProcedure ports frame child))
    ∀ (i : I), let src := (rowFan.trans (site i)).trans caller
    let dst := (result i).trans caller
    let sourceHeader := fun j => caller (site i (rowHeaders j))
    InstalledRowSite host entry (some (.inl (.inl i))) base out src dst sourceHeader aux slots := by
  intro B caller privateBank base rest out aux
  obtain ⟨k,ports,covers,route⟩ := routeRecursiveRows (U := U) (Q := Q) base out
  refine ⟨k,ports,covers,?_⟩
  intro Label Prog slots entry frame child
  have exterior (j : Fin B) (l : Fin T) : privateBank j ≠ caller l := by
    intro eq
    have h := congrArg Fin.val eq
    change T+j.val = l.val at h
    omega
  have separate (i : Fin rowT) (j : Fin ((142081+2)+2)) : base i ≠ rest j := by
    apply privateBank.injective.ne
    intro eq
    have h := congrArg Fin.val eq
    change i.val = rowT+j.val at h
    omega
  have auxOff (i : Fin (142081+2)) (j : Fin 2) : out i ≠ aux j := by
    apply rest.injective.ne
    intro eq
    have h := congrArg Fin.val eq
    change i.val = (142081+2)+j.val at h
    omega
  have distinct := aux.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  have four {a b : Fin (T+B)} (ab : a ≠ b) (a0 : a ≠ aux 0) (a1 : a ≠ aux 1)
      (b0 : b ≠ aux 0) (b1 : b ≠ aux 1) : [a,b,aux 0,aux 1].Nodup := by
    simp [List.nodup_cons,ab,a0,a1,b0,b1,distinct]
  have compile (i : I) := route entry frame ((rowFan.trans (site i)).trans caller) ((result i).trans caller)
    (aux 0) (aux 1) (fun _ _ => exterior _ _) (fun _ _ => (exterior _ _).symm)
    (fun _ _ => (exterior _ _).symm) (fun _ _ => separate _ _) (fun _ => ⟨separate _ _,separate _ _⟩)
    (fun j => ⟨auxOff j 0,auxOff j 1⟩) (fun _ => ⟨(exterior _ _).symm,(exterior _ _).symm⟩)
    (fun j => four (exterior _ _).symm (exterior _ _).symm (exterior _ _).symm (separate _ _) (separate _ _))
    (fun j => four (exterior _ _) (auxOff _ _) (auxOff _ _) (exterior _ _).symm (exterior _ _).symm)
    (fun j => caller (site i (rowHeaders j))) (fun _ _ => exterior _ _)
    (fun j => four (exterior _ _).symm (exterior _ _).symm (exterior _ _).symm (separate _ _) (separate _ _))
    (fun _ _ => exterior _ _)
  choose code run using compile
  refine ⟨code,?_⟩
  intro wide band workers host i src dst sourceHeader p price smaller x u S rows free emptyOut emptyDst ht hs headers fee
  obtain ⟨z,F,n,y,exec,user,paid,answer,effect,restored⟩ :=
    run i host (fun _ => rfl) p price smaller x u S rows free emptyOut emptyDst ht hs headers
  refine ⟨z,F,n+2,y,Exec.call exec,user,?_,answer,effect,restored⟩
  intro js nd
  have h := paid js nd
  dsimp only [slots,fee] at *
  omega

end IntegerMultBounds.MathlibTM2.M6.BitNode
