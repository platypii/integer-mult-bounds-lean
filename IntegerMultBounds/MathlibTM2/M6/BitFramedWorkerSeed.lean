module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledWideNode
public import IntegerMultBounds.MathlibTM2.M6.BitWindowWorkerSeed

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

private theorem extendRowSeed {n T : ℕ} (base : Fin n ↪ Fin T) (seed : Stacks n prime) :
    ∃ parent : Stacks T prime, embStk base parent = seed ∧
      ∀ k, k ∉ Set.range base → parent.L k = [] ∧ parent.R k = [] := by
  classical
  let parent : Stacks T prime :=
    ⟨seed.inp,seed.out,embExt base seed.L (fun _ => []),embExt base seed.R (fun _ => [])⟩
  have view : embStk base parent = seed := by
    apply Stacks.ext
    · rfl
    · rfl
    · funext k; exact embExt_apply base.injective seed.L (fun _ => []) k
    · funext k; exact embExt_apply base.injective seed.R (fun _ => []) k
  refine ⟨parent,view,?_⟩
  intro k off
  have away : ∀ j, base j ≠ k := fun j eq => off ⟨j,eq⟩
  exact ⟨embExt_off seed.L (fun _ => []) away,embExt_off seed.R (fun _ => []) away⟩

private theorem rowParentSeed {T : ℕ} (base : Fin rowT ↪ Fin T) (p : CutoffNodeInput) (clock : List (Fin (prime+4))) (len : clock.length = p.w) :
    ∃ parent : Stacks T prime,
      parent.R (base (rowRegisters 0)) = clock ∧
      MoveControls p ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters)
        rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer (embStk base parent) ∧
      ∀ j, (∀ h, base (parentMoveHeaders ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters) rowDirectory (rowRegisters 38) h) ≠ j) → parent.L j = [] ∧ parent.R j = [] := by
  classical
  let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters
  obtain ⟨seed,seedReady,clockEq,offHeader⟩ := parentControlSeed p r rowDirectory (rowRegisters 38)
    rowCounters rowTemp rowBuffer (by decide) clock len
  obtain ⟨parent,view,empty⟩ := extendRowSeed base seed
  refine ⟨parent,(congrArg (fun E => Stacks.R E (rowRegisters 0)) view).trans clockEq,?_⟩
  refine ⟨view ▸ seedReady,?_⟩
  intro k off
  by_cases mem : k ∈ Set.range base
  · obtain ⟨l,rfl⟩ := mem
    have free := offHeader l (fun j eq => off j (congrArg base eq))
    change (embStk base parent).L l = [] ∧ (embStk base parent).R l = []
    rw [view]
    exact free
  · exact empty k mem

/-- The same caller headers and initial record prepare a framed worker for either kind of window. -/
theorem framedRowWorkerSeed {T : ℕ} (base : Fin rowT ↪ Fin T) (p : CutoffNodeInput) (caller : Stacks rowT prime) :
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters
    let header := parentMoveHeaders r rowDirectory (rowRegisters 38)
    let N := rowSwapBlock.tapes+35
    let ports := Fin.castAddEmb T (n := N)
    let owner := (scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24
    let share := Record.payloadBank owner (base rowSource)
    let W := p.stageWidth
    let record := binSyms (A := prime) p.root.width.size p.cutoff
    let X := moveRecordSeed p.w W record [] []
    MoveControls p r rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer caller →
    ∃ parent : Stacks T prime,
    let worker : Stacks (N+T) prime := ⟨parent.inp,parent.out,Fin.addCases X.L parent.L,Fin.addCases X.R parent.R⟩
    parent.R (base (rowRegisters 0)) = caller.R (rowRegisters 0) ∧
    (MoveControls p r rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer (embStk base parent) ∧
      ∀ k, (∀ h, base (header h) ≠ k) → parent.L k = [] ∧ parent.R k = []) ∧
    (∀ k, worker.L (ports k) = X.L k ∧ worker.R (ports k) = X.R k) ∧
    (∀ k, k ≠ base rowSource → (embStk share worker).L k = parent.L k ∧ (embStk share worker).R k = parent.R k) ∧
    RecordReady (A := prime) (b := prime) (w := p.w) (W := W) (d := 16)
      (scheduledRecordPorts ports) (prime^(p.w+1)).size W.size record SparseRoleCircuit.encode (fun _ => blank)
      (fun _ => blank) 0 0 (fun _ => 0) worker ∧
    (∀ k : Fin N, 35 ≤ k.val → worker.L (ports k) = [] ∧ worker.R (ports k) = []) ∧
    MoveControls p r rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer (embStk base (embStk share worker)) ∧
    ∀ k, k ∉ Set.range (rowSmall.trans base) → (embStk share worker).L k = [] ∧ (embStk share worker).R k = [] := by
  intro r header N ports owner share W record X callerReady
  obtain ⟨parent,clockEq,ready⟩ := rowParentSeed base p (caller.R (rowRegisters 0)) callerReady.clock
  let worker : Stacks (N+T) prime :=
    ⟨parent.inp,parent.out,Fin.addCases X.L parent.L,Fin.addCases X.R parent.R⟩
  have onRecord k : worker.L (ports k) = X.L k ∧ worker.R (ports k) = X.R k := by
    simp [worker,ports]
  have old := moveRecordStacks (w := p.w) (W := W) record (fun _ => blank) 0 [] []
    (fun z => by simp [readAt_nil_left,wordTape_nil]; rfl)
  have stored := old.1.returnPayload (outBank := scheduledRecordPorts ports) (F := worker)
    (output := fun _ => 0) (fun _ _ => onRecord _) (fun z => by
      change _ = readAt blank (worker.L (ports owner)) (worker.R (ports owner)) _
      rw [(onRecord owner).1,(onRecord owner).2]
      exact (old.1.src z).symm)
  have agree k (ne : k ≠ base rowSource) :
      (embStk share worker).L k = parent.L k ∧ (embStk share worker).R k = parent.R k := by
    simp [embStk,share,Record.payloadBank_private _ _ _ ne,worker]
  refine ⟨parent,clockEq,ready,onRecord,agree,stored,fun k hk =>
    ⟨(onRecord k).1.trans (old.2 k hk).1,(onRecord k).2.trans (old.2 k hk).2⟩,?_⟩
  constructor
  · apply ready.1.restore
    intro k mem
    apply agree _ (base.injective.ne ?_)
    rintro rfl
    exact (by decide : rowSource ∉ parentMoveReset
      ((Fin.castLEEmb (Nat.le_succ 38)).trans rowRegisters) rowDirectory
      (rowRegisters 38) rowCounters rowTemp rowBuffer) mem
  · intro k off
    obtain ⟨hl,hr⟩ := agree k (fun eq => off ⟨56,eq.symm⟩)
    have free := ready.2 k (fun h eq => by
      apply off
      subst k
      fin_cases h <;> exact ⟨_,rfl⟩)
    exact ⟨hl.trans free.1,hr.trans free.2⟩

end IntegerMultBounds.MathlibTM2.M6.BitNode
