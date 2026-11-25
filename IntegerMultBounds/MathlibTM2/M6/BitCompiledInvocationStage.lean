module

public import IntegerMultBounds.MathlibTM2.M6.BitNodeInvocationLayout
public import IntegerMultBounds.MathlibTM2.M6.BitInvocationSweep

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

theorem compileInvocationStage {L : ℕ} {G : StageRun → ℕ} (stage : Fin 9) (states : StageRun → ℕ)
    (row : Fin rowT ↪ Fin L) (result : Fin (142081+2) ↪ Fin L) (fan : ∀ i, Fin (142081+2) ↪ Fin (G i))
    (banks : ∀ i, CopyIndex ⊕ MoveIndex → Fin (rowSwapBlock.tapes+35+L) ↪ Fin (G i))
    (compile : ∀ i, InvocationCompiler stage i (states i) row result (fan i) (banks i)) :
    let site := fun i j => (Sum.inl (stage,i,j) : NodeIntervalSite)
    let N := rowSwapBlock.tapes+35
    let r := Fin.castAddEmb L (n := N)
    let src := (scheduledRecordPorts (Function.Embedding.refl (Fin N))) 24
    let share := Record.payloadBank src (row rowSource)
    ∀ {H : ℕ} (arena : ∀ i, Fin (G i) ↪ Fin H) (shared : Fin (142081+2) ↪ Fin H), (∀ i, (fan i).trans (arena i) = shared) →
    let n := Copy.lifecycles.length
    ∀ {T Q : ℕ} {P U : Type} (outer : Fin (H+n*2) ↪ Fin T) (intervals : NodeIntervalSite → Pr P T Q prime U)
      (ports : NodeIntervalSite → Fin N ↪ Fin H) (base : NodeIntervalSite → Fin rowT ↪ Fin H)
      (out : NodeIntervalSite → Fin (142081+2) ↪ Fin H) (fixed : Fin rowT ↪ Fin H)
      (returned : Fin (142081+2) ↪ Fin H) (aux : Fin 2 ↪ Fin H)
      (slots : List (Fin T)) (source : Fin 6 ↪ Fin T) (cut : Fin T) (entry : P),
    let old := (Fin.castAddEmb (n*2)).trans outer
    let full := shared.trans old
    let regs := fun j => (ports j).trans old
    let rows := fun j => (base j).trans old
    let results := fun j => (out j).trans old
    (∀ i, states i ≤ Q) →
    (∀ i j, ports (site i j) = (r.trans (banks i j)).trans (arena i) ∧
      base (site i j) = ((row.trans share).trans (banks i j)).trans (arena i) ∧
      out (site i j) = ((result.trans share).trans (banks i j)).trans (arena i)) →
    (∀ k, k ∉ Set.range (fixed.trans old) → k ∉ Set.range (returned.trans old) → k ∈ slots) →
    (∀ k, k ∈ Set.range fixed ∨ k ∈ Set.range returned ∨ k ∈ Set.range aux → ∀ m, k ∉ Set.range (arena m)) →
    (∀ k, k = cut ∨ k ∈ Set.range source → k ∉ Set.range outer) → cut ≠ source 4 → cut ≠ source 5 →
    (∀ i m, m ≠ i → ∀ j, (∀ k, k ≠ rowSource → base (site i j) k ∉ Set.range (arena m)) ∧
      ∀ k, out (site i j) k ∉ Set.range (arena m)) →
    ∃ (ctr : StageRun → CopyIndex → Fin 2 ↪ Fin T) (work : StageRun → List (Fin T))
      (growth : StageRun → ℕ) (headers : StageRun → Fin 3 → PhaseHeaderDestinations full)
      (code : StageRun → Pr P T Q prime U),
      (∀ i h, (headers i h).tapes ⊆ Set.range ((arena i).trans old)) ∧
      StageExecution stage intervals entry regs rows (fixed.trans old) results (returned.trans old)
        full (aux.trans old) slots source cut ctr work growth headers code := by
  intro site N r src share H arena shared owner n T Q P U outer intervals ports base out fixed returned aux
    slots source cut entry old full regs rows results room routes covers common sources tmp saved separate
  choose ctr work growth headers code headerTapes off controls ext away run using fun i =>
    InvocationCompiler.onStage stage i (states i) row result (fan i) (banks i) (compile i) (arena i) shared (owner i)
      outer intervals ports base out fixed returned aux slots source cut entry (room i) (routes i)
      covers (fun k hk => common k hk i) sources tmp saved
  refine ⟨ctr,work,growth,headers,code,headerTapes,?_⟩
  apply runInvocationStage stage intervals entry regs rows (fixed.trans old) results (returned.trans old)
    full (aux.trans old) slots source cut ctr work growth headers code run off controls
    (fun k hk => ⟨(ext (0,0) k hk).1,fun i => (ext i k hk).2⟩)
  exact stageInvocationRows old arena full work stage base out fixed returned aux away separate common

end IntegerMultBounds.MathlibTM2.M6.BitNode
