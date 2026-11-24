module

public import IntegerMultBounds.MathlibTM2.M6.BitInstalledScalarPhase
public import IntegerMultBounds.MathlibTM2.M6.BitInstalledCopySweep

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance installedStageBlocksNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

local notation "B" => rowSwapBlock.tapes+35

/-- Install one dispatcher for COPY and both scalar phases of every selected stage. -/
theorem installedStageBlocks {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (source temp buffer : Fin T)
    (unique : (parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer).Nodup)
    (sourceOff : source ∉ parentMoveReset ((Fin.castLEEmb (by decide : 38 ≤ 39)).trans registers) directory (registers 38) counters temp buffer) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type) (D R : ℝ),
    let caller := Fin.castAddEmb N (n := T)
    let regs := registers.trans caller
    let fields := caller ∘ directory
    let count := counters.trans caller
    let bank := split.trans caller
    let payload := caller source
    let tmp := caller temp
    let buf := caller buffer
    let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans regs
    let cut := regs 38
    let place := Fin.castAddEmb 10 (n := T+N)
    let Label := Option (P ⊕ K)
    let Prog := Pr Label (T+N) Q prime U
    (∀ j k, fields j ≠ r k) → (∀ k, count 2 ≠ regs k) → (∀ j, fields j ≠ count 2) →
    (∀ j k, bank j ≠ regs k) → (∀ j, bank j ≠ count 2) →
    (∀ j, bank j ≠ tmp) → (∀ j, bank j ≠ buf) → tmp ≠ buf →
    (∀ k, tmp ≠ regs k ∧ buf ≠ regs k) → tmp ≠ count 2 → buf ≠ count 2 →
    (∀ j, payload ≠ bank j) → payload ≠ count 2 → (∀ k, payload ≠ regs k) →
    [payload,tmp,count 0].Nodup → [payload,tmp,bank (Fin.succ 0)].Nodup →
    (let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) →
    rowSwapBlock.states ≤ Q →
    ∀ (wide : Prog) (workers : K → Prog), ∃ (dst : Fin (142081+2) ↪ Fin (T+N)) (host : Label → Prog),
    (∀ k, host (some (.inr k)) = workers k) ∧
    HeaderRowClosure host none wide (((withHelperPort (intervalOwners 142080)).trans split).trans caller)
      dst (moveSeedHeaders r fields cut) (moveComparePorts.trans regs) (Set.range (Fin.natAddEmb T (m := N)))
      blocks D R ∧
    CopyFanoutsOn blocks registers directory counters split source temp buffer D R dst host ∧
    ∀ stage phase afterCopy, ScalarMoveBlocksOn blocks stage phase afterCopy registers directory counters split source temp buffer D R dst host := by
  classical
  obtain ⟨core,build⟩ := installedBasisInterval (U := U) (K := K) blocks registers directory counters split source temp buffer unique sourceOff
  obtain ⟨copyStates,copy⟩ := BasisIntervalsOn.copyFanouts (U := U) (K := K) blocks registers directory counters split source temp buffer
  let I := Fin 9 × StageRun × Bool
  choose scalarStates scalar using fun i : I =>
    BasisIntervalsOn.scalarMoveBlocks (U := U) (K := K) blocks i.1 i.2.1 i.2.2 registers directory counters split source temp buffer
  refine ⟨max core (max copyStates (Finset.univ.sup scalarStates)),?_⟩
  intro Q room
  obtain ⟨N,P,D,R,install⟩ := build ((le_max_left ..).trans room)
  refine ⟨N,P,D,R,?_⟩
  intro caller regs fields count bank payload tmp buf r cut place Label Prog fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity swapCapacity wide workers
  obtain ⟨dst,host,labels,closure,make⟩ := install fieldsOff countOff inheritedOff bankOff bankCount tmpOff bufOff distinct temps tmpCount bufCount payloadBank payloadCount payloadOff apart copyPorts capacity swapCapacity wide workers
  refine ⟨dst,host,labels,closure,?_⟩
  obtain ⟨copyRoom,scalarRoom⟩ := max_le_iff.mp ((le_max_right ..).trans room)
  refine ⟨copy copyRoom make,?_⟩
  intro stage phase afterCopy
  let i : I := (stage,phase,afterCopy)
  exact scalar i ((Finset.le_sup (f := scalarStates) (Finset.mem_univ i)).trans scalarRoom) make

end IntegerMultBounds.MathlibTM2.M6.BitNode
