module

public import IntegerMultBounds.MathlibTM2.M6.BitFramedWideProgram

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance framedNodeEndpointNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

/-- Execute the complete framed node on packed rows, including entry and return overhead. -/
theorem framedWideNodeEndpoint :
    ∃ need : ℕ, ∀ {P U : Type} {T Q : ℕ}, need ≤ Q → ∀ (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entryCode framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entryCode.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed),
    (let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) → rowSwapBlock.states ≤ Q →
    wideNodeStates ≤ Q →
    ((fun {q : ℕ} (_ : Program 38 q prime) => q) (RecursiveRowsNodeHeaders.program 142080)) ≤ Q →
    ∃ (H : ℕ) (F : Type) (fan returned : Fin (142081+2) ↪ Fin H)
      (minWide : ℝ), ∀ {B : ℕ} (incoming : Fin (142081+2) ↪ Fin B) (headers : Fin 12 → Fin B),
      let size := H+(12+(80+273))
      let work := Fin.castAddEmb (12+(80+273)) (n := H)
      let callerBank := Fin.castAddEmb size (n := B)
      let privateBank := Fin.natAddEmb B (m := size)
      ∃ place : Fin size ↪ Fin (B+size), (∀ i, place (work (fan i)) = callerBank (incoming i)) ∧
      (∀ i : Fin 142081, place (work (returned (i.castAdd 2))) = privateBank (work (returned (i.castAdd 2)))) ∧
      (∀ j : Fin 2, place (work (returned (j.natAdd 142081))) = callerBank (incoming (j.natAdd 142081))) ∧
      ∀ {L : Type} (label : Option F → L),
      let extend := Fin.castAddEmb ((142081+2)+2) (n := B+size)
      let resultBank := Fin.natAddEmb (B+size) (m := (142081+2)+2)
      let result := (Fin.castAddEmb 2 (n := 142081+2)).trans resultBank
      let Proc := Pr L ((B+size)+((142081+2)+2)) Q prime U
      ∀ cmp : Fin 10 ↪ Fin (B+size),
      ∃ (branch : Proc) (procedures : Option F → Proc), ∀ outer : L → Proc,
        (∀ f, outer (label f) = procedures f) →
        ∀ (p : CutoffNodeInput) (blocks : ℕ), p.root.Positive → 142080^(p.depth+1) ∣ p.root.rows →
        p.root.beforeH = blocks*prime^(64*p.root.width) → 64*p.cutoff < 49*(p.w+1) →
        ∀ D R : ℝ, minWide ≤ D → (∀ c : CutoffNodeInput, c.node.width < p.node.width →
          c.root.Positive → 142080^(c.depth+1) ∣ c.root.rows →
          c.root.beforeH = blocks*prime^(64*c.root.width) → c.cutoff < c.node.width →
          MoveRowRun host entryCode base out c (cutoffTreeBudget D R c.cutoff (c.depth-c.path.length) c.node)) →
        HeaderRowRun outer branch ((incoming.trans callerBank).trans extend) result
          (extend ∘ callerBank ∘ headers) (cmp.trans extend) (fun j => B ≤ j.val) p (wideRowBudget D R p) := by
  obtain ⟨need,make⟩ := framedWideNodeProgram
  refine ⟨need,?_⟩
  intro P U T Q enough host base dst apart ports baseOff outOff entryCode framed chain capacity swapRoom room headerRoom
  obtain ⟨H,fan,parent,src,F,machine,program,cost,⟨C,bound⟩,fs,ps,fp,run⟩ :=
    make enough host base dst apart ports baseOff outOff entryCode framed chain capacity swapRoom room
  let r := (Fin.castLEEmb (by decide : 38 ≤ 39)).trans rowRegisters
  obtain ⟨code,pack⟩ := packedWideNodeFromControls machine program fan parent src fp fs ps r rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer
  let place := SweepFile.Exit.chart 0 H
  obtain ⟨worker,entry,enter⟩ := runWideRecord (fun f => embProg place id (machine f)) code
    (fan.trans place) (returnedFan fan) (parent.trans place) (src.trans place)
    (fun i j => place.injective.ne (fp i j)) (fun i j => place.injective.ne (fs i j))
    (fun i j => place.injective.ne (ps i j)) r rowDirectory (rowRegisters 38) rowCounters rowTemp rowBuffer (by decide) (by decide) headerRoom
  refine ⟨_,F,fan.trans place,returnedFan fan,max 0 C+(((133*142080+65+142)+entry+(142081*14+44)+21 : ℕ) : ℝ)+1,?_⟩
  intro B incoming headers size work callerBank privateBank
  obtain ⟨loc,shared,privateAt,save,compile⟩ := wideHeaderBranch (U := U) (Q := Q) (fan.trans place) (returnedFan fan) incoming headers
  refine ⟨loc,shared,?_,?_,?_⟩
  · intro i
    apply privateAt
    intro j eq
    have h := work.injective eq
    rw [returnedFan_owner] at h
    exact nomatch (Fintype.equivFin _).injective h
  · intro j
    rw [returnedFan_counter]
    exact shared _
  intro L label extend resultBank result Proc cmp
  let proc : Option F := none
  let core : Option F → Pr (Option F) (B+size) Q prime U
    | none => embProg loc some worker
    | some f => embProg loc some (embProg work id (embProg place id (machine f)))
  let call := (stateMapProg id id Empty.elim save).seq (.call proc)
  obtain ⟨branch,finish⟩ := HeaderRowRun.commonReturn core call (incoming.trans callerBank)
    (((returnedFan fan).trans work).trans loc) (callerBank ∘ headers) cmp (Set.range privateBank) label
  have load := compile core proc
  refine ⟨branch,fun f => embProg extend label (core f),?_⟩
  intro outer installed p blocks pos rows align wide D R wideRoom smaller
  let fuel := p.depth-(p.path.length+1)
  let childSum := ∑ i : Fin nodeChildren5.length, cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node i)
  let price := entry*p.cells+(cost p+childSum+(142081*(10*p.cells+10)+1))+2
  have limit := wideRecordPrice_le p ((133*142080+65+142)+entry+(142081*14+44)) (cost p) childSum C D (bound p) wideRoom
  have loaded := load p price
  suffices call : _ by
    have branchRun := finish outer installed p _ (loaded call cmp)
    intro x u S vacant rows words clock cutWord clear
    obtain ⟨z,F,n,exec,same,paid,out⟩ := branchRun x u S (by
      intro j hj
      apply vacant
      rcases hj with ⟨k,⟨i,rfl⟩,rfl⟩ | ⟨i,rfl⟩
      · change B ≤ B+i.val
        omega
      · change B ≤ (B+size)+i.val
        omega) rows words clock cutWord clear
    refine ⟨z,F,n,exec,same,fun js nd => ?_,out⟩
    have charge := paid js nd
    dsimp only [price] at charge
    simp only [Nat.add_mul] at limit
    have positive : 0 < p.cells := Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _)
      (Nat.mul_pos p.idlePositive (by decide))
    have sizeBound : p.cells.size ≤ p.cells := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold wideRowBudget
    rw [show p.depth-(p.path.length+1) = fuel from rfl]
    omega
  intro x u S words saved vacant fresh
  apply callPlacedRows (label := some) loc ((returnedFan fan).trans work) (fun _ => rfl) rfl u S _ (packedChildOutput (p.w+1) p.cells x)
  apply enter p (cost p+childSum+(142081*(10*p.cells+10)+1)) (packedChildOutput (p.w+1) p.cells) ?_ x
    (embDn loc u) (embStk loc S) (words.next loc _ (fun _ => rfl) (fun _ => rfl)) saved vacant fresh
  intro x u S words ready loaded free
  let time := fun i : ℕ => if h : i < nodeChildren5.length then
    cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node ⟨i,h⟩) else 0
  have exec := run p blocks pos rows align wide D R smaller
  have result := pack p _ ready _ exec
  have bill : (nodeProgram.map (wideChildBill time)).sum =
      ∑ i : Fin nodeChildren5.length, cutoffTreeBudget D R p.cutoff fuel (scheduledChild prime p.node i) := by
    rw [wideChildBill_sum]
    exact Finset.sum_congr rfl (fun i _ => dite_eq_left i.isLt)
  dsimp only [childSum]
  rw [← bill]
  exact result x u S words (wideWorkerSeed_loaded fan parent src p S loaded free)

/-- Close the width induction when both branches run at the same installed row entry. -/
theorem framedRowDispatch {P U : Type} {T Q : ℕ} (host : P → Pr P T Q prime U) (entry : P)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (wide band : Pr P T Q prime U)
    (installed : host entry = recursiveBandDispatch (rowCompare.trans base) wide band)
    (blocks : ℕ) (D R : ℝ) (room : 1 ≤ D) :
    let valid := fun p : CutoffNodeInput => p.root.Positive ∧ 142080^(p.depth+1) ∣ p.root.rows ∧
      p.root.beforeH = blocks*prime^(64*p.root.width) ∧ p.cutoff < p.node.width
    let price := fun p : CutoffNodeInput => cutoffTreeBudget D R p.cutoff (p.depth-p.path.length) p.node
    let run := fun code => MoveRowRun host code base out
    (∀ p, valid p → 49*(p.w+1) ≤ 64*p.cutoff →
      run band p (cutoffTreeBudget (D-1) R p.cutoff (p.depth-p.path.length) p.node)) →
    (∀ p, valid p → 64*p.cutoff < 49*(p.w+1) →
      (∀ c : CutoffNodeInput, c.node.width < p.node.width → valid c → run (.call entry) c (price c)) →
      run wide p (wideRowBudget D R p)) →
    ∀ p, valid p → run (.call entry) p (price p) := by
  intro valid price run stopped step p
  induction width : p.node.width using Nat.strong_induction_on generalizing p with
  | h w ih =>
    intro ok
    apply headerRowDispatchAt host entry (rowFan.trans base) out (base ∘ rowHeaders) (rowCompare.trans base)
      (fun _ S => ∀ j, j ∉ Set.range base → S.L j = [] ∧ S.R j = [])
      wide band installed D R room p ok.2.2.2 (stopped p ok)
    intro above
    apply step p ok above
    intro c smaller
    exact ih c.node.width (width ▸ smaller) c rfl

end IntegerMultBounds.MathlibTM2.M6.BitNode
