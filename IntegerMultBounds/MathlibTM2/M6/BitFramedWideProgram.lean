module

public import IntegerMultBounds.MathlibTM2.M6.BitFramedStageWindow
public import IntegerMultBounds.MathlibTM2.M6.BitPreparedLastStages

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance framedProgramNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

variable {P U : Type} {T Q : ℕ} {host : P → Pr P T Q prime U} {entry : Pr P T Q prime U}
  {base : Fin rowT ↪ Fin T} {out : Fin (142081+2) ↪ Fin T}

theorem FramedWideProgram.append {pieces tail : List Piece}
    (a : FramedWideProgram host entry base out pieces) (b : FramedWideProgram host entry base out tail) :
    FramedWideProgram host entry base out (pieces++tail) := by
  obtain ⟨m,x,c,src,A,f,ac,L,lb,xs,cs,xc,left⟩ := a
  obtain ⟨n,y,e,t,B,g,bc,M,mb,yt,et,ye,right⟩ := b
  obtain ⟨place,join⟩ := wideProgramJoin x c src y e t xc xs cs ye yt et f g ac bc
  let front := Fin.castAddEmb n (n := m)
  let body := Sum.elim (fun k => embProg front Sum.inl (f k)) (fun k => embProg place Sum.inr (g k))
  let prog := (embProg front Sum.inl ac).seq (embProg place Sum.inr bc)
  let live := x.trans front
  let parent := c.trans front
  let source := src.trans front
  refine ⟨_,live,parent,source,_,body,prog,fun p => L p+M p,?_,fun i j => front.injective.ne (xs i j),
    fun i j => front.injective.ne (cs i j),fun i j => front.injective.ne (xc i j),?_⟩
  · obtain ⟨C,h⟩ := lb
    obtain ⟨E,k⟩ := mb
    exact ⟨C+E,fun p => by simpa only [Nat.cast_add,add_mul] using add_le_add (h p) (k p)⟩
  intro p blocks pos rows align wide D R smaller V time
  rw [List.map_append,List.sum_append,Nat.add_add_add_comm]
  apply join
  · intro P P' S S' same words h
    exact ⟨h.1.restore (fun j _ => same j),fun i => (words i).2.trans (h.2 i)⟩
  · exact left p blocks pos rows align wide D R smaller
  · exact right p blocks pos rows align wide D R smaller

theorem FramedWideProgram.bank {pieces : List Piece} (before : FramedWideProgram host entry base out pieces)
    (room : wideNodeStates ≤ Q) (piece : Piece) (mem : piece ∈ nodeProgram)
    (kind : (∃ d s, piece = .bridge d s) ∨ piece = .exchangeSides) :
    FramedWideProgram host entry base out (pieces++[piece]) := by
  have worker := wideProgramBridge piece mem kind
  have needed : worker.choose ≤ wideNodeStates := (le_max_right ..).trans (bankStates_le piece mem kind)
  obtain ⟨H,fan,parent,source,F,body,prog,L,bound,fs,ps,fp,run⟩ := before
  obtain ⟨code,rate,finish⟩ := worker.choose_spec body prog fan parent source fp fs (needed.trans room)
  let front := Fin.castAddEmb 2 (n := H)
  refine ⟨_,fan.trans front,parent.trans front,source.trans front,F,fun f => embProg front id (body f),code,
    fun p => L p+rate*p.cells,?_,fun i j => front.injective.ne (fs i j),fun i j => front.injective.ne (ps i j),
    fun i j => front.injective.ne (fp i j),?_⟩
  · obtain ⟨C,h⟩ := bound
    refine ⟨C+rate,fun p => ?_⟩
    have volume : (p.cells : ℝ) ≤ p.cells*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow
        (by exact_mod_cast Nat.le_add_left 1 p.w) M8.Machine.BudgetBound.exponent_range.1.le)
    rw [Nat.cast_add,Nat.cast_mul,add_mul]
    exact add_le_add (h p) (mul_le_mul_of_nonneg_left volume (Nat.cast_nonneg _))
  intro p blocks pos rows align wide D R smaller V time
  have zero : wideChildBill time piece = 0 := by
    rcases kind with ⟨d,s,rfl⟩ | rfl <;> rfl
  simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,zero,Nat.add_zero]
  rw [Nat.add_right_comm (L p) (rate*p.cells)]
  apply finish
  · have := p.remainderSetup_le 1
    change 0 < p.cells
    omega
  · exact run p blocks pos rows align wide D R smaller

theorem framedProgramStage :
    ∃ need : ℕ, ∀ {P U : Type} {T Q : ℕ}, need ≤ Q → ∀ (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entryCode framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entryCode.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed)
    (stage : Fin 9), preparedWideStates stage ≤ Q →
    FramedWideProgram host entryCode base out [.stage stage] := by
  obtain ⟨need,make⟩ := framedChartedStage
  refine ⟨need,?_⟩
  intro P U T Q enough host base out apart ports baseOff outOff entryCode framed chain stage room
  exact (make enough host base out apart ports baseOff outOff entryCode framed chain stage room).toProgram

theorem framedWidePrefix :
    ∃ need : ℕ, ∀ {P U : Type} {T Q : ℕ}, need ≤ Q → ∀ (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entryCode framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entryCode.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed),
    (let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) → rowSwapBlock.states ≤ Q →
    wideNodeStates ≤ Q → FramedWideProgram host entryCode base out (nodeProgram.take 20) := by
  obtain ⟨stageNeed,makeStage⟩ := framedProgramStage
  obtain ⟨windowNeed,makeWindow⟩ := framedStageWindow
  refine ⟨max stageNeed windowNeed,?_⟩
  intro P U T Q enough host base out apart ports baseOff outOff entryCode framed chain capacity swapRoom room
  let segment := FramedWideProgram host entryCode base out
  have single (i : Fin 9) : segment [.stage i] :=
    makeStage ((le_max_left ..).trans enough) host base out apart ports baseOff outOff entryCode framed chain i ((stageStates_le i).trans room)
  have paired (i w : Fin 9) : segment [.stage i,.remainder w.val] :=
    makeWindow ((le_max_right ..).trans enough) host base out apart ports baseOff outOff entryCode framed chain i w capacity swapRoom ((stageStates_le i).trans room)
  have advance {ps : List Piece} (before : segment ps) (i w : Fin 9) (d s : ℕ)
      (mem : Piece.bridge d s ∈ nodeProgram) :
      segment ((ps++[.stage i,.remainder w.val])++[.bridge d s]) :=
    (before.append (paired i w)).bank room _ mem (Or.inl ⟨d,s,rfl⟩)
  have a := advance (single 0) 1 0 0 1 (by simp [nodeProgram])
  have b := advance a 2 1 0 1 (by simp [nodeProgram])
  have c := advance b 3 2 1 2 (by simp [nodeProgram])
  have d := advance c 4 3 1 2 (by simp [nodeProgram])
  have e := advance d 5 4 2 3 (by simp [nodeProgram])
  have f := advance e 6 5 2 3 (by simp [nodeProgram])
  exact f.append (single 7)

theorem framedWideNodeProgram :
    ∃ need : ℕ, ∀ {P U : Type} {T Q : ℕ}, need ≤ Q → ∀ (host : P → Pr P T Q prime U)
    (base : Fin rowT ↪ Fin T) (out : Fin (142081+2) ↪ Fin T) (apart : ∀ i j, base i ≠ out j)
    (ports : Fin 8 ↪ Fin T) (baseOff : ∀ j, base j ∉ frameSlots ports)
    (outOff : ∀ j, out j ∉ frameSlots ports) (entryCode framed : Pr P T Q prime U)
    (chain : SuspendedBank host (entryCode.seq (clearWorkTapes (frameSlots ports))) (frameSlots ports) framed),
    (let q := 7+(CyclicRowCycle.states 142080+5)+4; q+q ≤ Q) → rowSwapBlock.states ≤ Q →
    wideNodeStates ≤ Q → FramedWideProgram host entryCode base out nodeProgram := by
  obtain ⟨prefixNeed,makePrefix⟩ := framedWidePrefix
  obtain ⟨stageNeed,stage⟩ := framedChartedStage
  refine ⟨max prefixNeed stageNeed,?_⟩
  intro P U T Q enough host base out apart ports baseOff outOff entryCode framed chain capacity swapRoom room
  have start := makePrefix ((le_max_left ..).trans enough) host base out apart ports baseOff outOff entryCode framed chain capacity swapRoom room
  have eight := stage ((le_max_right ..).trans enough) host base out apart ports baseOff outOff entryCode framed chain 8 ((stageStates_le 8).trans room)
  let appendWindow := FramedChartedProgram.appendWindow host base out apart ports baseOff outOff entryCode framed chain capacity swapRoom
  have six := appendWindow _ 6 eight
  have seven := appendWindow _ 7 six
  have live := appendWindow _ 8 seven
  let Segment := FramedWideProgram host entryCode base out
  have core : Segment (nodeProgram.take 24) := start.append live.toProgram
  have before : Segment (nodeProgram.take 25) := by
    obtain ⟨H,fan,parent,src,F,body,code,L,lb,fs,ps,fp,run⟩ := core
    refine ⟨H,fan,parent,src,F,body,code,L,lb,fs,ps,fp,?_⟩
    intro p blocks pos rows align wide D R smaller V time x u S data stock headers free
    obtain ⟨z,G,t,y,exec,user,paid,done,weight,cp,sp,act⟩ :=
      run p blocks pos rows align wide D R smaller x u S data stock headers free
    have pieces : nodeProgram.take 25 = nodeProgram.take 24 ++ [.remainder 9] := rfl
    rw [pieces,List.map_append,List.sum_append,show ([Piece.remainder 9].map (wideChildBill time)).sum = 0 from rfl,Nat.add_zero]
    refine ⟨z,G,t,y,exec,user,paid,done,weight,cp,sp,?_⟩
    intro addr member
    simpa only [runPieces,List.foldl_append,List.foldl_cons,List.foldl_nil,terminalIdle_run] using act addr member
  have a := before.bank room (.bridge 3 2) (by simp [nodeProgram]) (Or.inl ⟨3,2,rfl⟩)
  have b := a.bank room (.bridge 2 1) (by simp [nodeProgram]) (Or.inl ⟨2,1,rfl⟩)
  have c := b.bank room (.bridge 1 0) (by simp [nodeProgram]) (Or.inl ⟨1,0,rfl⟩)
  exact c.bank room .exchangeSides (by simp [nodeProgram]) (Or.inr rfl)

end IntegerMultBounds.MathlibTM2.M6.BitNode
