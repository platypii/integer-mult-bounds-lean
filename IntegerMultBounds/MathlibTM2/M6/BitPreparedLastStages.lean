module

public import IntegerMultBounds.MathlibTM2.M6.BitChartedWideWindow
public import IntegerMultBounds.MathlibTM2.M6.BitPreparedWideMiddle
@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Cover RecursiveInterchangeLayout Certificates.PR589 M8.Machine.Segments
open Shared50ModularControl (prime)

noncomputable local instance lastStagesNet : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

theorem InstalledWideProgram.append {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (idleSource temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (pieces tail : List Piece) (a : InstalledWideProgram blocks registers directory counters split idleSource temp buffer D R dst host pieces) (b : InstalledWideProgram blocks registers directory counters split idleSource temp buffer D R dst host tail) :
    InstalledWideProgram blocks registers directory counters split idleSource temp buffer D R dst host (pieces++tail) := by
  have build := a
  have win := b
  intro cap caller regs fields count bank r cut reset unique so bo sb
  obtain ⟨m,x,c,src,A,f,ac,L,lb,xs,cs,xc,left⟩ := build cap unique so bo sb
  obtain ⟨n,y,e,t,B,g,bc,M,mb,yt,et,ye,right⟩ := win cap unique so bo sb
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
  intro localRate leafRate localRoom leafRoom p pos rows align off child wide rec V time idx idleRec
  rw [List.map_append,List.sum_append,Nat.add_add_add_comm]
  apply join
  · intro P P' S S' same words h
    exact ⟨h.1.restore (fun j _ => same j),fun i => (words i).2.trans (h.2 i)⟩
  · exact left localRate leafRate localRoom leafRoom p pos rows align off wide rec idleRec
  · exact right localRate leafRate localRoom leafRoom p pos rows align off wide rec idleRec

private theorem stageCharge (time : ℕ → ℕ) (stage : Fin 9) :
    ([Piece.stage stage].map (wideChildBill time)).sum =
      ((List.range' (stageChildStart stage) (stageRuns.flatMap (fun _ => Geometry.Moves.localPaid)).length).map time).sum := by
  rw [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  rfl

theorem preparedLastStages {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (idleSource temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (active : ∀ stage, WideStageOn blocks stage registers directory counters split temp buffer D R dst host)
    (idle : ∀ w : Fin 9, ∀ j : Fin idleCopies.length, IdlePackOn blocks registers directory counters split
      idleSource temp buffer D R dst host w idleCopies[j.val].2 (idleDirectoryIndex (w,j))) :
    InstalledWideProgram blocks registers directory counters split idleSource temp buffer D R dst host (nodeProgram.take 24) := by
  let Segment := InstalledWideProgram blocks registers directory counters split idleSource temp buffer D R dst host
  have middle := preparedWideMiddle blocks registers directory counters split idleSource temp buffer D R dst host active idle
  have seventh : Segment [.stage 7] := by
    have build := preparedWideStage blocks 7 registers directory counters split temp buffer D R dst host (active 7)
    intro cap caller regs fields count bank r cut reset _ _ _ _
    obtain ⟨H,fan,parent,src,_,F,body,code,L,lb,fs,ps,_,fp,_,_,run⟩ := build ((stageStates_le 7).trans cap)
    refine ⟨H,fan,parent,src,F,body,code,fun p => L p+8*p.root.width.size,?_,fs,ps,fp,?_⟩
    · obtain ⟨C,h⟩ := lb
      refine ⟨C+142,fun p => ?_⟩
      have dim := p.remainderSetup_le 1
      have bound : 8*p.root.width.size ≤ 142*p.cells := by omega
      have volume : (p.cells : ℝ) ≤ p.cells*((p.w+1 : ℕ) : ℝ)^M8.Machine.BudgetBound.tau :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow
          (by exact_mod_cast Nat.le_add_left 1 p.w) M8.Machine.BudgetBound.exponent_range.1.le)
      have digit := (Nat.cast_le (α := ℝ)).mpr bound
      rw [Nat.cast_mul,Nat.cast_mul] at digit
      rw [Nat.cast_add,Nat.cast_mul,add_mul]
      exact add_le_add (h p) (digit.trans (mul_le_mul_of_nonneg_left volume (by positivity)))
    intro localRate leafRate localRoom leafRoom p pos rows align off child wide rec V time idx idleRec x u S live stock headers free
    obtain ⟨z,F,t,y,exec,user,paid,done,weight,cp,sp,_,_,_,act⟩ :=
      run localRate leafRate localRoom leafRoom p pos rows align off (by omega) (rec 7) x u S live stock headers.1 headers.2 free
    have digits := headers.1.stop
    change S.R (parent cut) = _ at digits
    rw [digits,length_binSyms] at paid
    refine ⟨z,F,t,y,exec,user,?_,done,weight,cp,sp,fun _ ⟨j,eq⟩ => eq ▸ act j⟩
    rw [stageCharge]
    exact paid
  have eighth : Segment [.stage 8,.remainder 6,.remainder 7,.remainder 8] := by
    have build := lastWideWindows blocks registers directory counters split idleSource temp buffer D R dst host (active 8) idle
    intro cap caller regs fields count bank r cut reset unique so bo sb
    obtain ⟨H,fan,parent,src,_,F,body,code,L,lb,fs,ps,fp,_,_,run⟩ := build cap unique so bo sb
    refine ⟨H,fan,parent,src,F,body,code,L,lb,fs,ps,fp,?_⟩
    intro localRate leafRate localRoom leafRoom p pos rows align off child wide rec V time idx idleRec x u S live stock headers free
    obtain ⟨z,G,t,y,exec,user,paid,done,weight,cp,sp,_,_,act⟩ :=
      run localRate leafRate localRoom leafRoom p pos rows align off wide rec idleRec x u S live stock headers.1 headers.2 free
    exact ⟨z,G,t,y,exec,user,paid,done,weight,cp,sp,fun _ ⟨j,eq⟩ => eq ▸ act j⟩
  let join := InstalledWideProgram.append blocks registers directory counters split idleSource temp buffer D R dst host
  have next := join _ _ middle seventh
  have last := join _ _ next eighth
  exact last

theorem InstalledWideProgram.bank {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (idleSource temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (pieces : List Piece) (piece : Piece) (mem : piece ∈ nodeProgram)
    (kind : (∃ d s, piece = .bridge d s) ∨ piece = .exchangeSides)
    (before : InstalledWideProgram blocks registers directory counters split idleSource temp buffer D R dst host pieces) :
    InstalledWideProgram blocks registers directory counters split idleSource temp buffer D R dst host (pieces++[piece]) := by
  have build := before
  have worker := wideProgramBridge piece mem kind
  have needed : worker.choose ≤ wideNodeStates := (le_max_right ..).trans (bankStates_le piece mem kind)
  intro room caller regs fields count bank r cut reset unique so bo sb
  obtain ⟨H,fan,parent,source,F,body,prog,L,bound,fs,ps,fp,run⟩ := build
    room unique so bo sb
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
  intro localRate leafRate localRoom leafRoom p pos rows align off child wide rec V time idx idleRec
  have zero : wideChildBill time piece = 0 := by
    rcases kind with ⟨d,s,rfl⟩ | rfl <;> rfl
  simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,zero,Nat.add_zero]
  rw [Nat.add_right_comm]
  apply finish
  · have := p.remainderSetup_le 1
    change 0 < p.cells
    omega
  · exact run localRate leafRate localRoom leafRoom p pos rows align off wide rec idleRec

theorem preparedWideNode {U K : Type} {T : ℕ} (blocks : ℕ)
    (registers : Fin 39 ↪ Fin T) (directory : Fin 6 → Fin T) (counters : Fin 9 ↪ Fin T)
    (split : Fin (intervalSplitTapes+1) ↪ Fin T) (idleSource temp buffer : Fin T)
    {N Q : ℕ} {P : Type} (D R : ℝ) (dst : Fin (142081+2) ↪ Fin (T+N))
    (host : Option (P ⊕ K) → Pr (Option (P ⊕ K)) (T+N) Q prime U)
    (active : ∀ stage, WideStageOn blocks stage registers directory counters split temp buffer D R dst host)
    (idle : ∀ w : Fin 9, ∀ j : Fin idleCopies.length, IdlePackOn blocks registers directory counters split
      idleSource temp buffer D R dst host w idleCopies[j.val].2 (idleDirectoryIndex (w,j))) :
    InstalledWideProgram blocks registers directory counters split idleSource temp buffer D R dst host nodeProgram := by
  have core := preparedLastStages blocks registers directory counters split idleSource temp buffer D R dst host active idle
  have before : InstalledWideProgram blocks registers directory counters split idleSource temp buffer D R dst host (nodeProgram.take 25) := by
    have build := core
    intro cap caller regs fields count bank r cut reset unique so bo sb
    obtain ⟨H,fan,parent,src,F,body,code,L,lb,fs,ps,fp,run⟩ := build cap unique so bo sb
    refine ⟨H,fan,parent,src,F,body,code,L,lb,fs,ps,fp,?_⟩
    intro localRate leafRate localRoom leafRoom p pos rows align off child wide rec V time idx idleRec x u S live stock headers free
    obtain ⟨z,G,t,y,exec,user,paid,done,weight,cp,sp,act⟩ :=
      run localRate leafRate localRoom leafRoom p pos rows align off wide rec idleRec x u S live stock headers free
    have pieces : nodeProgram.take 25 = nodeProgram.take 24 ++ [.remainder 9] := rfl
    rw [pieces,List.map_append,List.sum_append,show ([Piece.remainder 9].map (wideChildBill time)).sum = 0 from rfl,Nat.add_zero]
    refine ⟨z,G,t,y,exec,user,paid,done,weight,cp,sp,?_⟩
    intro addr member
    simpa only [runPieces,List.foldl_append,List.foldl_cons,List.foldl_nil,terminalIdle_run] using act addr member
  let step := InstalledWideProgram.bank blocks registers directory counters split idleSource temp buffer D R dst host
  have a := step _ (.bridge 3 2) (by simp [nodeProgram]) (Or.inl ⟨3,2,rfl⟩) before
  have b := step _ (.bridge 2 1) (by simp [nodeProgram]) (Or.inl ⟨2,1,rfl⟩) a
  have c := step _ (.bridge 1 0) (by simp [nodeProgram]) (Or.inl ⟨1,0,rfl⟩) b
  have last := step _ .exchangeSides (by simp [nodeProgram]) (Or.inr rfl) c
  exact last

end IntegerMultBounds.MathlibTM2.M6.BitNode
