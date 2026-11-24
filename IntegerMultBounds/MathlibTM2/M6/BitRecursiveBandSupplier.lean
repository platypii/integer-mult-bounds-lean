module

public import IntegerMultBounds.MathlibTM2.M6.BitRecursiveBandCounters

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Machine IntegerMultBounds.Networks Stack Host Cover.Fallback M8.RevMachine
open Shared50ModularControl (prime)
open RecursiveInterchangeLayout
noncomputable local instance : M8.Machine.Net := BinaryRadixEqualShared.supplierNet

private structure RecursiveBandNode (height : ℕ) where
  input : CutoffNodeInput
  blocks : ℕ
  positive : input.root.Positive
  rows : 142080^(input.depth+1) ∣ input.root.rows
  label : input.root.beforeH = blocks*prime^(64*input.root.width)
  active : input.cutoff < input.node.width
  band : 49*(input.w+1) ≤ 64*input.cutoff
  stop : ∀ path : List (Fin nodeChildren5.length), path.length = height →
    (path.foldl (scheduledChild prime) input.node).width ≤ input.cutoff

private theorem recursiveBandRecords (U : Type) (height : ℕ) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (T : ℕ) (P : Type) (body : P → Pr P T Q prime U) (dst : Fin (142081+2) ↪ Fin T) (rate : ℝ),
      RecordTreeFamily (@RecursiveBandNode.input height) body dst rate (fun _ _ _ => True) := by
  induction height with
  | zero =>
    obtain ⟨q,build⟩ := terminalPackedTree U
    refine ⟨q,?_⟩
    intro Q fits
    obtain ⟨T,P,body,dst,rate,D,pos,install⟩ := build fits
    refine ⟨T,P,body,dst,rate,D,pos,?_⟩
    intro K live record apart H
    obtain ⟨bank,host,code,placed,frame,_⟩ := install live record apart
    exact ⟨bank,host,code,placed,frame,fun _ _ x => False.elim ((x.stop [] rfl).not_gt x.active)⟩
  | succ h ih =>
    obtain ⟨q,child⟩ := ih
    obtain ⟨r,parent⟩ := budgetedRecursiveBandParent (U := U) (Config := RecursiveBandNode (h+1))
    refine ⟨max q r,?_⟩
    intro Q room
    obtain ⟨N,P,body,dst,rate,family⟩ := child ((le_max_left ..).trans room)
    obtain ⟨D,A,R,build⟩ := parent ((le_max_right ..).trans room) family
    obtain ⟨S,T,table,program,src,out,seed,load,execute⟩ := build RecursiveBandNode.input
      RecursiveBandNode.blocks RecursiveBandNode.band RecursiveBandNode.positive RecursiveBandNode.rows
      RecursiveBandNode.label (by
        intro x i j _ c node root path cut depth live
        let k := idleDirectoryIndex (i,j)
        have shrink := scheduledPath_width_le prime x.input.node [k]
        change (scheduledChild prime x.input.node k).width * 64 ≤ x.input.node.width * 42 at shrink
        rw [← node,c.width,x.input.width] at shrink
        let y : RecursiveBandNode h := ⟨c,x.blocks,root ▸ x.positive,by simpa only [root,depth] using x.rows,
          root ▸ x.label,live,by rw [cut]; have := x.band; omega,by
            intro tail length
            rw [node,cut]
            exact x.stop (k :: tail) (by simp [length])⟩
        exact ⟨y,rfl,fun _ _ => trivial⟩) RecursiveBandNode.active
    have pos (x : RecursiveBandNode (h+1)) : 0 < x.input.cells :=
      Nat.mul_pos (pow_pos (pow_pos Shared50ModularControl.prime_prime.pos _) _)
        (Nat.mul_pos x.input.idlePositive (by decide))
    obtain ⟨host,code,port,initial,loader,run⟩ := packedChildWithPrivateCounters table program src out _ _ pos seed load
    let price (x : RecursiveBandNode (h+1)) := cutoffTreeBudget A R x.input.cutoff
      (x.input.depth-x.input.path.length) x.input.node
    have record := splitRecordChildFamily (LoadsPackedSeed.fromNodeRecord loader)
      (fun x => run x _ (price x) (execute x))
    refine ⟨_,_,host,port,R,recordFamilyOfTreeBound record (max 0 A+((32+21 : ℕ) : ℝ)) R ?_⟩
    intro x p active
    have bound := cutoffRecordEntry_le p 32 (price x) A (max 0 A+((32+21 : ℕ) : ℝ)) R
      active le_rfl le_rfl
    have size : p.cells.size ≤ p.cells := Nat.size_le.mpr Nat.lt_two_pow_self
    change price x+10*p.cells.size+22 ≤ _
    omega

/-- A single installed machine executes all active records in the first
recursive band, including every recursive remainder call. -/
theorem recursiveBandTree (U : Type) :
    ∃ states : ℕ, ∀ {Q : ℕ}, states ≤ Q →
    ∃ (N : ℕ) (P : Type) (body : P → Pr P N Q prime U) (dst : Fin (142081+2) ↪ Fin N) (rate : ℝ),
    ∀ {Config : Type} (input : Config → CutoffNodeInput) (blocks : Config → ℕ),
      (∀ x, (input x).root.Positive) → (∀ x, 142080^((input x).depth+1) ∣ (input x).root.rows) →
      (∀ x, (input x).root.beforeH = blocks x*prime^(64*(input x).root.width)) →
      (∀ x, (input x).cutoff < (input x).node.width) → (∀ x, 49*((input x).w+1) ≤ 64*(input x).cutoff) →
      RecordTreeFamily input body dst rate (fun _ _ _ => True) := by
  obtain ⟨q,build⟩ := recursiveBandRecords U 11
  refine ⟨q,?_⟩
  intro Q room
  obtain ⟨N,P,body,dst,rate,minimum,nonneg,install⟩ := build room
  refine ⟨N,P,body,dst,rate,?_⟩
  intro Config input blocks positive rows label active band
  refine ⟨minimum,nonneg,?_⟩
  intro T live record apart H
  obtain ⟨bank,host,code,placed,frame,exec⟩ := install live record apart
  refine ⟨bank,host,code,placed,frame,?_⟩
  intro D enough x p running fuel _
  let y : RecursiveBandNode 11 := ⟨p,blocks x,positive x,rows x,label x,active x,band x,by
    intro path length
    apply Nat.le_of_not_gt
    intro live
    have short := scheduledPath_length_lt prime p.node 11 p.cutoff (by rw [p.width]; have := band x; change 49*(p.w+1) ≤ 64*p.cutoff at this; omega) path live
    omega⟩
  exact exec D enough y running (fun _ _ => trivial)

end IntegerMultBounds.MathlibTM2.M6.BitNode
