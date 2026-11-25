module

public import IntegerMultBounds.MathlibTM2.Host.Index
public import IntegerMultBounds.Networks.Shared50ModularControl

@[expose] public section
namespace IntegerMultBounds.MathlibTM2.M6.BitNode
open IntegerMultBounds.Networks Host
open Shared50ModularControl (prime)

/-- The outer chart views 128 coordinates and the inner correction views 16.
Their caller banks differ only in the spectator word at position one. -/
noncomputable def stageChartWords (w W : ℕ) (inner : Bool) : Fin 4 → List (Fin (prime+4)) :=
  let M := prime^w
  let count := if inner then M^112*W else W
  ![binSyms M.size M,binSyms count.size count,binSyms 1 1,binSyms w.size w]

end IntegerMultBounds.MathlibTM2.M6.BitNode
