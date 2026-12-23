import Lab.Statement
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.TakeDrop

/-! # Bit words and stack transitions for the two rules -/
namespace Lab

abbrev Bits := List Bool

def gap (split : Bool) (r : Bits) : ℕ :=
  if split then (r.reverse.takeWhile (!·)).length + (if true ∈ r then 1 else 0)
  else (r.takeWhile (!·)).length + r.count true

def bitNext (split : Bool) (l r : Bits) : List Bits :=
  (l ++ true :: List.replicate (gap split r) false) ::
  match r with
  | [] => []
  | a :: t => bitNext split (l ++ [a]) t

def bitRun (split : Bool) : ℕ → Bits → ℕ
  | 0, _ => 1
  | n+1, w => ((bitNext split [] w).map (bitRun split n)).sum

/-- A stack is read top first. The final entry is a reserve, initially zero. -/
def cuts (split : Bool) (top k : ℕ) : Word → List Word
  | [] => []
  | a :: w =>
    ((List.range (a+1)).map fun b =>
      (if split && k != 0 then top+1 else b+k) :: (a-b) :: w) ++
      cuts split top (k+1) w

def grow (split : Bool) (w : Word) : List Word :=
  cuts split (w.headD 0) 0 w

end Lab
