import Lab.Defs
/-! # Live letters and legal gaps for inserting a new maximum -/
namespace Lab
open scoped Classical

def Live (split : Bool) (l : Word) (y : ℕ) (r : Word) : Prop :=
  ∀ h : ℕ, ¬ Bad split y h l r

def isRec (l : Word) (x : ℕ) : Bool := l.all (· < x)

noncomputable def scan (split : Bool) (l : Word) : Word → Bits
  | [] => []
  | y::r => (if Live split l y r then [isRec l y] else []) ++ scan split (l++[y]) r

def slots (l : Word) : Word → List (Word × Word)
  | [] => [(l,[])]
  | y::r => (l,y::r) :: slots (l++[y]) r

def legal (split before : Bool) (l r : Word) : Prop :=
  if before then match r with
    | [] => True
    | y::t => Live split l y t
  else match l.reverse with
    | [] => True
    | y::t => Live split t.reverse y r

end Lab
