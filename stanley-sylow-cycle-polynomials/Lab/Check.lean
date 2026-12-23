import Lab.Main
#print axioms Lab.main_theorem
example : Lab.Conjecture ∨ ¬ Lab.Conjecture := by
  first | exact Or.inl Lab.main_theorem | exact Or.inr Lab.main_theorem
