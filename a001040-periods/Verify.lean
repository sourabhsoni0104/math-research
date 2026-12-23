import Lab.Main

example : Lab.Conjecture := Lab.main_theorem

example (N t : ℕ) (hN : 0 < N) (ht : 0 < t) :
    Function.Periodic (fun k : ℕ => Lab.a (2 * k) % N) t ↔
    Function.Periodic (fun k : ℕ => Lab.a k % N) (2 * t) :=
  Lab.even_period_iff hN ht

#print Lab.Conjecture
#print axioms Lab.even_period_iff
#print axioms Lab.main_theorem
