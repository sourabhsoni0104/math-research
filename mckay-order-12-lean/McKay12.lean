import Std

/-!
# A restricted obstruction for projective planes of order 12

Brendan McKay's five mutually orthogonal Latin squares give seven partitions
of the 144 cells after adjoining row and column. Every four of these seven
partitions obstruct completion to the affine part of a projective plane.

A completion would supply lines for all pairs of cells still unjoined. Every
new line would meet every retained symbol class once, and two distinct new
lines would meet in at most one cell. These are the hypotheses in CanCoverPairs.
The finite search below only rules out completions containing a specified seed.

Square data: SageMath, sage/combinat/designs/database.py, MOLS_12_5.
https://doc.sagemath.org/html/en/reference/combinat/sage/combinat/designs/database.html#sage.combinat.designs.database.MOLS_12_5
-/
namespace McKay12

/-- Four binary digits per symbol, with cell zero in the low four bits. -/
abbrev Column := Nat
def symbolAt (c : Column) (x : Nat) := (c >>> (4*x)) % 16
abbrev Cell := Nat

def agreeAllowed (cols : List Column) (x y : Cell) : Bool :=
  x == y || cols.all (fun c => symbolAt c x != symbolAt c y)

def fibers (c : Column) : List (List Cell) :=
  (List.range 12).map fun symbol => (List.range 144).filter (fun x => symbolAt c x == symbol)

/-- Select one cell per fiber. A choice must be compatible with every earlier
choice and with every prescribed cell. -/
def enumerateLines (fits : Cell → Cell → Bool) (seen : List Cell) :
    List (List Cell) → List (List Cell)
  | [] => [[]]
  | g :: gs => g.flatMap fun x =>
      if seen.all (fits x) then
        (enumerateLines fits (x :: seen) gs).map (x :: ·)
      else []

inductive Selects : List Cell → List (List Cell) → Prop
  | nil : Selects [] []
  | cons {x g xs gs} : x ∈ g → Selects xs gs → Selects (x :: xs) (g :: gs)

/-- A line lists its cells in the order of the symbol classes of the first
retained column. Its distinct cells must differ in every retained column. -/
structure Transversal (fits : Cell → Cell → Bool) (groups : List (List Cell))
    (line : List Cell) : Prop where
  selects : Selects line groups
  compatible : ∀ x ∈ line, ∀ y ∈ line, fits x y = true

theorem enumerateComplete {fits : Cell → Cell → Bool} {line groups}
    (h : Transversal fits groups line) (seen : List Cell)
    (allowed : ∀ x ∈ line, ∀ y ∈ seen, fits x y = true) :
    line ∈ enumerateLines fits seen groups := by
  obtain ⟨selects, pairs⟩ := h
  induction selects generalizing seen with
  | nil => simp [enumerateLines]
  | @cons x g xs gs hx _ ih =>
    simp only [enumerateLines, List.mem_flatMap]
    refine ⟨x, hx, ?_⟩
    have hseen : seen.all (fits x) = true := List.all_eq_true.mpr
      (fun y hy => allowed x (by simp) y hy)
    simp only [hseen, ite_true, List.mem_map]
    refine ⟨xs, ?_, rfl⟩
    refine ih _ ?_ (fun a ha b hb => pairs a (by simp [ha]) b (by simp [hb]))
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl | htail
    · exact pairs a (by simp [ha]) b (by simp)
    · exact allowed a (by simp [ha]) b htail

/-- Two distinct lines have at most one common cell. -/
def compatibleLines (a b : List Cell) : Bool :=
  a == b || (a.filter (fun x => b.contains x)).length ≤ 1

def CanCoverPairs (columns : List Column) : Prop :=
  let fits := agreeAllowed columns
  let groups := fibers (columns.headD 0)
  ∃ lines : List (List Cell),
    (∀ l ∈ lines, Transversal fits groups l) ∧
    (∀ l ∈ lines, ∀ m ∈ lines, compatibleLines l m = true) ∧
    ∀ a b : Fin 144, a ≠ b → fits a b = true →
      ∃ l ∈ lines, a.val ∈ l ∧ b.val ∈ l

def candidates (cols : List Column) (a b : Cell) : List (List Cell) :=
  enumerateLines (agreeAllowed cols) [a,b] (fibers (cols.headD 0))

theorem candidatesMem {cols l} (a b : Nat)
    (ht : Transversal (agreeAllowed cols) (fibers (cols.headD 0)) l)
    (ha : a ∈ l) (hb : b ∈ l) : l ∈ candidates cols a b := by
  apply enumerateComplete ht
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact ht.compatible x hx _ ha
  · exact ht.compatible x hx _ hb

theorem missingPair (cols : List Column) (a b : Fin 144) (hne : a ≠ b)
    (hfit : agreeAllowed cols a b = true) (hempty : candidates cols a b = []) :
    ¬ CanCoverPairs cols := by
  rintro ⟨ls, ht, _, cover⟩
  obtain ⟨l, hl, ha, hb⟩ := cover a b hne hfit
  have hmem := candidatesMem a b (ht l hl) ha hb
  simp [hempty] at hmem
/-- Rows of the five squares in the order used in SageMath's database. -/
def squares : List (List String) := [
  ["abcdefghijkl", "badcfehgjilk", "cdabghefklij",
   "dcbahgfelkji", "ijklabcdefgh", "jilkbadcfehg",
   "klijcdabghef", "lkjidcbahgfe", "efghijklabcd",
   "fehgjilkbadc", "ghefklijcdab", "hgfelkjidcba"],
  ["abcdefghijkl", "ghefklijcdab", "efghijklabcd",
   "cdabghefklij", "klijcdabghef", "fehgjilkbadc",
   "hgfelkjidcba", "ijklabcdefgh", "jilkbadcfehg",
   "dcbahgfelkji", "badcfehgjilk", "lkjidcbahgfe"],
  ["abcdefghijkl", "dcbahgfelkji", "lkjidcbahgfe",
   "ghefklijcdab", "efghijklabcd", "hgfelkjidcba",
   "jilkbadcfehg", "badcfehgjilk", "fehgjilkbadc",
   "cdabghefklij", "klijcdabghef", "ijklabcdefgh"],
  ["abcdefghijkl", "jilkbadcfehg", "ijklabcdefgh",
   "badcfehgjilk", "fehgjilkbadc", "dcbahgfelkji",
   "cdabghefklij", "efghijklabcd", "lkjidcbahgfe",
   "ghefklijcdab", "hgfelkjidcba", "klijcdabghef"],
  ["abcdefghijkl", "klijcdabghef", "fehgjilkbadc",
   "hgfelkjidcba", "jilkbadcfehg", "lkjidcbahgfe",
   "dcbahgfelkji", "ghefklijcdab", "cdabghefklij",
   "badcfehgjilk", "ijklabcdefgh", "efghijklabcd"]]

def pack (xs : List Nat) : Column :=
  xs.foldr (fun x tail => x + 16 * tail) 0

def sourceColumns : List Column :=
  [pack ((List.range 144).map (· / 12)), pack ((List.range 144).map (· % 12))] ++
  squares.map fun square => pack
    (square.flatMap fun row => row.toList.map (fun c => c.toNat - 'a'.toNat))

def col0 : Column := 0xbbbbbbbbbbbbaaaaaaaaaaaa999999999999888888888888777777777777666666666666555555555555444444444444333333333333222222222222111111111111000000000000
def col1 : Column := 0xba9876543210ba9876543210ba9876543210ba9876543210ba9876543210ba9876543210ba9876543210ba9876543210ba9876543210ba9876543210ba9876543210ba9876543210
def col2 : Column := 0x12389ab4567103298ba54762301ab8967453210ba9876544567012389ab5476103298ba67452301ab8976543210ba9889ab4567012398ba54761032ab8967452301ba9876543210
def col3 : Column := 0x4567012389abab896745230189ab4567012367452301ab8976543210ba98012389ab45672301ab8967455476103298ba98ba547610323210ba987654103298ba5476ba9876543210
def col4 : Column := 0x76543210ba985476103298ba98ba547610322301ab896745ab896745230167452301ab89012389ab45673210ba987654103298ba54764567012389ab89ab45670123ba9876543210
def col5 : Column := 0x5476103298ba012389ab4567103298ba54764567012389ab3210ba98765498ba5476103289ab456701232301ab896745ab896745230176543210ba9867452301ab89ba9876543210
def col6 : Column := 0x3210ba98765476543210ba98ab896745230198ba54761032103298ba547689ab456701234567012389ab67452301ab89012389ab45672301ab8967455476103298baba9876543210

set_option maxRecDepth 8192 in
theorem sourceMatches : sourceColumns = [col0, col1, col2, col3, col4, col5, col6] := by decide

def orthogonal (a b : Column) : Bool :=
  (fibers a).all fun cells =>
    ((cells.map (symbolAt b)).eraseDups.length == 12)

set_option maxRecDepth 8192 in
theorem sourceIsOrthogonal :
    sourceColumns.Pairwise (fun a b => orthogonal a b = true) := by
  rw [sourceMatches]
  decide +kernel

abbrev proj0123 := [col0, col1, col2, col3]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes0123 : ¬ CanCoverPairs proj0123 :=
  missingPair _ 0 61 (by decide) (by decide) (by decide +kernel)

abbrev proj0124 := [col0, col1, col2, col4]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes0124 : ¬ CanCoverPairs proj0124 :=
  missingPair _ 0 16 (by decide) (by decide) (by decide +kernel)

abbrev proj0125 := [col0, col1, col2, col5]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes0125 : ¬ CanCoverPairs proj0125 :=
  missingPair _ 0 100 (by decide) (by decide) (by decide +kernel)

abbrev proj0126 := [col0, col1, col2, col6]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes0126 : ¬ CanCoverPairs proj0126 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj0134 := [col0, col1, col3, col4]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes0134 : ¬ CanCoverPairs proj0134 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj0135 := [col0, col1, col3, col5]

/- Cells 13, 18, and 20 belong to row 1. Each needs a join to cell 0.
No three of their candidate lines are pairwise compatible. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes0135 : ¬ CanCoverPairs proj0135 := by
  let cols := proj0135
  have impossible :
      ∀ x ∈ candidates cols 0 13, ∀ y ∈ candidates cols 0 18,
      ∀ z ∈ candidates cols 0 20,
      (compatibleLines x y && compatibleLines x z && compatibleLines y z) = false := by
    decide +kernel
  rintro ⟨ls, ht, hc, cover⟩
  obtain ⟨x, mx, ax, bx⟩ := cover 0 13 (by decide) (by decide)
  obtain ⟨y, my, ay, by'⟩ := cover 0 18 (by decide) (by decide)
  obtain ⟨z, mz, az, bz⟩ := cover 0 20 (by decide) (by decide)
  have bad := impossible x (candidatesMem 0 13 (ht x mx) ax bx)
    y (candidatesMem 0 18 (ht y my) ay by') z (candidatesMem 0 20 (ht z mz) az bz)
  simp [hc x mx y my, hc x mx z mz, hc y my z mz] at bad

abbrev proj0136 := [col0, col1, col3, col6]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes0136 : ¬ CanCoverPairs proj0136 :=
  missingPair _ 0 21 (by decide) (by decide) (by decide +kernel)

abbrev proj0145 := [col0, col1, col4, col5]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes0145 : ¬ CanCoverPairs proj0145 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj0146 := [col0, col1, col4, col6]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes0146 : ¬ CanCoverPairs proj0146 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj0156 := [col0, col1, col5, col6]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes0156 : ¬ CanCoverPairs proj0156 :=
  missingPair _ 0 20 (by decide) (by decide) (by decide +kernel)

abbrev proj0234 := [col0, col2, col3, col4]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes0234 : ¬ CanCoverPairs proj0234 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj0235 := [col0, col2, col3, col5]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes0235 : ¬ CanCoverPairs proj0235 :=
  missingPair _ 12 75 (by decide) (by decide) (by decide +kernel)

abbrev proj0236 := [col0, col2, col3, col6]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes0236 : ¬ CanCoverPairs proj0236 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj0245 := [col0, col2, col4, col5]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes0245 : ¬ CanCoverPairs proj0245 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj0246 := [col0, col2, col4, col6]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes0246 : ¬ CanCoverPairs proj0246 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj0256 := [col0, col2, col5, col6]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes0256 : ¬ CanCoverPairs proj0256 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj0345 := [col0, col3, col4, col5]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes0345 : ¬ CanCoverPairs proj0345 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj0346 := [col0, col3, col4, col6]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes0346 : ¬ CanCoverPairs proj0346 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj0356 := [col0, col3, col5, col6]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes0356 : ¬ CanCoverPairs proj0356 :=
  missingPair _ 0 20 (by decide) (by decide) (by decide +kernel)

abbrev proj0456 := [col0, col4, col5, col6]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes0456 : ¬ CanCoverPairs proj0456 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj1234 := [col1, col2, col3, col4]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes1234 : ¬ CanCoverPairs proj1234 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj1235 := [col1, col2, col3, col5]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes1235 : ¬ CanCoverPairs proj1235 :=
  missingPair _ 0 112 (by decide) (by decide) (by decide +kernel)

abbrev proj1236 := [col1, col2, col3, col6]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes1236 : ¬ CanCoverPairs proj1236 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj1245 := [col1, col2, col4, col5]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes1245 : ¬ CanCoverPairs proj1245 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj1246 := [col1, col2, col4, col6]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes1246 : ¬ CanCoverPairs proj1246 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj1256 := [col1, col2, col5, col6]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes1256 : ¬ CanCoverPairs proj1256 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj1345 := [col1, col3, col4, col5]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes1345 : ¬ CanCoverPairs proj1345 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj1346 := [col1, col3, col4, col6]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes1346 : ¬ CanCoverPairs proj1346 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj1356 := [col1, col3, col5, col6]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes1356 : ¬ CanCoverPairs proj1356 :=
  missingPair _ 0 20 (by decide) (by decide) (by decide +kernel)

abbrev proj1456 := [col1, col4, col5, col6]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes1456 : ¬ CanCoverPairs proj1456 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj2345 := [col2, col3, col4, col5]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes2345 : ¬ CanCoverPairs proj2345 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj2346 := [col2, col3, col4, col6]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes2346 : ¬ CanCoverPairs proj2346 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj2356 := [col2, col3, col5, col6]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes2356 : ¬ CanCoverPairs proj2356 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj2456 := [col2, col4, col5, col6]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes2456 : ¬ CanCoverPairs proj2456 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

abbrev proj3456 := [col3, col4, col5, col6]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem excludes3456 : ¬ CanCoverPairs proj3456 :=
  missingPair _ 0 14 (by decide) (by decide) (by decide +kernel)

def chooseColumns {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, c :: cs =>
      (chooseColumns k cs).map (c :: ·) ++ chooseColumns (k + 1) cs

theorem anyFourExcluded (cols : List Column) (h : cols ∈ chooseColumns 4 sourceColumns) :
    ¬ CanCoverPairs cols := by
  rw [sourceMatches] at h
  change cols ∈ [
    proj0123, proj0124, proj0125, proj0126, proj0134,
    proj0135, proj0136, proj0145, proj0146, proj0156,
    proj0234, proj0235, proj0236, proj0245, proj0246,
    proj0256, proj0345, proj0346, proj0356, proj0456,
    proj1234, proj1235, proj1236, proj1245, proj1246,
    proj1256, proj1345, proj1346, proj1356, proj1456,
    proj2345, proj2346, proj2356, proj2456, proj3456] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excludes0123
  · exact excludes0124
  · exact excludes0125
  · exact excludes0126
  · exact excludes0134
  · exact excludes0135
  · exact excludes0136
  · exact excludes0145
  · exact excludes0146
  · exact excludes0156
  · exact excludes0234
  · exact excludes0235
  · exact excludes0236
  · exact excludes0245
  · exact excludes0246
  · exact excludes0256
  · exact excludes0345
  · exact excludes0346
  · exact excludes0356
  · exact excludes0456
  · exact excludes1234
  · exact excludes1235
  · exact excludes1236
  · exact excludes1245
  · exact excludes1246
  · exact excludes1256
  · exact excludes1345
  · exact excludes1346
  · exact excludes1356
  · exact excludes1456
  · exact excludes2345
  · exact excludes2346
  · exact excludes2356
  · exact excludes2456
  · exact excludes3456

end McKay12
