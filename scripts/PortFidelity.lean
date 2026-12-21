module

import Solution

open Chess

/-- Module-mode Comparator must see the same generated expression on both
sides. The explicit recursor computes the original direction in either case. -/
example (d : Color) (i j : ℕ) :
    Chess.Strip.direction d i j =
      (match d with
       | .white => j = i + 1
       | .black => i = j + 1) := by
  cases d <;> rfl
