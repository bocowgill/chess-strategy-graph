/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib

@[expose] public section

namespace Chess

/-- The two players in a game of chess. -/
inductive Color
  | white
  | black
  deriving DecidableEq

/-- The opponent of a player. -/
def Color.other : Color → Color
  | .white => .black
  | .black => .white

/-- The six kinds of chess piece. -/
inductive PieceKind
  | king
  | queen
  | rook
  | bishop
  | knight
  | pawn
  deriving DecidableEq

/-- A chess piece has a color and a kind. -/
structure Piece where
  color : Color
  kind : PieceKind
  deriving DecidableEq

/-- Whether $x$ lies strictly between $a$ and $b$. -/
def StrictlyBetween (a b x : ℕ) : Prop :=
  min a b < x ∧ x < max a b

@[simp] theorem Color.other_other (c : Color) : c.other.other = c := by cases c <;> rfl

theorem Color.other_of_ne {c d : Color} (h : c ≠ d) : c.other = d := by
  cases c <;> cases d <;> first | rfl | contradiction

end Chess
