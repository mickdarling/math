import Mathlib

/-!
Comparator challenge for the same-base strengthening of the π-exponent theorem.

Statement added on a local branch; it is not part of OpenAI's release. The `sorry` below is the
challenge format used throughout this directory: the solution module named in
`PiSameBase.json`, `OAI.NumberTheory.PiExponent.SameBase.Main`, proves the same statement as
`OAI.PiExponent.SameBase.main`.
-/

namespace OAI

namespace PiExponent

namespace SameBase

theorem main :
  (∀ g : ℕ, 2 ≤ g → ∀ ν : ℝ, 1 < ν → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℤ,
    ((g : ℝ) ^ n) ^ (-ν) < |Real.pi - (p : ℝ) / (g : ℝ) ^ n|) ∧
  (∀ g : ℕ, 2 ≤ g → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∃ k : ℕ, n < k ∧ k ≤ n + ⌈ε * n⌉₊ ∧ ⌊Real.pi * (g : ℝ) ^ k⌋₊ % g ≠ 0) ∧
    (∃ k : ℕ, n < k ∧ k ≤ n + ⌈ε * n⌉₊ ∧ ⌊Real.pi * (g : ℝ) ^ k⌋₊ % g ≠ g - 1)) := by
  sorry

end SameBase

end PiExponent

end OAI
