import OAI.NumberTheory.PiExponent.Main
import OAI.NumberTheory.PiExponent.SameBase.Statement

/-!
# What OpenAI's theorem already gives for denominators `g ^ n`

Specializing `OAI.PiExponent.pi_eventual_lower_bound` to `q = g ^ n` gives the conclusion of
`SameBase.PowerBaseLowerBound Real.pi` for exponents `ν > 2` (with `≤` in place of `<`).
This is the proved baseline. The candidate result asks for the same conclusion for every `ν > 1`.

This file is an addition to OpenAI's library made on a local branch.
-/

namespace OAI

namespace PiExponent

namespace SameBase

/-- The proved baseline: exponents above `2`, from OpenAI's theorem. -/
theorem pi_power_base_lower_bound_of_two_lt (g : ℕ) (hg : 2 ≤ g) (ν : ℝ) (hν : 2 < ν) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℤ,
      ((g : ℝ) ^ n) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (g : ℝ) ^ n| := by
  obtain ⟨Q, _, hQ⟩ := pi_eventual_lower_bound ν hν
  refine ⟨Q, fun n hn p => ?_⟩
  have hpow : Q ≤ g ^ n :=
    calc Q ≤ n := hn
      _ ≤ 2 ^ n := Nat.lt_two_pow_self.le
      _ ≤ g ^ n := Nat.pow_le_pow_left hg n
  have h := hQ p (g ^ n) hpow
  simpa using h

end SameBase

end PiExponent

end OAI
