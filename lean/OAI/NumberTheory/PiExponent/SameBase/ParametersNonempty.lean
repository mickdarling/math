import OAI.NumberTheory.PiExponent.Approximation.Parameters

/-!
# Base parameters exist for every positive exponent

On the same-base branch `Parameters ν` carries a free real field `tau`, and the gap conditions are
measured against `1 - tau` instead of `1 - theta`. OpenAI's original structure (the case
`tau = theta`) is empty for `ν ≤ 2`. This file checks that the generalized structure is not:
taking `tau = 1` makes the gap conditions easy for every `ν > 0`.

Consequently the statements `GlobalInterpolationStatement` and `AnalyticAggregateStatement`,
which now quantify over `1 < ν`, are not vacuous for `1 < ν ≤ 2` on account of `Parameters`.

This file is an addition to OpenAI's library made on a local branch.
-/

namespace OAI

namespace PiExponent

namespace SameBase

theorem nonempty_parameters_of_pos (ν : ℝ) (hν : 0 < ν) : Nonempty (Parameters ν) := by
  obtain ⟨theta, A, B, C, htheta, hthetaA, hAB, hB, -, hC, hBinv, hBC, hCtheta⟩ :=
    exists_rational_parameters 3 (by norm_num)
  have hA : (0 : ℝ) < A := lt_trans htheta hthetaA
  have hdiff : (0 : ℝ) < (A : ℝ) - theta := sub_pos.mpr hthetaA
  have hkey : (A : ℝ) * (1 - ((A : ℝ) - theta) / (2 * A)) - theta = ((A : ℝ) - theta) / 2 := by
    field_simp
    ring
  refine ⟨⟨theta, A, B, C, ((A : ℝ) - theta) / (2 * A), 1, htheta, hthetaA, hAB, hB, ?_, hC,
    hBinv, hBC, hCtheta, ?_, ?_, ?_⟩⟩
  · have : 0 < ν * ((A : ℝ) - theta) := mul_pos hν hdiff
    linarith
  · exact div_pos hdiff (by positivity)
  · rw [div_lt_one (by positivity)]
    linarith
  · rw [hkey]
    have : 0 < ν * (((A : ℝ) - theta) / 2) := mul_pos hν (by linarith)
    linarith

end SameBase

end PiExponent

end OAI
