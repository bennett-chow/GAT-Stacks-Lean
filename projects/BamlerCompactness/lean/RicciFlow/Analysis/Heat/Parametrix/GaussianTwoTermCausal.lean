/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Parametrix.ManifoldGaussianCausal
import RicciFlow.Analysis.Heat.Parametrix.GaussianResidualPowers

/-!
# Causal regularity of the exact two-term Gaussian expression

The principal exponent must exceed the requested derivative order. The actual
annular amplitude vanishes near the zero phase, so its inverse gap has no such
restriction. This is an analytic adapter, not an identification of the geometric
heat residual with the expression.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set
open scoped ContDiff Topology Manifold
namespace HeatParametrix
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The literal two-term Gaussian expression has a causal Cq extension under
actual finite regularity and inner-phase vanishing of its annular amplitude. -/
theorem contMDiffOn_causal_gaussian_two_term
    {U : Set (M × ℝ)} (hU : IsOpen U) {q N : ℕ} {S A B : M × ℝ → ℝ}
    (hS : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) q S U)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) q A U)
    (hB : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) q B U)
    (hS0 : ∀ z ∈ U, 0 < z.2 → 0 ≤ S z)
    {c : ℝ} (hc : 0 < c) (hz : ∀ z ∈ U, S z < c → B z = 0)
    (d : ℝ) (hN : (q : ℝ) < (N : ℝ) - d / 2) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) q
      ({z : M × ℝ | 0 < z.2}.indicator
        (fun z => gaussianPhase d z.2 (S z) * (z.2 ^ N * A z + z.2⁻¹ * B z))) U := by
  have hS4 : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) q (fun z => S z / 4) U :=
    hS.div_const 4
  have hp := contMDiffOn_causal_gaussian hU hS4 hA
    (fun z hz ht => div_nonneg (hS0 z hz ht) (by norm_num)) hN
  have hb := contMDiffOn_causal_gaussian_of_amplitude_zero hU hS4 hB
    (show 0 < c / 4 from by positivity)
    (fun z hz' hs => hz z hz' (by linarith)) (-1 - d / 2)
  have heq : ({z : M × ℝ | 0 < z.2}.indicator
      (fun z => gaussianPhase d z.2 (S z) * (z.2 ^ N * A z + z.2⁻¹ * B z))) =
      fun z => (4 * Real.pi) ^ (-d / 2) *
        (({z : M × ℝ | 0 < z.2}.indicator
          (fun z => z.2 ^ ((N : ℝ) - d / 2) * Real.exp (-(S z / 4) / z.2) * A z)) z +
        ({z : M × ℝ | 0 < z.2}.indicator
          (fun z => z.2 ^ (-1 - d / 2) * Real.exp (-(S z / 4) / z.2) * B z)) z) := by
    funext z
    by_cases ht : 0 < z.2
    · simp only [indicator_of_mem (show z ∈ {z : M × ℝ | 0 < z.2} from ht)]
      exact gaussianPhase_mul_two_term_rpow d (S z) (A z) (B z) N ht
    · simp only [indicator_of_notMem (show z ∉ {z : M × ℝ | 0 < z.2} from ht),
        add_zero, mul_zero]
  rw [heq]
  exact contMDiffOn_const.mul (hp.add hb)

end HeatParametrix
