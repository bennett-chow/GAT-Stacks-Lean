/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashUniform

/-!
# Lower bounds for the actual kernel potential

The entropy-normalized kernel upper bound supplies the lower potential
bound used in Bamler III `eq_f_square_bound`. The normalization cancels
the backward time scale, leaving only dimension and scaled scalar deficit.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The actual potential lies above its pointed Nash entropy minus an
explicit dimension/scalar-deficit constant, at every positive scale. -/
theorem kernelPotential_ge_entropy_sub_log_bound
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (κ : ℝ) (hκ : 0 ≤ κ) (hdeficit : -Rmin * (T - s) ≤ κ) (p x : M) :
    pointedNashEntropy S.family.metric K s T p - Real.log (kernelBound (Module.finrank ℝ E) κ) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi) ≤
      kernelPotential S.family.metric K s T p x := by
  have h := kernel_normalized_le_universal S hS hK hg hflow hcarrier has hsT hTb
    hn Rmin hR κ hκ hdeficit T ⟨hsT, le_rfl⟩ p x
  have hu := hK.positive s T has hsT hTb p x
  have hτ := sub_pos.mpr hsT
  have hp := Real.rpow_pos_of_pos hτ ((Module.finrank ℝ E : ℝ) / 2)
  have he := Real.exp_pos (pointedNashEntropy S.family.metric K s T p)
  rw [abs_of_pos hu] at h
  have hl := Real.log_le_log (mul_pos (mul_pos hp he) hu) h
  rw [Real.log_mul (mul_pos hp he).ne' hu.ne', Real.log_mul hp.ne' he.ne',
    Real.log_rpow hτ, Real.log_exp] at hl
  unfold kernelPotential
  rw [Real.log_mul (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos).ne' hτ.ne']
  linarith only [hl]

/-- A Nash lower bound gives a nonnegative uniform constant `B` with
`f≥-B`. Its value depends only on dimension, scaled scalar deficit and Y. -/
theorem kernelPotential_ge_neg_entropy_bound
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s T Y : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (κ : ℝ) (hκ : 0 ≤ κ) (hdeficit : -Rmin * (T - s) ≤ κ)
    (p : M) (hN : -Y ≤ pointedNashEntropy S.family.metric K s T p) (x : M) :
    -max 0 (Y + Real.log (kernelBound (Module.finrank ℝ E) κ) +
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi)) ≤
      kernelPotential S.family.metric K s T p x := by
  have h := kernelPotential_ge_entropy_sub_log_bound S hS hK hg hflow hcarrier
    has hsT hTb hn Rmin hR κ hκ hdeficit p x
  have hm := le_max_right (0 : ℝ) (Y + Real.log (kernelBound (Module.finrank ℝ E) κ) +
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi))
  linarith only [h, hN, hm]

end RicciFlow.Bamler.Entropy
