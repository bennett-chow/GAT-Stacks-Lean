/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.NashLogGradient
import RicciFlow.Bamler.Entropy.NashRicci
import RicciFlow.Geometry.Operator.Gradient.SqrtBound

/-!
# A Lipschitz Gaussian profile for the entropy-normalized heat kernel

This is the gradient reduction in Bamler III `Prop_inheriting_bounds`,
`eq_nab_v_v_C_5`--`eq_nab_w_C_5`. The logarithmic kernel bound and Nash gradient
bound are derived for the same actual Ricci-flow kernel. We enlarge the
normalizing coefficient by `exp 1`, which keeps the square-root argument at
least one. No gradient bound or target energy is an extra hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.HeatKernelBootstrap
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- Logarithm of the dimensional normalization used by the Gaussian profile. -/
def kernelProfileLogFactor (n : ℕ) (tau Rmin : ℝ) : ℝ :=
  1 + Real.log (logGradientKernelBound n (Rmin * tau)) -
    Real.log (tau ^ ((n : ℝ) / 2))

/-- Its metric Lipschitz constant depends only on dimension, time gap and the
scalar lower bound at the original reference time. -/
def kernelProfileLipschitz (n : ℕ) (tau Rmin : ℝ) : ℝ≥0 :=
  (⟨2 / Real.sqrt tau, by positivity⟩ +
    ⟨Real.sqrt ((n : ℝ) / (2 * tau) - Rmin), Real.sqrt_nonneg _⟩) / 2

/-- Positive time separation gives a strictly positive profile constant. -/
theorem kernelProfileLipschitz_pos (n : ℕ) {tau : ℝ} (htau : 0 < tau) (Rmin : ℝ) :
    0 < kernelProfileLipschitz n tau Rmin := by
  have hs : 0 < Real.sqrt tau := Real.sqrt_pos.mpr htau
  apply (NNReal.coe_pos).mp
  change 0 < (2 / Real.sqrt tau + Real.sqrt ((n : ℝ) / (2 * tau) - Rmin)) / 2
  positivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same positive kernel column is a Gaussian of a smooth Lipschitz profile,
weighted by the actual pointed Nash entropy. All coefficients are explicit and
independent of the manifold, kernel and spatial pole. -/
theorem kernel_eq_gaussian_profile
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) (y : M) :
    ∃ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w ∧ (∀ x, 1 ≤ w x) ∧
      (∀ x z, edist (w x) (w z) ≤
        (kernelProfileLipschitz (Module.finrank ℝ E) (t - s) Rmin : ℝ≥0∞) *
          riemannianEDistOf (S.family.metric t) x z) ∧
      ∀ x, K x t y s =
        Real.exp (kernelProfileLogFactor (Module.finrank ℝ E) (t - s) Rmin) *
          Real.exp (-(w x) ^ 2 - pointedNashEntropy S.family.metric K s t x) := by
  let N := pointedNashEntropy S.family.metric K s t
  let u := fun x ↦ K x t y s
  let B := kernelProfileLogFactor (Module.finrank ℝ E) (t - s) Rmin
  let F := fun x ↦ B - (Real.log (u x) + N x)
  let w := fun x ↦ Real.sqrt (F x)
  have hΔ : 0 < t - s := sub_pos.mpr hst
  have hu (x : M) : 0 < u x := hK.positive s t has hst htb x y
  have huSmooth : ContMDiff I 𝓘(ℝ) ∞ u :=
    hK.classicalCore.spatialSmooth s t has hst htb y
  have hlogSmooth : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.log (u x)) := fun x ↦
    (Real.contDiffAt_log.mpr (hu x).ne').contMDiffAt.comp x (huSmooth x)
  have hNSmooth : ContMDiff I 𝓘(ℝ) ∞ N := pointedNashEntropy_contMDiff hK has hst htb
  have hFLog (x : M) : F x = 1 + Real.log
      (logGradientKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) *
        Real.exp (-N x) / ((t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * u x)) := by
    rw [Real.log_div (mul_pos (logGradientKernelBound_pos _ _) (Real.exp_pos _)).ne'
      (mul_pos (Real.rpow_pos_of_pos hΔ _) (hu x)).ne',
      Real.log_mul (logGradientKernelBound_pos _ _).ne' (Real.exp_pos _).ne',
      Real.log_mul (Real.rpow_pos_of_pos hΔ _).ne' (hu x).ne', Real.log_exp]
    dsimp [F, B, kernelProfileLogFactor]
    ring
  have hF (x : M) : 1 ≤ F x := by
    rw [hFLog]
    have hh := kernel_log_entropy_ratio_nonneg S hS hK hg hflow hcarrier
      has hst htb hn Rmin hR x y
    change 0 ≤ Real.log _ at hh
    linarith only [hh]
  have hFsmooth : ContMDiff I 𝓘(ℝ) ∞ F := contMDiff_const.sub (hlogSmooth.add hNSmooth)
  have hwSmooth : ContMDiff I 𝓘(ℝ) ∞ w := fun x ↦
    (Real.contDiffAt_sqrt (lt_of_lt_of_le zero_lt_one (hF x)).ne').contMDiffAt.comp x
      (hFsmooth x)
  have hlogGrad (x : M) :
      Real.sqrt (normGradSqFun (S.family.metric t) (fun z ↦ Real.log (u z)) x) ≤
        (2 / Real.sqrt (t - s)) * Real.sqrt (F x) := by
    have hbound := kernel_gradient_div_le_entropy_normalized S hS hK hg hflow hcarrier
      has hst htb hn Rmin hR x y
    have heq : Real.sqrt (normGradSqFun (S.family.metric t)
        (fun z ↦ Real.log (u z)) x) =
        Real.sqrt (normGradSqFun (S.family.metric t) u x) / u x := by
      rw [sqrt_normGradSqFun_comp _ (huSmooth.mdifferentiable (by simp) x)
        (Real.differentiableAt_log (hu x).ne'), Real.deriv_log', abs_inv, abs_of_pos (hu x)]
      ring
    rw [heq]
    apply hbound.trans
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    rw [hFLog]
    linarith
  have hNGrad (x : M) : Real.sqrt (normGradSqFun (S.family.metric t) N x) ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (t - s)) - Rmin) :=
    Real.sqrt_le_sqrt (pointedNashEntropy_gradient_sq_le S hS hK hg hflow hcarrier
      has hst htb hn x Rmin hR)
  refine ⟨w, hwSmooth, ?_, ?_, ?_⟩
  · intro x
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hF x)
  · exact lipschitz_sqrt_const_sub_add (S.family.metric t)
      (RiemannianMetricComplete.of_compact _) hlogSmooth hNSmooth B
      ⟨2 / Real.sqrt (t - s), by positivity⟩
      ⟨Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (t - s)) - Rmin), Real.sqrt_nonneg _⟩
      hF hlogGrad hNGrad
  · intro x
    change u x = Real.exp B * Real.exp (-(Real.sqrt (F x)) ^ 2 - N x)
    rw [Real.sq_sqrt (zero_le_one.trans (hF x)), ← Real.exp_add]
    have he : B + (-F x - N x) = Real.log (u x) := by dsimp [F]; ring
    rw [he, Real.exp_log (hu x)]

end RicciFlow.Bamler.Structure
