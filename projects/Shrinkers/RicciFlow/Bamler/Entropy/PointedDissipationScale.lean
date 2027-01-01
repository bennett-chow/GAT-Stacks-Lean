/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedPerelmanAverage
import RicciFlow.Geometry.Operator.IntrinsicHessian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integral dissipation of the actual pointed kernel

The nonnegative Ricci-Hessian square is integrable on every closed positive
scale window and its integral is exactly the decrease of actual Perelman
entropy. Original-reference Nash entropy at twice the upper scale controls
that integral. Neither integrability nor a dissipation estimate is an input.

Source: Bamler I, arXiv:2008.07093v3, the proof of Theorem 10.2.
This is a finite-flow estimate; passage to a geometric/kernel limit and
rigidity remain separate obligations.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual nonnegative Perelman dissipation, with the intrinsic
Ricci-Hessian square and Riemannian volume at the original source time. -/
def pointedDissipation (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (T : ℝ) (x : M) (τ : ℝ) : ℝ :=
  2 * τ * (∫ y, K x T y (T - τ) * normSq0S (g (T - τ)) y 2
    (metricRicciAt (g (T - τ)) y +
      hessTensorAt (g (T - τ))
        (perelmanPotential (Module.finrank ℝ E) τ (fun z => K x T z (T - τ))) y -
      (1 / (2 * τ)) • metricTensor0S (g (T - τ)) y)
    ∂riemannianVolumeMeasure I M (g (T - τ)))

/-- Kernel positivity makes the actual dissipation nonnegative at every
admitted positive scale; no Ricci or curvature estimate is needed here. -/
theorem pointedDissipation_nonneg
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T τ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hTb : T ≤ b)
    (hτ : τ ∈ Ioc 0 (T - a)) (x : M) :
    0 ≤ pointedDissipation g K T x τ := by
  apply mul_nonneg (mul_nonneg (by norm_num) hτ.1.le)
  exact integral_nonneg fun y => mul_nonneg
    (hK.positive (T - τ) T (by linarith [hτ.2]) (by linarith [hτ.1]) hTb x y).le
    (normSq0S_nonneg _ y 2 _)

variable [I.Boundaryless]
variable {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
  (hS : IsSolutionOn S) {a b T : ℝ} {K : KernelFunction M}
  (hK : IsEvolvingHeatKernel S.family.metric a b K)
  (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
  (hflow : Ioo a T ⊆ D.regular) (hcarrier : Icc a T ⊆ D.carrier)
include hS hK hg hTb hflow hcarrier

/-- Actual dissipation is the within-scale derivative of negative W.
The oldest source face is included, with no differentiability beyond it. -/
theorem neg_pointedWEntropy_hasDerivWithinAt_scale
    {τ : ℝ} (hτ : τ ∈ Ioc 0 (T - a)) (x : M) :
    HasDerivWithinAt
      (fun r => -densityWEntropy (S.family.metric (T - r)) r
        (fun y => K x T y (T - r)))
      (pointedDissipation S.family.metric K T x τ) (Ioc 0 (T - a)) τ := by
  have h := pointedWEntropy_hasDerivWithinAt_scale S hS hK hg hTb hflow hcarrier hτ x
  dsimp only at h
  simp only [hessianSec_eq_hessTensorAt] at h
  simpa only [Pi.neg_apply, neg_mul, neg_neg, pointedDissipation] using! h.neg

/-- Nonnegativity of the genuine derivative supplies time integrability
of the actual dissipation, including a degenerate positive scale window. -/
theorem pointedDissipation_intervalIntegrable
    {δ L : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L) (hL : L ≤ T - a) (x : M) :
    IntervalIntegrable (pointedDissipation S.family.metric K T x) volume δ L := by
  have hsub : Icc δ L ⊆ Ioc 0 (T - a) :=
    fun _ hr => ⟨hδ.trans_le hr.1, hr.2.trans hL⟩
  have hd (r : ℝ) (hr : r ∈ Icc δ L) :=
    (neg_pointedWEntropy_hasDerivWithinAt_scale S hS hK hg hTb hflow hcarrier
      (hsub hr) x).mono hsub
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (g := fun r => -densityWEntropy (S.family.metric (T - r)) r
      (fun y => K x T y (T - r)))
  · rw [uIcc_of_le hδL]
    exact fun r hr => (hd r hr).continuousWithinAt
  · rw [min_eq_left hδL, max_eq_right hδL]
    intro r hr
    exact (hd r ⟨hr.1.le, hr.2.le⟩).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  · rw [min_eq_left hδL, max_eq_right hδL]
    intro r hr
    exact pointedDissipation_nonneg hK hTb (hsub ⟨hr.1.le, hr.2.le⟩) x

/-- The actual time integral of the Ricci-Hessian square is exactly the
decrease of W, with integrability produced from the geometric assumptions. -/
theorem integral_pointedDissipation_eq
    {δ L : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L) (hL : L ≤ T - a) (x : M) :
    (∫ r in δ..L, pointedDissipation S.family.metric K T x r) =
      densityWEntropy (S.family.metric (T - δ)) δ (fun y => K x T y (T - δ)) -
        densityWEntropy (S.family.metric (T - L)) L (fun y => K x T y (T - L)) := by
  have hsub : Icc δ L ⊆ Ioc 0 (T - a) :=
    fun _ hr => ⟨hδ.trans_le hr.1, hr.2.trans hL⟩
  have hd (r : ℝ) (hr : r ∈ Icc δ L) :=
    (neg_pointedWEntropy_hasDerivWithinAt_scale S hS hK hg hTb hflow hcarrier
      (hsub hr) x).mono hsub
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδL
    (fun r hr => (hd r hr).continuousWithinAt)
    (fun r hr => (hd r ⟨hr.1.le, hr.2.le⟩).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    (pointedDissipation_intervalIntegrable S hS hK hg hTb hflow hcarrier hδ hδL hL x)
  simpa only [neg_sub_neg] using he

variable [NeZero (Module.finrank ℝ E)]

/-- Original-reference Nash entropy controls the full positive-window
dissipation. The two endpoints may coincide; the earliest source is allowed. -/
theorem integral_pointedDissipation_le_neg_two_mul_pointedNashEntropy
    {δ L : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L) (h2L : 2 * L ≤ T - a) (x : M) :
    0 ≤ (∫ r in δ..L, pointedDissipation S.family.metric K T x r) ∧
      (∫ r in δ..L, pointedDissipation S.family.metric K T x r) ≤
        -2 * pointedNashEntropy S.family.metric K (T - 2 * L) T x := by
  have hLpos : 0 < L := hδ.trans_le hδL
  have hL : L ≤ T - a := by linarith
  refine ⟨intervalIntegral.integral_nonneg hδL (fun r hr =>
    pointedDissipation_nonneg hK hTb ⟨hδ.trans_le hr.1, hr.2.trans hL⟩ x), ?_⟩
  rw [integral_pointedDissipation_eq S hS hK hg hTb hflow hcarrier hδ hδL hL x]
  have hWδ := pointedWEntropy_nonpos S hS hK hg hTb hflow hcarrier
    ⟨hδ, hδL.trans hL⟩ x
  have hWL := abs_pointedWEntropy_le_neg_two_mul_pointedNashEntropy
    S hS hK hg hTb hflow hcarrier hLpos h2L x
  have hWLnonpos := pointedWEntropy_nonpos S hS hK hg hTb hflow hcarrier ⟨hLpos, hL⟩ x
  rw [abs_of_nonpos hWLnonpos] at hWL
  linarith only [hWδ, hWL]

/-- A genuine Nash lower bound produces arbitrarily small integrated
dissipation, without a derivative, integrability or limit hypothesis. -/
theorem integral_pointedDissipation_le_of_nash_lower_bound
    {δ L ε : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L) (h2L : 2 * L ≤ T - a) (x : M)
    (hN : -ε ≤ pointedNashEntropy S.family.metric K (T - 2 * L) T x) :
    0 ≤ (∫ r in δ..L, pointedDissipation S.family.metric K T x r) ∧
      (∫ r in δ..L, pointedDissipation S.family.metric K T x r) ≤ 2 * ε := by
  obtain ⟨hpos, hbound⟩ := integral_pointedDissipation_le_neg_two_mul_pointedNashEntropy
    S hS hK hg hTb hflow hcarrier hδ hδL h2L x
  exact ⟨hpos, by linarith only [hbound, hN]⟩

end RicciFlow.Bamler.Entropy
