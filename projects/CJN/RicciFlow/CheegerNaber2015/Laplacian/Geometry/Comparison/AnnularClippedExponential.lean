/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.AnnularExponentialBarrier
import DifferentialGeometry.Geometry.Metric.Distance.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Compact Lipschitz exponential barriers with their actual inner and outer values. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Integral.Measure
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The normalized exponential profile clipped to its inner and outer annular values. -/
def annularClippedExponential (g : SmoothRiemannianMetric I M) (o : M) (x : M) : ℝ :=
  annularExponentialProfile (3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) 2
    (projIcc 1 2 (by norm_num) (riemannianEDistOf g o x).toReal)

/-- The actual clipped barrier is compact and intrinsically Lipschitz on a
complete manifold, with its exact inner, outer and open-annulus values. -/
theorem annular_clipped_exponential_properties
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M) :
    HasCompactSupport (annularClippedExponential g o) ∧
    (∃ L : ℝ≥0, ∀ x y, edist (annularClippedExponential g o x)
      (annularClippedExponential g o y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y) ∧
    (∀ x, annularClippedExponential g o x ∈ Icc 0 1) ∧
    (∀ x ∈ riemannianClosedBallOf g o 1, annularClippedExponential g o x = 1) ∧
    (∀ x ∉ riemannianBallOf g o 2, annularClippedExponential g o x = 0) ∧
    ∀ x, (riemannianEDistOf g o x).toReal ∈ Icc 1 2 →
      annularClippedExponential g o x =
        annularExponentialProfile (3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) 2
          (riemannianEDistOf g o x).toReal := by
  let Φ := annularExponentialProfile (3 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) 2
  obtain ⟨_, hΦ, _, hΦ1, hΦ2, hΦrange, _⟩ :=
    annular_exponential_profile_properties
      (m := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) (Nat.cast_nonneg _) (by norm_num : (1 : ℝ) < 2)
  change Φ 1 = 1 at hΦ1
  change Φ 2 = 0 at hΦ2
  have hzero (x : M) (hx : x ∉ riemannianBallOf g o 2) :
      annularClippedExponential g o x = 0 := by
    have hr : 2 ≤ (riemannianEDistOf g o x).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (riemannianEDistOf_ne_top g o x)).mp
        (le_of_not_gt hx)
    unfold annularClippedExponential
    rw [projIcc_of_right_le _ hr]
    exact hΦ2
  have hc : HasCompactSupport (annularClippedExponential g o) := by
    apply (hg.closedEBall_isCompact o 2).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (hg.closedEBall_isCompact o 2).isClosed
    intro x hx
    have hb : x ∈ riemannianBallOf g o 2 := by
      by_contra h
      exact hx (hzero x h)
    exact (show riemannianEDistOf g o x < ENNReal.ofReal 2 from hb).le
  obtain ⟨L, hL⟩ := hΦ.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_Icc (1 : ℝ) 2) isCompact_Icc
  have hclip : LipschitzWith L (fun t : ℝ => Φ (projIcc 1 2 (by norm_num) t)) := by
    simpa only [mul_one, Function.comp_def, Set.domRestrict_apply, Φ] using
      (lipschitzOnWith_iff_restrict.mp hL).comp (LipschitzWith.projIcc (by norm_num : (1 : ℝ) ≤ 2))
  refine ⟨hc, ⟨L, ?_⟩, ?_, ?_, hzero, ?_⟩
  · intro x y
    exact (hclip _ _).trans (mul_le_mul' (le_refl (L : ℝ≥0∞))
      (Geometry.Metric.riemannianDistance_toReal_lipschitz g o x y))
  · intro x
    exact hΦrange _ (projIcc 1 2 (by norm_num) (riemannianEDistOf g o x).toReal).property
  · intro x hx
    have hr : (riemannianEDistOf g o x).toReal ≤ 1 :=
      (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top g o x) (by norm_num)).mp hx
    unfold annularClippedExponential
    rw [projIcc_of_le_left _ hr]
    exact hΦ1
  · intro x hx
    unfold annularClippedExponential
    rw [projIcc_of_mem _ hx]
end DifferentialGeometry
