/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.AnnularJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialDecay
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling

/-! # Uniform intrinsic curvature and tensor derivatives in the rescaled metrics -/

noncomputable section
open Filter Manifold Set
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Tensor DifferentialGeometry.Tensor.RSTensor BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Cov" => Tensor0SField (I := I₄) (M := M) ∞

/-- Parabolic rescaling of every covariant derivative of the curvature tensor. -/
theorem curvatureJet_rescale (g : SmoothRiemannianMetric I₄ M) {R : ℝ} (hR : 0 < R) (j : ℕ)
    (x : M) : let G := scaleMetric R⁻¹ (inv_pos.mpr hR) g
    covariantJetSize G (metricRm04 G) j x =
      (√R) ^ (2 + j) * covariantJetSize g (metricRm04 g) j x := by
  have h := sqrt_normSq0S_iterCov_metricRm04_scaleMetric_sq g (√R)⁻¹
    (inv_pos.mpr (Real.sqrt_pos.mpr hR)) j x
  simpa only [covariantJetSize, inv_pow, Real.sq_sqrt hR.le, inv_inv] using h

/-- The same rescaling formula for tensors whose amplitude is normalized separately. -/
theorem tensorJet_rescale (g : SmoothRiemannianMetric I₄ M) {R : ℝ} (hR : 0 < R)
    {d : ℕ} (A : Cov d) (m : ℝ) (j : ℕ) (x : M) :
    covariantJetSize (scaleMetric R⁻¹ (inv_pos.mpr hR) g) (m • A) j x =
      (√R) ^ (d + j) * (|m| * covariantJetSize g A j x) := by
  have h := sqrt_normSq0S_scaleMetric_sq g (√R)⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr hR))
    (d + j) x (iterCov g d (m • A) j x)
  simp only [inv_pow,Real.sq_sqrt hR.le,inv_inv] at h
  rw [← covariantJetSize_smul]
  unfold covariantJetSize
  rw [iterCov_scaleMetric]
  exact h

/-- For arbitrary large scales and all points above a fixed positive fraction of
that height, the rescaled curvature has uniformly bounded derivatives. -/
theorem eventually_rescaled_curvature (C : NormalEndChart g f) (hc : C.ScaledCurvatureEstimates)
    {a : ℝ} (ha : 0 < a) (j : ℕ) :
    ∃ K ≥ 0, ∀ᶠ R : ℝ in atTop, ∀ hR : 0 < R, ∀ x, a * R ≤ f x →
      let G := scaleMetric R⁻¹ (inv_pos.mpr hR) g
      covariantJetSize G (metricRm04 G) j x ≤ K := by
  obtain ⟨K,hK,h⟩ := eventually_curvature_scale_jets C hc j ha
  refine ⟨K,hK,h.mono fun R hi hR x hx => ?_⟩
  dsimp only
  rw [show covariantJetSize (scaleMetric R⁻¹ (inv_pos.mpr hR) g)
      (metricRm04 (scaleMetric R⁻¹ (inv_pos.mpr hR) g)) j x = _ from curvatureJet_rescale g hR j x]
  calc _ ≤ (√R) ^ (2 + j) * (K * (√R)⁻¹ ^ (2 + j)) :=
        mul_le_mul_of_nonneg_left (hi x hx j le_rfl) (by positivity)
       _ = K := by
        rw [inv_pow]
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hR)]

theorem ricciJet_le_curvature (g : SmoothRiemannianMetric I₄ M) (j : ℕ) (x : M) :
    covariantJetSize g (metricRicci g) j x ≤
      √((Module.finrank ℝ Cart : ℝ) ^ ((2 + j) + 2)) * covariantJetSize g (metricRm04 g) j x := by
  unfold covariantJetSize
  rw [show metricRicci g = metricTraceCovariantFourField g (metricRm04 g) from
    levi_civita_ricci_section_eq_riemann_trace g]
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (iterRic_normSq_le g (metricRm04 g) j x)

theorem scalarJet_le_ricci (g : SmoothRiemannianMetric I₄ M) (j : ℕ) (x : M) :
    covariantJetSize g (NormalEndChart.scalarCurvatureTensor g) j x ≤
      √((Module.finrank ℝ Cart : ℝ) ^ ((0 + j) + 2)) * covariantJetSize g (metricRicci g) j x := by
  unfold covariantJetSize
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (iterCov_metricTrace_normSq_le g (metricRicci g) j x)

end BryantLaw
