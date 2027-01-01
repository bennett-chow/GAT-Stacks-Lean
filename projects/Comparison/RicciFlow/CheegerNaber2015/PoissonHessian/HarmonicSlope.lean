/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.HarmonicGradient

/-! # Centered oscillation of bounded harmonic functions at a prescribed small radius -/

noncomputable section
open Manifold Set
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PoissonHessian
open Analysis Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison

def harmonicSlopeFactor (n : ℕ) : ℝ := 10 * Real.sqrt (chengYauEnergyConstant n)

theorem harmonicSlopeFactor_nonneg (n : ℕ) : 0 ≤ harmonicSlopeFactor n := by
  unfold harmonicSlopeFactor
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [ConnectedSpace M] [T2Space (TangentBundle I M)]

/-- The two endpoint values differ by at most a dimensional multiple of their distance
times oscillation divided by radius. -/
theorem radial_harmonic_slope (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (x y : M) {r A : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hA : 0 ≤ A)
    (hy : 16 * (riemannianEDistOf g x y).toReal ≤ r)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g x r) (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) ∞ u (riemannianBallOf g x r))
    (hh : ∀ z ∈ riemannianBallOf g x r, laplacian (LeviCivita g) g u z = 0)
    (hb : ∀ z ∈ riemannianBallOf g x r, |u z| ≤ A) :
    |u x - u y| ≤ harmonicSlopeFactor (Module.finrank ℝ E) * A / r *
      (riemannianEDistOf g x y).toReal := by
  let d := (riemannianEDistOf g x y).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hd' : 16 * d ≤ r := hy
  have hscale : 4*(r/4) = r := by ring
  have hx : x ∈ riemannianClosedBallOf g x d := by
    change riemannianEDistOf g x x ≤ _
    rw [riemannianEDistOf_self]; exact bot_le
  have hxy : y ∈ riemannianClosedBallOf g x d := by
    change riemannianEDistOf g x y ≤ ENNReal.ofReal (riemannianEDistOf g x y).toReal
    rw [ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g x y)]
  have hle := dist_le_chengYau_of_harmonic_bound g hg x hd (by linarith : 3*d < r/4)
    zero_le_one hA (by simpa only [hscale] using hu) (c := 0)
    (by simpa only [hscale,sub_zero] using hb) (by simpa only [hscale] using hh)
    (by simpa only [hscale,one_pow,mul_neg_one] using hRic) hx hxy
  rw [Real.dist_eq] at hle
  apply hle.trans
  apply mul_le_mul_of_nonneg_right _ hd
  let C := Real.sqrt (chengYauEnergyConstant (Module.finrank ℝ E))
  have hc : 0 ≤ C := Real.sqrt_nonneg _
  change 2*C*A*((r/4)⁻¹+1) ≤ 10*C*A/r
  rw [inv_div,le_div_iff₀ hr]
  field_simp [hr.ne']
  nlinarith only [mul_le_mul_of_nonneg_left hr' (show 0≤2*C*A by positivity)]

end DifferentialGeometry.PoissonHessian
