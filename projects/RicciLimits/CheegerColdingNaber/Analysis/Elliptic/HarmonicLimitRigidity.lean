/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.HarmonicGradient

/-! Constancy of limits of actual sublinear harmonic approximations. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Actual harmonic functions with sublinear oscillation and vanishing curvature
error have constant limits along every family of pointed bounded source lifts.
No gradient estimate or limit harmonicity is assumed. -/
theorem eq_of_sublinear_harmonic_approximations
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (R q A c : ℕ → ℝ) (hR : ∀ i, 0 < R i) (hq : ∀ i, 0 ≤ q i) (hA : ∀ i, 0 ≤ A i)
    (hRtop : Tendsto R atTop atTop)
    (hsub : Tendsto (fun i => A i / R i) atTop (𝓝 0))
    (hcurv : Tendsto (fun i => A i * q i) atTop (𝓝 0))
    (u : ∀ i, M i → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) (riemannianBallOf (g i) (o i) (4 * R i)))
    (hbound : ∀ i x, x ∈ riemannianBallOf (g i) (o i) (4 * R i) → |u i x - c i| ≤ A i)
    (hharm : ∀ i x, x ∈ riemannianBallOf (g i) (o i) (4 * R i) →
      laplacian (LeviCivita (g i)) (g i) (u i) x = 0)
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (4 * R i))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q i ^ 2))))
    {Y : Type*} (F : Y → ℝ) (lift : ∀ i, Y → M i)
    (hlift : ∀ z, ∃ r : ℝ, 0 ≤ r ∧ ∀ᶠ i in atTop,
      lift i z ∈ riemannianClosedBallOf (g i) (o i) r)
    (hvalue : ∀ z, Tendsto (fun i => u i (lift i z)) atTop (𝓝 (F z))) :
    ∀ x y, F x = F y := by
  intro x y
  obtain ⟨rx, hrx, hx⟩ := hlift x
  obtain ⟨ry, hry, hy⟩ := hlift y
  let r := max rx ry
  have hr : 0 ≤ r := hrx.trans (le_max_left _ _)
  let C := 2 * Real.sqrt (chengYauEnergyConstant (Module.finrank ℝ E))
  have hC : 0 ≤ C := by positivity
  have hlim : Tendsto (fun i => (C * (A i / R i + A i * q i)) * (2 * r)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero, zero_mul] using
      ((hsub.add hcurv).const_mul C).mul_const (2 * r)
  have hest : ∀ᶠ i in atTop, dist (u i (lift i x)) (u i (lift i y)) ≤
      (C * (A i / R i + A i * q i)) * (2 * r) := by
    filter_upwards [hx, hy, hRtop.eventually_gt_atTop (3 * r)] with i hix hiy hiR
    have hix' : lift i x ∈ riemannianClosedBallOf (g i) (o i) r :=
      (riemannianClosedBallOf_mono (g i) (o i) (le_max_left rx ry)) hix
    have hiy' : lift i y ∈ riemannianClosedBallOf (g i) (o i) r :=
      (riemannianClosedBallOf_mono (g i) (o i) (le_max_right rx ry)) hiy
    have hd : (riemannianEDistOf (g i) (lift i x) (lift i y)).toReal ≤ 2 * r := by
      apply ENNReal.toReal_le_of_le_ofReal (by positivity)
      calc
        _ ≤ riemannianEDistOf (g i) (lift i x) (o i) +
            riemannianEDistOf (g i) (o i) (lift i y) :=
          riemannianEDistOf_triangle (g i) _ _ _
        _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := by
          rw [riemannianEDistOf_comm (g i) (lift i x) (o i)]
          exact add_le_add hix' hiy'
        _ = ENNReal.ofReal (2 * r) := by
          rw [← ENNReal.ofReal_add hr hr]
          congr 1
          ring
    have hh := dist_le_chengYau_of_harmonic_bound (g i) (hg i) (o i) hr hiR
      (hq i) (hA i) (hu i) (hbound i) (hharm i) (hRic i) hix' hiy'
    apply hh.trans
    have hcoeff : 2 * Real.sqrt (chengYauEnergyConstant (Module.finrank ℝ E)) *
        A i * ((R i)⁻¹ + q i) = C * (A i / R i + A i * q i) := by
      dsimp only [C]
      rw [div_eq_mul_inv]
      ring
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_left hd (mul_nonneg hC
      (add_nonneg (div_nonneg (hA i) (hR i).le) (mul_nonneg (hA i) (hq i))))
  have hzero : dist (F x) (F y) ≤ 0 :=
    le_of_tendsto_of_tendsto ((hvalue x).dist (hvalue y)) hlim hest
  exact dist_eq_zero.mp (le_antisymm hzero dist_nonneg)

end DifferentialGeometry
