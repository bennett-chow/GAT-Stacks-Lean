/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalHarnack.Curve
import RicciFlow.Analysis.Parabolic.LocalLiYau.Normalized
import DifferentialGeometry.Geometry.Metric.CurveEnergy.CompactBall

/-! # Local geometric heat Harnack from the center of a reference ball -/
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Local heat Harnack uses only Ricci control on the twice-radius ball. The
actual smooth minimizing curve, its containment and its exact energy are
constructed internally from completeness. -/
theorem local_heat_harnack_from_center
    {D : RealTimeInterval} (g : SmoothRiemannianMetric I M)
    (hc : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ univ))
    (hslice : ∀ t : ℝ, t ∈ D.carrier → ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hpos : ∀ t : ℝ, t ∈ D.carrier → ∀ x : M, 0 < u t x)
    (hpde : ∀ t : ℝ, t ∈ D.regular → ∀ x : M,
      HasDerivAt (fun s => u s x) (laplacian (LeviCivita g) g (u t) x) t)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hslab : Icc 0 b ⊆ D.regular)
    {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r)) (-κ))
    (hscale : b * (κ + (r⁻¹) ^ 2) ≤ 1)
    (y : M) (hy : y ∈ riemannianBallOf g o r) :
    u a o ≤ (b / a) ^ localLiYauConstant (Module.finrank ℝ E) *
      Real.exp ((riemannianEDistOf g o y).toReal ^ 2 / (2 * (b - a))) * u b y := by
  let : NeZero (Module.finrank ℝ E) := ⟨ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hn)⟩
  obtain ⟨γ, hγ, hγa, hγb, hstay, henergy⟩ :=
    exists_contMDiff_curve_energy_eq_of_isCompact_riemannianClosedBall
      g o y hab hy (hc.closedEBall_isCompact o r)
  have hreg : Icc a b ⊆ D.regular := fun t ht => hslab ⟨ha.le.trans ht.1, ht.2⟩
  have hly (t : ℝ) (ht : t ∈ Icc a b) :
      normGradSqFun g (fun z => Real.log (u t z)) (γ t) / 2 -
        localLiYauConstant (Module.finrank ℝ E) / t ≤
          deriv (fun s => Real.log (u s (γ t))) t := by
    apply local_li_yau_short_time g hc hn u hu hslice hpos hpde (ha.trans_le ht.1)
      (fun s hs => hslab ⟨hs.1, hs.2.trans ht.2⟩) hκ hr o hRic
      ((mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ κ + (r⁻¹) ^ 2)).trans hscale)
      (γ t) (hstay ht)
  have hh := heat_harnack_along_curve_of_liYau g u hu hpos γ hγ ha hab.le hreg hly
  rw [hγa, hγb, henergy, div_div, mul_comm (b - a) 2] at hh
  exact hh

end RicciFlow.Analysis.Parabolic
