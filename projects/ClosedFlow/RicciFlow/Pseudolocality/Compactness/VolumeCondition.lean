/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.LocalVolume

/-! # The local noncollapsing condition used by pointed compactness -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry.Comparison
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

private theorem exists_small_radius {d b C : ℝ} (hd : 0 < d) (hb : 0 < b) (hC : 0 ≤ C) :
    ∃ a : ℝ, 0 < a ∧ a ≤ d ∧ a ≤ b ∧ a ^ 4 * C ^ 2 ≤ 1 := by
  let a := min (min d b) (min 1 (1 / (C + 1)))
  have ha : 0 < a := lt_min (lt_min hd hb) (lt_min zero_lt_one (by positivity))
  have ha1 : a ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have haC : a ≤ 1 / (C + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hprod : a * (C + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp haC
  have hac : a * C ≤ 1 := by nlinarith
  have haa : a * a ≤ a := mul_le_of_le_one_right ha.le ha1
  have haac : a * a * C ≤ 1 := (mul_le_mul_of_nonneg_right haa hC).trans hac
  have hnonneg : 0 ≤ a * a * C := by positivity
  have hsquare := mul_self_le_mul_self hnonneg haac
  refine ⟨a, ha, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  nlinarith [hsquare]

/-- Basepoint injectivity and local curvature on expanding balls supply the
exact small-ball noncollapse input of local pointed compactness. The radius
also fits the requested annular margin and curvature-scale constraint. -/
theorem local_compactness_volume_condition
    (P : ℕ → PointedRiemannianManifold.{u, uE, uH} I)
    (hcomplete : ∀ i, RiemannianMetricComplete (P i).metric)
    {K j : ℝ} (hK : 0 ≤ K) (hj : 0 < j)
    (S : ℕ → ℝ) (hS : Tendsto S atTop atTop)
    (hInj : ∀ i, ENNReal.ofReal j ≤
      intrinsicInjectivityRadiusOf (P i).metric (hcomplete i) (P i).basepoint)
    (hcurv : ∀ i, ∀ y ∈ riemannianBallOf (P i).metric (P i).basepoint (S i),
      Real.sqrt (Tensor0SBundle.normSq0S (P i).metric y 4
        (metricRm04At (P i).metric y)) ≤ K) :
    ∀ r R : ℝ, 0 < r → r < R → ∀ C : ℝ, 0 ≤ C →
      ∃ a kappa : ℝ, 0 < a ∧ 0 < kappa ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf (P i).metric (P i).basepoint r,
        ENNReal.ofReal (kappa * a ^ Module.finrank ℝ E) ≤
          riemannianVolumeMeasure (I := I) (M := (P i).M) (P i).metric
            (riemannianBallOf (P i).metric x a) := by
  intro r R hr hrR C hC
  obtain ⟨hrho, _, _, hkappa, hvol⟩ := eventually_uniform_local_volume_lower
    P hcomplete hK hj (show 0 < r + 1 by linarith) S hS hInj hcurv
  obtain ⟨a, ha, had, hab, haC⟩ := exists_small_radius
    (sub_pos.mpr hrR) (lt_min zero_lt_one (by linarith :
      0 < r + 1 + localVolumeRadius (Module.finrank ℝ E) K j hK)) hC
  refine ⟨a, _, ha, hkappa, by linarith, haC, ?_⟩
  filter_upwards [hvol] with i hi x hx
  apply hi x _ a ⟨ha, hab⟩
  change riemannianEDistOf (P i).metric (P i).basepoint x ≤ ENNReal.ofReal r at hx
  exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))

end RicciFlow.Pseudolocality.Compactness
