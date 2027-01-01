/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedCurvatureTransport
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedCurvatureInput

/-! # Metric distortion throughout a calibrated parabolic tube -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry.LocalBarrier
open scoped Manifold ContDiff Topology
namespace BryantBlueprint.SteadyTranslation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
  (hc : RiemannianMetricComplete (I := I) g) (hsol : gradientRicciSoliton g f 0)
local notation "Φ" => canonicalFlowDiffeomorph g f 0 hc hsol
local notation "G" => canonicalMetricFamily g f 0 hc hsol

set_option maxHeartbeats 500000 in
-- The estimate rewrites the Ricci equation in the physical and dilated clocks.
/-- Distortion between any two times of the length-dilated canonical solution from
a zeroth curvature bound along one physical worldline. -/
theorem scaled_worldline_distortion {d : ℝ} (hd : 0 < d) {a b C : ℝ}
    (x : M) (hRm : ∀ r ∈ Icc a b,
      curvDerivNorm 0 (scaleMetric (d ^ 2) (sq_pos_of_pos hd) (G (r / d ^ 2))) x ≤ C)
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (w : TangentSpace I x) :
    let H := fun t => scaleMetric (d ^ 2) (sq_pos_of_pos hd) (G (t / d ^ 2))
    (H u).inner x w w ≤ Real.exp (2 * ((Module.finrank ℝ E : ℝ) * C) * |u-v|) *
      (H v).inner x w w := by
  let K := (Module.finrank ℝ E : ℝ) * C
  have hd' := sq_pos_of_pos hd
  have htime {t : ℝ} (ht : t ∈ Icc a b) : t/d^2 ∈ Icc (a/d^2) (b/d^2) :=
    ⟨div_le_div_of_nonneg_right ht.1 hd'.le,div_le_div_of_nonneg_right ht.2 hd'.le⟩
  have h := metric_inner_le_exp_of_local_ricci (Ω := {x}) (G) (K := K*d^2)
    (fun r _ z w v => (canonicalMetricFamily_ricciFlow g f 0 hc hsol
      (show r ∈ canonicalTimeDomain 0 by simp [canonicalTimeDomain]) z w v).hasDerivWithinAt)
    (fun r hr z hz v => by
      have hx : z = x := hz
      subst z
      have ht : r*d^2 ∈ Icc a b := ⟨(div_le_iff₀ hd').mp hr.1,(le_div_iff₀ hd').mp hr.2⟩
      have hh := hRm _ ht
      rw [mul_div_cancel_right₀ _ hd'.ne'] at hh
      exact (original_trace_bounds_of_scaled_curvature (G r) hd x hh).2 v)
    (htime hu) (htime hv) (mem_singleton _) w
  have he : 2*(K*d^2)*|u/d^2-v/d^2| = 2*K*|u-v| := by
    rw [← sub_div,abs_div,abs_of_pos hd']
    field_simp
  rw [he] at h
  dsimp only
  rw [scaleMetric_inner,scaleMetric_inner]
  exact (mul_le_mul_of_nonneg_left h hd'.le).trans_eq (mul_left_comm ..)

/-- Uniform physical curvature on the entire translated tube after calibration
by an arbitrary positive limiting axial speed. -/
theorem calibrated_translated_curvature_bound {N : Type*} (i : ℕ → N → M) (k : ℕ)
    {α : ℝ} (hα : 0 < α) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hzero : Tendsto d atTop (𝓝 0))
    {a b δ C : ℝ} (hδ : 0 < δ)
    (hRm : ∀ᶠ n in atTop, ∀ t ∈ Icc (a - δ) (b + δ), ∀ z,
      curvDerivNorm k (scaleMetric ((d n) ^ 2) (sq_pos_of_pos (hd n)) (G (t / (d n) ^ 2)))
        (i n z) ≤ C) (A : ℝ) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ s : ℝ, |s| ≤ A → ∀ z,
      curvDerivNorm k (scaleMetric ((d n) ^ 2) (sq_pos_of_pos (hd n)) (G (t / (d n) ^ 2)))
        (Φ (s / (α * d n)) (i n z)) ≤ C := by
  filter_upwards [eventually_translated_curvature_bound g f hc hsol i k d hd hzero hδ hRm (A/α)]
    with n hn
  intro t ht s hs z
  rw [← div_div]
  apply hn t ht (s/α) _ z
  rw [abs_div,abs_of_pos hα]
  exact div_le_div_of_nonneg_right hs hα.le

end BryantBlueprint.SteadyTranslation
