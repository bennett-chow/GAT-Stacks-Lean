/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Coordinates.IsometricDifferential

/-! # Actual local distance comparison for an isometric differential -/
set_option autoImplicit false
noncomputable section
open Set Manifold Bundle DifferentialGeometry
open RicciFlow.Geometry.Metric.Coordinates RicciFlow.Analysis.Calculus
open scoped ContDiff Manifold Topology NNReal ENNReal
namespace RicciFlow.Geometry.Metric.Immersion
variable {m n : ℕ} {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin m)) H} [I.Boundaryless]
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RegularSpace M] [RegularSpace N]

/-- A smooth map whose actual differential preserves the metric at p has
arbitrarily sharp local distance comparison near p. Source and target dimensions
may differ. Three independently produced near-isometry bounds give K cubed. -/
theorem exists_open_riemannianEDist_comparison
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M → N} {p : M} (hf : ContMDiffAt I J ∞ f p)
    (hmetric : ∀ v w, h.inner (f p) (mfderiv I J f p v) (mfderiv I J f p w) =
      g.inner p v w)
    (K : ℝ≥0) (hK : 1 < K) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U, ∀ y ∈ U,
      riemannianEDistOf h (f x) (f y) ≤ (K : ℝ≥0∞) ^ 3 * riemannianEDistOf g x y ∧
      riemannianEDistOf g x y ≤ (K : ℝ≥0∞) ^ 3 * riemannianEDistOf h (f x) (f y) := by
  have hKr : (1 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨A, hA⟩ := exists_center_linear_isometry g p
  obtain ⟨B, hB⟩ := exists_center_linear_isometry h (f p)
  have hAf : ∀ v w, inner ℝ (A v) (A w) = g.inner p
      ((trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace I) p).symmL ℝ p v)
      ((trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace I) p).symmL ℝ p w) := by
    intro v w
    rw [inverse_chart_frame_self]
    exact hA v w
  have hBf : ∀ v w, inner ℝ (B v) (B w) = h.inner (f p)
      ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace J) (f p)).symmL ℝ (f p) v)
      ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace J) (f p)).symmL ℝ (f p) w) := by
    intro v w
    rw [inverse_chart_frame_self]
    exact hB v w
  obtain ⟨V, hpV, hV, hdV⟩ := exists_open_frozen_chart_comparison g p A hAf hKr
  obtain ⟨W, hpW, _hW, hdW⟩ := exists_open_frozen_chart_comparison h (f p) B hBf hKr
  obtain ⟨D, hD, hDn⟩ := normalized_coordinate_strict_isometry g h hf hmetric A B hA hB
  obtain ⟨O, hO, hpO, hLO, hAO⟩ :=
    HasStrictFDerivAt.exists_open_almost_isometry hD hDn K hK
  have hcoord : ContinuousAt (fun x => A (extChartAt I p x)) p :=
    A.continuous.continuousAt.comp (continuousAt_extChartAt p)
  have hn := Filter.inter_mem (V.isOpen.mem_nhds hpV)
    (Filter.inter_mem (hf.continuousAt.preimage_mem_nhds (W.isOpen.mem_nhds hpW))
      (hcoord.preimage_mem_nhds (hO.mem_nhds hpO)))
  obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.mp hn
  refine ⟨U, hUo, hpU, ?_⟩
  intro x hx y hy
  have hxV := (hU hx).1
  have hyV := (hU hy).1
  have hxW := (hU hx).2.1
  have hyW := (hU hy).2.1
  have hxO := (hU hx).2.2
  have hyO := (hU hy).2.2
  have he (z : M) (hz : z ∈ V) :
      B (writtenInExtChartAt I J p f (A.symm (A (extChartAt I p z)))) =
        B (extChartAt J (f p) (f z)) := by
    rw [A.symm_apply_apply]
    simp only [writtenInExtChartAt, Function.comp_apply,
      (extChartAt I p).left_inv (by simpa only [extChartAt_source] using hV hz)]
  have hL := hLO.dist_le_mul (A (extChartAt I p y)) hyO (A (extChartAt I p x)) hxO
  have hAL := hAO (A (extChartAt I p y)) hyO (A (extChartAt I p x)) hxO
  rw [he y hyV, he x hxV] at hL hAL
  simp only [dist_eq_norm, ← map_sub] at hL hAL
  have hLe := ENNReal.ofReal_le_ofReal hL
  have hALe := ENNReal.ofReal_le_ofReal hAL
  rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal] at hLe hALe
  have hdVe := hdV x hxV y hyV
  have hdWe := hdW (f x) hxW (f y) hyW
  simp only [ENNReal.ofReal_coe_nnreal] at hdVe hdWe
  constructor
  · calc
      _ ≤ K * ENNReal.ofReal ‖B (extChartAt J (f p) (f y) - extChartAt J (f p) (f x))‖ := hdWe.2
      _ ≤ K * (K * ENNReal.ofReal ‖A (extChartAt I p y - extChartAt I p x)‖) :=
        mul_le_mul_right hLe _
      _ ≤ K * (K * (K * riemannianEDistOf g x y)) :=
        mul_le_mul_right (mul_le_mul_right hdVe.1 _) _
      _ = _ := by rw [pow_succ, pow_two]; ac_rfl
  · calc
      _ ≤ K * ENNReal.ofReal ‖A (extChartAt I p y - extChartAt I p x)‖ := hdVe.2
      _ ≤ K * (K * ENNReal.ofReal ‖B (extChartAt J (f p) (f y) - extChartAt J (f p) (f x))‖) :=
        mul_le_mul_right hALe _
      _ ≤ K * (K * (K * riemannianEDistOf h (f x) (f y))) :=
        mul_le_mul_right (mul_le_mul_right hdWe.1 _) _
      _ = _ := by rw [pow_succ, pow_two]; ac_rfl

end RicciFlow.Geometry.Metric.Immersion
