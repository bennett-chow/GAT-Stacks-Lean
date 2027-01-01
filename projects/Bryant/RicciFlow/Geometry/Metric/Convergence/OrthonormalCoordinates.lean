/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.Frame
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients
import DifferentialGeometry.Topology.Manifold.ChartPartialDiffeomorph

/-! # Coordinates with a prescribed orthonormal differential -/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped ContDiff Manifold Topology
namespace RicciFlow.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Every smooth metric admits local coordinates whose differential at the
marked point is orthonormal, by a constant linear change of any chart. -/
theorem exists_orthonormal_coordinates (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (x : E), x ∈ Φ.source ∧ Φ x = p ∧
      ∀ v w : E, pullbackMetricCoefficients g Φ x v w = inner ℝ v w := by
  let c := extChartAtPartialDiffeomorph I ∞ p
  have hp : p ∈ c.source := mem_extChartAt_source p
  let a := c p
  have ha : a ∈ c.symm.source := c.map_source hp
  have hd : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ c.symm a := ⟨c.symm, ha, eqOn_refl _ _⟩
  let D : E ≃L[ℝ] TangentSpace I (c.symm a) := hd.mfderivToContinuousLinearEquiv (by simp)
  let L : E ≃L[ℝ] E := (normalFrame g (c.symm a)).trans D.symm
  let Φ := L.toDiffeomorph.toPartialDiffeomorph.trans c.symm
  let x := L.symm a
  have hx : L x = a := L.apply_symm_apply a
  refine ⟨Φ, x, ⟨mem_univ _, ?_⟩, ?_, ?_⟩
  · change L x ∈ c.symm.source
    simpa only [hx] using ha
  · change c.symm (L x) = p
    rw [hx]
    exact c.left_inv hp
  intro v w
  change g.inner (c.symm (L x))
    (mfderiv 𝓘(ℝ, E) I (c.symm ∘ L) x v) (mfderiv 𝓘(ℝ, E) I (c.symm ∘ L) x w) = _
  have hcs : MDifferentiableAt 𝓘(ℝ, E) I c.symm (L x) :=
    hx ▸ hd.contMDiffAt.mdifferentiableAt (by simp)
  rw [mfderiv_comp x hcs L.mdifferentiableAt, L.mfderiv_eq, hx]
  change g.inner (c.symm a) (D (L v)) (D (L w)) = _
  simpa only [L, ContinuousLinearEquiv.trans_apply, D.apply_symm_apply] using
    normalFrame_inner g (c.symm a) v w

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Uniform quadratic metric comparison on a neighborhood of a point at which
the coordinate differential is orthonormal. -/
theorem eventually_elliptic_of_orthonormal_coordinates
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g : SmoothRiemannianMetric I M) (Φ : PartialDiffeomorph 𝓘(ℝ, V) I V M ∞)
    {x : V} (hx : x ∈ Φ.source)
    (hframe : ∀ v w : V, pullbackMetricCoefficients g Φ x v w = inner ℝ v w) :
    ∀ᶠ y in 𝓝 x, ∀ v : V,
      3 / 4 * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients g Φ y v v ∧
        pullbackMetricCoefficients g Φ y v v ≤ 3 / 2 * ‖v‖ ^ 2 := by
  let B := pullbackMetricCoefficients g Φ
  have hc := (contDiffOn_pullback_metric_coefficients g Φ.open_source Φ.contMDiffOn_toFun)
    |>.continuousOn.continuousAt (Φ.open_source.mem_nhds hx)
  have hn := hc.tendsto.eventually (Metric.ball_mem_nhds (B x) (by norm_num : 0 < (1 / 4 : ℝ)))
  filter_upwards [hn] with y hy
  intro v
  have hd : ‖B y - B x‖ ≤ 1/4 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hy.le
  have hh := ((B y - B x).le_opNorm₂ v v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (norm_nonneg v)) (norm_nonneg v))
  change |B y v v - B x v v| ≤ _ at hh
  have h0 : B x v v = ‖v‖ ^ 2 := (hframe v v).trans (real_inner_self_eq_norm_sq v)
  rw [h0] at hh
  obtain ⟨hl, hu⟩ := abs_le.mp hh
  change 3 / 4 * ‖v‖ ^ 2 ≤ B y v v ∧ B y v v ≤ 3 / 2 * ‖v‖ ^ 2
  constructor <;> nlinarith [sq_nonneg ‖v‖]

end RicciFlow.Geometry.Metric
