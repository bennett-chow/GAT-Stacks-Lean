/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.NormalRescalingLimit
import RicciFlow.Geometry.Metric.Family.UniformVolumeDomination
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Thickening

/-! # Uniform actual normal Jacobians over compact terminal parameters -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- Joint continuity of the actual rescaled Gram Jacobian and two-slice
volume ratio on one common normal-tube and coefficient-collar range. -/
theorem NormalChartTube.continuousOn_rescaled_volume_family
    {b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    {g : ℝ → SmoothRiemannianMetric I M} {J J₀ : Set ℝ} {α : M}
    (T : NormalChartTube b g J α) {C : Set (ℝ × M)} (hCT : C ⊆ T.base)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J₀)
    (hCJ₀ : ∀ p ∈ C, p.1 ∈ J₀) (η R : ℝ)
    (hη : ∀ p ∈ C, ∀ τ : ℝ, |τ| < η → p.1 - τ ∈ J₀) :
    ContinuousOn (fun q : ℝ × (C × Metric.closedBall (0 : E) R) =>
      normalCoordinateDensity b (coordinateMetricFrame g α) g q.2.1.val
        (Real.sqrt q.1 • q.2.2.val) *
      riemannianVolumeDensity (g q.2.1.val.1) (g (q.2.1.val.1 - q.1))
        (expMap (g q.2.1.val.1) q.2.1.val.2
          (orthonormalFrameVector b (coordinateMetricFrame g α) q.2.1.val
            (Real.sqrt q.1 • q.2.2.val))))
      ({τ : ℝ | |τ| < η ∧ Real.sqrt τ * R < T.radius} ×ˢ univ) := by
  let V := Metric.closedBall (0 : E) R
  let U := {τ : ℝ | |τ| < η ∧ Real.sqrt τ * R < T.radius}
  have hp : Continuous (fun q : ℝ × (C × V) => q.2.1.val) :=
    continuous_subtype_val.comp continuous_snd.fst
  have harg : Continuous (fun q : ℝ × (C × V) =>
      (q.2.1.val, Real.sqrt q.1 • q.2.2.val)) :=
    hp.prodMk ((Real.continuous_sqrt.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd.snd))
  have hmem : MapsTo (fun q : ℝ × (C × V) =>
      (q.2.1.val, Real.sqrt q.1 • q.2.2.val)) (U ×ˢ univ)
        (T.base ×ˢ Metric.ball 0 T.radius) := by
    intro q hq
    refine ⟨hCT q.2.1.property, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hv : ‖q.2.2.val‖ ≤ R := by
      simpa only [V, Metric.mem_closedBall, dist_zero_right] using q.2.2.property
    exact (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)).trans_lt hq.1.2
  have hY := T.smooth_map.continuousOn.comp harg.continuousOn hmem
  have hD := T.smooth_density.continuousOn.comp harg.continuousOn hmem
  have hρ := hg.joint_volume_density_continuousOn.comp
    (f := fun q : ℝ × (C × V) =>
      ((q.2.1.val.1, q.2.1.val.1 - q.1),
        expMap (g q.2.1.val.1) q.2.1.val.2
          (orthonormalFrameVector b (coordinateMetricFrame g α) q.2.1.val
            (Real.sqrt q.1 • q.2.2.val))))
    ((hp.fst.prodMk (hp.fst.sub continuous_fst)).continuousOn.prodMk hY)
    (fun q hq => ⟨⟨hCJ₀ _ q.2.1.property, hη _ q.2.1.property q.1 hq.1.1⟩, mem_univ _⟩)
  exact hD.mul hρ


/-- The actual Gram density times the actual earlier-volume ratio tends to
one uniformly over compact terminal parameters and every fixed vector ball. -/
theorem NormalChartTube.rescaled_volume_density_uniform_compact
    {b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    {g : ℝ → SmoothRiemannianMetric I M} {J J₀ : Set ℝ} {α : M}
    (T : NormalChartTube b g J α) {C : Set (ℝ × M)}
    (hC : IsCompact C) (hCT : C ⊆ T.base)
    (hJ₀ : IsOpen J₀) (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J₀)
    (hCJ₀ : ∀ p ∈ C, p.1 ∈ J₀) (R : ℝ) :
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝 0, ∀ p ∈ C, ∀ v : E, ‖v‖ ≤ R →
      |1 - normalCoordinateDensity b (coordinateMetricFrame g α) g p (Real.sqrt τ • v) *
        riemannianVolumeDensity (g p.1) (g (p.1 - τ))
          (expMap (g p.1) p.2
            (orthonormalFrameVector b (coordinateMetricFrame g α) p (Real.sqrt τ • v)))| < ε := by
  have hS : Prod.fst '' C ⊆ J₀ := by
    rintro _ ⟨p, hp, rfl⟩
    exact hCJ₀ p hp
  obtain ⟨η, hη, hηJ⟩ := (hC.image continuous_fst).exists_thickening_subset_open hJ₀ hS
  have hgap : ∀ p ∈ C, ∀ τ : ℝ, |τ| < η → p.1 - τ ∈ J₀ := by
    intro p hp τ hτ
    apply hηJ
    apply Metric.mem_thickening_iff.mpr
    refine ⟨p.1, ⟨p, hp, rfl⟩, ?_⟩
    simpa only [Real.dist_eq, sub_sub_cancel_left, abs_neg] using hτ
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let V := Metric.closedBall (0 : E) R
  let : CompactSpace V := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) R)
  let U := {τ : ℝ | |τ| < η ∧ Real.sqrt τ * R < T.radius}
  have hU : U ∈ 𝓝 (0 : ℝ) := by
    have h₁ : {τ : ℝ | |τ| < η} ∈ 𝓝 0 :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds
        (by simpa only [mem_ofPred_eq, abs_zero] using hη)
    have h₂ : {τ : ℝ | Real.sqrt τ * R < T.radius} ∈ 𝓝 0 :=
      (isOpen_lt (Real.continuous_sqrt.mul_const R) continuous_const).mem_nhds
        (by simpa only [mem_ofPred_eq, Real.sqrt_zero, zero_mul] using T.radius_pos)
    exact inter_mem h₁ h₂
  let F (τ : ℝ) (q : C × V) :=
    normalCoordinateDensity b (coordinateMetricFrame g α) g q.1.val (Real.sqrt τ • q.2.val) *
      riemannianVolumeDensity (g q.1.val.1) (g (q.1.val.1 - τ))
        (expMap (g q.1.val.1) q.1.val.2
          (orthonormalFrameVector b (coordinateMetricFrame g α) q.1.val (Real.sqrt τ • q.2.val)))
  have hFc : ContinuousOn (Function.uncurry F) (U ×ˢ univ) :=
    T.continuousOn_rescaled_volume_family hCT hg hCJ₀ η R hgap
  have hF0 (q : C × V) : F 0 q = 1 := by
    dsimp only [F]
    rw [Real.sqrt_zero, zero_smul, sub_zero, T.density_zero _ (hCT q.1.property),
      riemannianVolumeDensity_self, mul_one]
  intro ε hε
  obtain ⟨W, hW, hw⟩ :=
    (isCompact_univ : IsCompact (univ : Set (C × V))).mem_uniformity_of_prod
      hFc (mem_of_mem_nhds hU) (Metric.dist_mem_uniformity hε)
  rw [nhdsWithin_eq_nhds.mpr hU] at hW
  filter_upwards [hW] with τ hτ p hp v hv
  have h := hw τ hτ
    (⟨p, hp⟩, ⟨v, by simpa only [V, Metric.mem_closedBall, dist_zero_right] using hv⟩)
      (mem_univ _)
  change dist (F τ _) (F 0 _) < ε at h
  rw [hF0, dist_comm, Real.dist_eq] at h
  exact h

end DifferentialGeometry.Geometry.Riemannian.Exponential
