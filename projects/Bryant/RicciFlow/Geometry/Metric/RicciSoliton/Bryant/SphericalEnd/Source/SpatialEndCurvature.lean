/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SpatialEndJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.CurvatureScale

/-! # Curvature bounds on a whole end from subsequential cylindrical charts

Each test sequence has its own subsequence and one spatial coordinate chart
around each chosen physical center at the scalar-curvature scale. The product
chart, its coordinates, and its radius need not be shared by other sequences.
The argument uses the spatial compactness criterion underlying BCDMZ,
Proposition 3.16. All curvature norms in the conclusions use the original
metric or its physical scalar rescaling.
-/

noncomputable section
open Filter Manifold Set
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian BryantLaw
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp [LinkAmbient]⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {p : ℕ → M}

/-- Local charts about the specified physical centers whose Gram matrices at
scale `R(pᵢ)g` converge with all derivatives to those of one round cylinder.
A single coordinate ball can be parametrized by `Cart` in this definition. -/
structure PointedScalarCylinderCharts (g : SmoothRiemannianMetric I₄ M) (p : ℕ → M) where
  scalar_pos : ∀ i, 0 < metricScalarAt g (p i)
  chart : ℕ → Cart → M
  chart_local : ∀ i, IsLocalDiffeomorph I₄ I₄ ∞ (chart i)
  center : ℕ → Cart
  chart_center : ∀ i, chart i (center i) = p i
  limitChart : Cart → RoundLink × ℝ
  limit_local : IsLocalDiffeomorph I₄ P ∞ limitChart
  limitCenter : Cart
  linkScale : ℝ
  linkScale_pos : 0 < linkScale
  metric_jets : JetsConverge atTop center limitCenter
    (fun i => euclideanGram (localPullMetric (scaleMetric (metricScalarAt g (p i)) (scalar_pos i) g)
      (chart i) (chart_local i)))
    (euclideanGram (localPullMetric (cylinderMetric (scaleMetric linkScale linkScale_pos
      roundLinkMetric)) limitChart limit_local))

namespace PointedScalarCylinderCharts
variable (D : PointedScalarCylinderCharts g p)
include D

theorem curvature_ratios :
    Tendsto (fun i => ΔG g ⟨metricScalarAt g,metricScalar_smooth g⟩ (p i) /
      metricScalarAt g (p i)^2) atTop (𝓝 0) ∧
    Tendsto (fun i => normSq0S g (p i) 2 (metricRicciAt g (p i)) /
      metricScalarAt g (p i)^2) atTop (𝓝 (1/3 : ℝ)) := by
  have h := tendsto_curvature_ratios_of_cylindrical_charts g (p := D.center) (x := D.limitCenter)
    (fun i => metricScalarAt g (p i)) D.scalar_pos D.chart D.chart_local D.limitChart D.limit_local
    D.linkScale_pos D.metric_jets
  exact ⟨h.1.congr fun i => by rw [D.chart_center], h.2.congr fun i => by rw [D.chart_center]⟩

/-- The squared norm of each physical scalar-rescaled curvature jet has a
finite limit along the convergent test sequence. -/
theorem curvature_jet_limit (k : ℕ) :
    ∃ A : ℝ, Tendsto (fun i => normSq0S g (p i) (4+k) (iterCov g 4 (metricRm04 g) k (p i)) /
      metricScalarAt g (p i)^(2+k)) atTop (𝓝 A) := by
  refine ⟨_, (tendsto_spatial_curvature_jet_normSq D.metric_jets k).congr fun i => ?_⟩
  rw [curvature_jet_normSq_localPull,D.chart_center,NormalEndChart.curvature_normSq_rescale]

/-- The squared differential norm of the scalar of the rescaled metric tends
to zero, since the cylinder scalar is constant. -/
theorem scalar_gradient_limit :
    Tendsto (fun i => let G := scaleMetric (metricScalarAt g (p i)) (D.scalar_pos i) g
      normSq0S G (p i) 1 (iterCov G 0 (NormalEndChart.scalarCurvatureTensor G) 1 (p i)))
      atTop (𝓝 0) := by
  let G i := scaleMetric (metricScalarAt g (p i)) (D.scalar_pos i) g
  let H i := localPullMetric (G i) (D.chart i) (D.chart_local i)
  let K := cylinderMetric (scaleMetric D.linkScale D.linkScale_pos roundLinkMetric)
  let H₀ := localPullMetric K D.limitChart D.limit_local
  have hA (v : Fin 0 → Cart) : JetsConverge atTop D.center D.limitCenter
      (fun i y => NormalEndChart.scalarCurvatureTensor (H i) y v)
      (fun y => NormalEndChart.scalarCurvatureTensor H₀ y v) := by
    apply (scalar_jetsConverge D.metric_jets).congr
    · exact .of_forall fun _ => .of_forall fun _ =>
        (NormalEndChart.scalarCurvatureTensor_apply ..).symm
    · exact .of_forall fun _ => (NormalEndChart.scalarCurvatureTensor_apply ..).symm
  have h := tendsto_covariant_tensor_normSq D.metric_jets hA 1
  have hnum (z : Cart) : metricScalarAt H₀ z = 6 / D.linkScale :=
    (metricScalarAt_localPull K D.limitChart D.limit_local z).trans
      (scalar_shrinking_cylinder D.linkScale_pos (D.limitChart z))
  change Tendsto (fun i => normSq0S (H i) (D.center i) 1
    (iterCov (H i) 0 (NormalEndChart.scalarCurvatureTensor (H i)) 1 (D.center i))) atTop
    (𝓝 (normSq0S H₀ D.limitCenter 1
      (iterCov H₀ 0 (NormalEndChart.scalarCurvatureTensor H₀) 1 D.limitCenter))) at h
  rw [scalar_jet_one_zero_of_constant H₀ _ hnum] at h
  apply h.congr
  intro i
  exact (scalar_jet_normSq_localPull (G i) (D.chart i) (D.chart_local i) 1 (D.center i)).trans
    (by rw [D.chart_center i])

end PointedScalarCylinderCharts

/-- Every sequence of centers escaping in `L` has a subsequence with smooth
cylindrical charts at the physical scalar-curvature scale. -/
def HasSubsequentialScalarCylinderCharts {ι : Type*} (g : SmoothRiemannianMetric I₄ M)
    (L : Filter ι) (z : ι → M) : Prop :=
  ∀ y : ℕ → ι, Tendsto y atTop L → ∃ σ : ℕ → ℕ, StrictMono σ ∧
    Nonempty (PointedScalarCylinderCharts g (fun j => z (y (σ j))))

namespace HasSubsequentialScalarCylinderCharts
variable {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated] {z : ι → M}
  (D : HasSubsequentialScalarCylinderCharts g L z)
include D

theorem curvature_ratios :
    Tendsto (fun i => ΔG g ⟨metricScalarAt g,metricScalar_smooth g⟩ (z i) /
      metricScalarAt g (z i)^2) L (𝓝 0) ∧
    Tendsto (fun i => normSq0S g (z i) 2 (metricRicciAt g (z i)) /
      metricScalarAt g (z i)^2) L (𝓝 (1/3 : ℝ)) := by
  constructor <;> apply tendsto_of_subseq_tendsto <;> intro y hy
  · obtain ⟨σ,_,⟨h⟩⟩ := D y hy
    exact ⟨σ,h.curvature_ratios.1⟩
  · obtain ⟨σ,_,⟨h⟩⟩ := D y hy
    exact ⟨σ,h.curvature_ratios.2⟩

omit [T3Space M] in
theorem eventually_scalar_pos : ∀ᶠ i in L, 0 < metricScalarAt g (z i) := by
  by_contra h
  obtain ⟨y,hy,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp h)
  obtain ⟨σ,_,⟨C⟩⟩ := D y hy
  exact hbad (σ 0) (C.scalar_pos 0)

/-- An unbounded sequence of rescaled intrinsic norms would have a cylindrical
subsequence where those same norms converge to a finite value. -/
theorem curvature_jet_uniform (k : ℕ) :
    ∃ B ≥ 0, ∀ᶠ i in L, ∀ h : 0 < metricScalarAt g (z i),
      let G := scaleMetric (metricScalarAt g (z i)) h g
      normSq0S G (z i) (4+k) (iterCov G 4 (metricRm04 G) k (z i)) ≤ B := by
  let N i := normSq0S g (z i) (4+k) (iterCov g 4 (metricRm04 g) k (z i)) /
    metricScalarAt g (z i) ^ (2+k)
  suffices H : ∃ B ≥ 0, ∀ᶠ i in L, N i ≤ B by
    obtain ⟨B,hB,hb⟩ := H
    exact ⟨B,hB,hb.mono fun i hi h =>
      (NormalEndChart.curvature_normSq_rescale g (z i) h k).le.trans hi⟩
  by_contra h
  obtain ⟨S,hS⟩ := L.exists_antitone_basis
  have hseq (n : ℕ) : ∃ i ∈ S n, (n : ℝ) < N i := by
    by_contra! hbad
    exact h ⟨n,Nat.cast_nonneg n,Filter.mem_of_superset (hS.mem n) fun i hi => hbad i hi⟩
  choose y hy hbad using hseq
  obtain ⟨σ,hσ,⟨C⟩⟩ := D y (hS.tendsto hy)
  obtain ⟨A,hlim⟩ := C.curvature_jet_limit k
  have hdiv : Tendsto (fun n => N (y (σ n))) atTop atTop :=
    tendsto_atTop_mono (fun n => (hbad (σ n)).le)
      (tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop)
  exact (not_tendsto_atTop_of_tendsto_nhds hlim) hdiv

end HasSubsequentialScalarCylinderCharts
end BryantBlueprint
