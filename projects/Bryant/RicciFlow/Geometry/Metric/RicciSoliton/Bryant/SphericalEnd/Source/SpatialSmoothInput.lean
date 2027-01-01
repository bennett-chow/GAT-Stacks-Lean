/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SpatialScalarDecay

/-! # Smooth spherical-end input from spatial compactness and normal-chart topology

The unnormalized source needs a single spatial compactness statement on its
whole end. The scalar-normalized metrics are invariant under Hamilton scaling.
The remaining geometric input supplies one normal chart with the prescribed
metric and potential, before choosing any angular marking.
-/

noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Metric BryantLaw
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "L∞" => comap (norm : Cart → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Positive constant rescaling cancels against the change of scalar curvature
at the actual physical center. All the same local charts therefore work. -/
def PointedScalarCylinderCharts.rescale {p : ℕ → M} (D : PointedScalarCylinderCharts g p)
    {a : ℝ} (ha : 0 < a) : PointedScalarCylinderCharts (scaleMetric a ha g) p := by
  let G := scaleMetric a ha g
  have hp (i : ℕ) : 0 < metricScalarAt G (p i) := by
    rw [metricScalarAt_scaleMetric]
    exact mul_pos (inv_pos.mpr ha) (D.scalar_pos i)
  have hmet (i : ℕ) : scaleMetric (metricScalarAt G (p i)) (hp i) G =
      scaleMetric (metricScalarAt g (p i)) (D.scalar_pos i) g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    change metricScalarAt G (p i) * (a * g.inner x v w) = metricScalarAt g (p i) * g.inner x v w
    rw [metricScalarAt_scaleMetric]
    field_simp [ha.ne']
  refine
    { scalar_pos := hp
      chart := D.chart
      chart_local := D.chart_local
      center := D.center
      chart_center := D.chart_center
      limitChart := D.limitChart
      limit_local := D.limit_local
      limitCenter := D.limitCenter
      linkScale := D.linkScale
      linkScale_pos := D.linkScale_pos
      metric_jets := ?_ }
  change JetsConverge atTop D.center D.limitCenter
    (fun i => euclideanGram (localPullMetric (scaleMetric (metricScalarAt G (p i)) (hp i) G)
      (D.chart i) (D.chart_local i))) _
  simpa only [hmet] using D.metric_jets

omit [T3Space M] in
theorem HasSubsequentialScalarCylinderCharts.rescale {ι : Type*} {L : Filter ι} {z : ι → M}
    (D : HasSubsequentialScalarCylinderCharts g L z) {a : ℝ} (ha : 0 < a) :
    HasSubsequentialScalarCylinderCharts (scaleMetric a ha g) L z := by
  intro y hy
  obtain ⟨σ,hσ,⟨C⟩⟩ := D y hy
  exact ⟨σ,hσ,⟨C.rescale ha⟩⟩

omit [T3Space M] in
theorem HasSubsequentialScalarCylinderCharts.comp {ι κ : Type*} {L : Filter ι} {F : Filter κ}
    {z : ι → M} (D : HasSubsequentialScalarCylinderCharts g L z)
    {u : κ → ι} (hu : Tendsto u F L) : HasSubsequentialScalarCylinderCharts g F (z ∘ u) :=
  fun y hy => D (u ∘ y) (hu.comp hy)

omit [T3Space M] in
/-- A sequence whose chart radii tend to infinity escapes every compact subset,
since its potential tends to infinity on the normal end. -/
theorem NormalEndChart.tendsto_chart_cocompact (C : NormalEndChart g f) :
    Tendsto C.chart L∞ (cocompact M) := by
  apply hasBasis_cocompact.tendsto_right_iff.mpr
  intro K hK
  obtain ⟨B,hB⟩ := (hK.image f.contMDiff.continuous).bddAbove
  filter_upwards [tendsto_comap.eventually_gt_atTop (max B C.start)] with x hx
  intro hy
  have hb := hB (mem_image_of_mem f hy)
  rw [C.potential_eq x ((C.source_iff x).mpr ((le_max_right ..).trans_lt hx))] at hb
  exact (not_lt.mpr hb) ((le_max_left ..).trans_lt hx)

/-- The smooth black-box contract reduces to subsequential scalar-normalized
cylinder charts for the original source and the existence of a normal end chart
for each Hamilton normalization. The output chart carries all the end estimates. -/
def SmoothSphericalEndInput.ofScalarCylinderCharts [SigmaCompactSpace M]
    (hcyl : SmoothCylindricalModel g f → HasSubsequentialScalarCylinderCharts g (cocompact M) id)
    (hchart : SmoothCylindricalModel g f → ∀ (p : M) (a : ℝ) (ha : 0 < a),
      (∀ x, f p ≤ f x) → (∀ x, hamiltonEnergy g f x = a) →
      Nonempty (NormalEndChart (scaleMetric a ha g) (f - ContMDiffMap.const (f p)))) :
    SmoothSphericalEndInput g f where
  raw H := H.raw_of_scalar_cylinder_charts (hcyl H)
  normalized H p a ha hp he := by
    let := H.connected
    let := H.noncompact
    let C := Classical.choice (hchart H p a ha hp he)
    let hsp := (hcyl H).rescale ha
    obtain ⟨hpos,hf⟩ := H.raw_of_scalar_cylinder_charts (hcyl H)
    have hs : PositiveSolitonChart (scaleMetric a ha g) (f - ContMDiffMap.const (f p)) := by
      refine ⟨⟨steady_scale_shift H.steady (f p) ha, fun x => ?_⟩, fun x => sub_nonneg.mpr (hp x),
        fun x => ?_⟩
      · change hamiltonEnergy _ _ x = 1
        rw [hamiltonEnergy_scale_shift,he,inv_mul_cancel₀ ha.ne']
      · rw [metricScalarAt_scaleMetric]
        exact mul_pos (inv_pos.mpr ha) (positive_scalar_of_positive_end H.steady hpos x)
    exact C.sphericalEndOfScalarCylinderCharts hs
      (tendsto_atTop_add_const_right _ (-f p) hf) (hsp.comp C.tendsto_chart_cocompact)

end BryantBlueprint
