/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.NormalJetLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.ProductNorm

/-! # The pulled-back Ricci tensor converges at moving log-polar points -/

noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2
local notation "UTwo" => Tensor0SField (I := I₄) (M := puncturedBlowdown) ∞ 2

/-- Joint convergence in scale, time and moving spatial point, in the full
bilinear norm. This includes arbitrary sequences of unit angular directions. -/
theorem normalMovingRicci_tendsto (C : NormalEndChart g f) (hs : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates) (hrd : C.UniformRoundLimit) (ha : C.BoundedAngularMetricJets)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {R : ℕ → ℝ} (hr : Tendsto R atTop atTop) (hpos : ∀ i, 0 < R i)
    {T : ℝ} {Y : Cart} (hT : T ∈ Ioo (0 : ℝ) 1) (hY : Y ≠ 0) :
    Tendsto (fun q : ℕ × (ℝ × Cart) => normalMovingForm C (R q.1) 1 q.2.1
      (metricRicci g) q.2.2) (atTop ×ˢ 𝓝 (T,Y))
      (𝓝 (polarCylinderRicciForm T hT.2 ⟨Y,hY⟩)) := by
  let L := atTop (α := ℕ) ×ˢ 𝓝 (T,Y)
  let r (i : ℕ × (ℝ × Cart)) := R i.1
  let t (i : ℕ × (ℝ × Cart)) := i.2.1
  let y (i : ℕ × (ℝ × Cart)) := i.2.2
  let D i := normalEuclideanData C (r i) 1 (t i) (0 : Two) (y i)
  have hv := eventually_normalChart_valid C (L := L) (R := r) (t := t) (y := y)
    (hr.comp tendsto_fst) (continuous_fst.continuousAt.tendsto.comp tendsto_snd)
    (continuous_snd.continuousAt.tendsto.comp tendsto_snd) hT.2 hY
  obtain ⟨Q⟩ := nonempty_puncturedGerm (puncturedShrinkingMetric T hT.2) (0 : UTwo)
    (isCompact_singleton (x := Y)) (singleton_subset_iff.mpr hY)
  have hG : JetsConverge L y Y (fun i => euclideanGram (D i).1) (euclideanGram Q.metric) :=
    normalData_metricJets C hT.2 hv Q (fun k => polarGramModel_spatial_jet_limit C hs hc hrd ha
      hscalar hr hpos k (T,Y) ⟨hT,hY⟩)
  apply tendsto_bilinear_of_pairs
  intro u v
  have h := (ricciTensor_jetsConverge hG u v).value
  have hQ := Q.punctured_ricci (Q.covers (mem_singleton Y)) u v
  rw [puncturedChart_apply hY] at hQ
  rw [hQ] at h
  apply h.congr'
  filter_upwards [hv] with i hi
  exact normalEuclideanData_ricci C hi u v

end BryantLaw
