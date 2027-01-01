/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.OrbifoldNormalization
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.SmoothReduction
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Criterion

/-! # Recovering the original orbifold and scale from a spherical end -/

open Set Filter Manifold MeasureTheory Bamler BryantBlueprint
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
noncomputable section
namespace BryantBlueprint

theorem CylindricalSourceData.secondCountable {X : Type*} [TopologicalSpace X]
    {d : X → X → ℝ≥0∞} {smooth : (X → ℝ) → Prop} {L : (X → ℝ) → X → ℝ}
    (H : CylindricalSourceData X d smooth L) : SecondCountableTopology X := by
  obtain ⟨P, _, _, h, e, _⟩ := H
  exact (e ⟨-1, by norm_num⟩).isEmbedding.secondCountableTopology

end BryantBlueprint

namespace BryantOrbifold
universe u
variable {X : Type u} [MetricSpace X] {A : Atlas X}
variable {g : RiemannianMetric A} {f : SmoothFunction A}

/-- The regular end and its chart have the same metric and potential on all overlaps. -/
structure SphericalExterior {Y : Type u} [TopologicalSpace Y] {B : Atlas Y}
    (g : RiemannianMetric B) (f : SmoothFunction B) where
  Space : Type u
  [topology : TopologicalSpace Space]
  [charts : ChartedSpace V Space]
  [manifold : IsManifold model ∞ Space]
  [regularSpace : T3Space Space]
  [sigmaCompact : SigmaCompactSpace Space]
  exterior : SmoothExterior g f Space
  chart : NormalEndChart exterior.metric exterior.potential
  estimates : IntrinsicSphericalEndEstimates chart

attribute [instance] SphericalExterior.topology SphericalExterior.charts SphericalExterior.manifold
  SphericalExterior.regularSpace SphericalExterior.sigmaCompact

/-- The normalized soliton equations convert the intrinsic estimates on this exterior into
the coordinate bounds used in the rotation proof. -/
theorem SphericalExterior.bounds (E : SphericalExterior g f) (hs : SolitonEquations g f) :
    SphericalEndBounds E.chart := E.estimates.toBounds (E.exterior.soliton hs)

/-- The weak spherical-end input, stated for the raw orbifold and its actual Hamilton
normalization. The conclusion constrains only a regular exterior of the underlying space. -/
structure SphericalEndInput (g : RiemannianMetric A) (f : SmoothFunction A) where
  raw : CylindricalModel g f → (∀ᶠ x in cocompact X, 0 < g.scalar x) ∧
    Tendsto f (cocompact X) atTop
  normalized : CylindricalModel g f → ∀ (p : X) (C : ℝ) (hC : 0 < C),
    (∀ x, f p ≤ f x) → (∀ x, g.scalar x + g.energy f x = C) →
    SphericalExterior (g.rescale C hC) (f.subConstant (f p))

/-- The map and its lifts are defined on the original orbifold space. The scale factor is
computed from its original metric and potential at every point. -/
def IsBryantUpToScale (m : BryantModel) (g : RiemannianMetric A) (f : SmoothFunction A) : Prop :=
  ∃ (p : X) (C : ℝ) (hC : 0 < C), (∀ x, f p ≤ f x) ∧ (∀ x, g.scalar x + g.energy f x = C) ∧
    Nonempty (ModelIsometry (g.rescale C hC) (f.subConstant (f p)) m.metric m.potential)

theorem original_distance_le_rescaled (hd : ∀ x y, edist x y = g.lengthEDist x y)
    {C : ℝ} (hC : 0 < C) (x y : X) : edist x y ≤
      ENNReal.ofReal (Real.sqrt C⁻¹) * (g.rescale C hC).lengthEDist x y := by
  rw [hd]
  apply g.lengthEDist_le_of_quad (g.rescale C hC) (inv_pos.mpr hC) _ x y
  intro p z v
  change (g.lift p).inner z v v ≤ C⁻¹ * (C * (g.lift p).inner z v v)
  rw [inv_mul_cancel_left₀ hC.ne']

/-- The physical metric, the canonical volume and all tensor hypotheses are used at the
Hamilton scale. The only analytical information in the two remaining hypotheses is on
the regular end. -/
theorem SphericalExterior.identifies [ConnectedSpace X] [CompleteSpace X]
    [SecondCountableTopology X]
    {p : X} {C : ℝ} {hC : 0 < C} (E : SphericalExterior (g.rescale C hC) (f.subConstant (f p)))
    (m : BryantModel) (hPM : PositiveMassTheorem X)
    (hd : ∀ x y, edist x y = g.lengthEDist x y)
    (hs : SolitonEquations (g.rescale C hC) (f.subConstant (f p)))
    (hpr : IsProperMap (f.subConstant (f p) : X → ℝ))
    (hiso : ShellJetDecay (fun x => metricScalarAt E.exterior.metric (E.chart.chart x) -
      E.chart.rayScalar ‖x‖)) (hshear : E.chart.TangentialRicciSmall) :
    Nonempty (ModelIsometry (g.rescale C hC) (f.subConstant (f p)) m.metric m.potential) := by
  have hg := E.bounds hs
  obtain ⟨c, hmatch⟩ := E.chart.exists_bryant_matchedEnd m (E.exterior.soliton hs) hg.uniform_round
    hg.gram_jets hg.scalar_leading hiso hshear
  let q := g.rescale C hC
  have hdom := original_distance_le_rescaled hd hC
  have hcomplete := q.complete_dominatedMetric ENNReal.ofReal_ne_top hdom
  let _ : MetricSpace X := q.dominatedMetric ENNReal.ofReal_ne_top hdom
  let _ : CompleteSpace X := hcomplete
  exact matchedCriterion m hPM hs hpr ⟨p, sub_self _⟩ (fun _ _ => rfl) E.exterior hmatch

theorem CylindricalModel.normalize_with_end (H : CylindricalModel g f) (G : SphericalEndInput g f) :
    ∃ (p : X) (C : ℝ) (hC : 0 < C) (hp : ∀ x, f p ≤ f x)
      (he : ∀ x, g.scalar x + g.energy f x = C),
      SolitonEquations (g.rescale C hC) (f.subConstant (f p)) ∧
      IsProperMap (f.subConstant (f p) : X → ℝ) ∧
      SphericalEndBounds (G.normalized H p C hC hp he).chart := by
  let : ConnectedSpace X := H.connected
  let : NoncompactSpace X := H.noncompact
  obtain ⟨hR, hco⟩ := G.raw H
  obtain ⟨p, C, hC, hp, he, hnorm, hpr, _⟩ :=
    exists_normalized H.steady (positive_scalar_of_positive_end H.steady hR) hco
  exact ⟨p, C, hC, hp, he, hnorm, hpr, (G.normalized H p C hC hp he).bounds hnorm⟩

end BryantOrbifold
