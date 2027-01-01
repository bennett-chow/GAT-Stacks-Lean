/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupRadiusAtlas
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalCanonicalRegularChart

/-! # The original radius atlas for an arbitrary first rescaling of a smooth steady source -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))

include H hB he in
/-- Given any original blowup sequence presenting the measured steady source, its
recenterings at any interior pole and on any compactly bounded past slab admit
one original Ricci-flow curvature radius and heat-converging atlas. -/
theorem exists_firstBlowup_radius_atlas_with_distances
    (t : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (t n)) (l : ℕ → ℝ≥0)
    [∀ n, NeZero (l n)] (hc : FConvergesOnCompactIntervals
      (fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)) P)
    (s : P.times) (q : P.flow.Slice s) {a : ℝ} (ha : a < s) :
    ∃ B : FirstBlowupSlab S t p l a s,
      let hW : Ioc a (s : ℝ) ⊆ P.times := fun _ h => hdom (h.2.trans_lt (P.subset s.2))
      let ν := P.closedPointedPastMeasure s q hW B.greatest
      let Q := MetricFlowPair.ofConjugateHeatFlowSupport ν
      Tendsto (fun n => Bamler.MetricFlowPair.fDistance (B.pair n) Q ∅) atTop (𝓝 0) ∧
      Q.flow.IsHConcentrated (bamlerHn 4) ∧
        ∃ y : Q.flow.Slice ⟨s, B.greatest.1⟩, Nonempty (B.RadiusAtlas ν y) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc 4) M
  let : ConnectedSpace M := H.connected
  have hH := S.isHConcentrated_of_stationary_presentation hB hdom he exists_smooth_source_cutoff
  have htime := S.isTimeContinuous_of_stationary_presentation hB hdom he exists_smooth_source_cutoff
  obtain ⟨B,D,_,_,hD,_⟩ := S.exists_firstBlowupSlab t p l hc hH hdom s q ha
  refine ⟨B,?_⟩
  intro hW ν Q
  have hcon : Q.flow.IsHConcentrated (bamlerHn 4) := (hH.restrict P.flow hW).restrictSupport ν
  have hf := P.closedPointedPast_isTimeContinuous s q hW B.greatest htime
  obtain ⟨y⟩ := Q.nonempty_slice ⟨s,B.greatest.1⟩
  exact ⟨hD.tendsto_fDistance,hcon,y,B.nonempty_radiusAtlas ν hcon
    (Q.flow.isTimeContinuous_iff_past_future.mp hf).2
    (P.closedPointedPast_hasSingletonSlice s q hW B.greatest) y hD⟩

include H hB he in
/-- Given any original blowup sequence presenting the measured steady source, its
recenterings at any interior pole and on any compactly bounded past slab admit
one original Ricci-flow curvature radius and heat-converging atlas. -/
theorem exists_firstBlowup_radius_atlas
    (t : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (t n)) (l : ℕ → ℝ≥0)
    [∀ n, NeZero (l n)] (hc : FConvergesOnCompactIntervals
      (fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)) P)
    (s : P.times) (q : P.flow.Slice s) {a : ℝ} (ha : a < s) :
    ∃ B : FirstBlowupSlab S t p l a s,
      let hW : Ioc a (s : ℝ) ⊆ P.times := fun _ h => hdom (h.2.trans_lt (P.subset s.2))
      let ν := P.closedPointedPastMeasure s q hW B.greatest
      let Q := MetricFlowPair.ofConjugateHeatFlowSupport ν
      Q.flow.IsHConcentrated (bamlerHn 4) ∧
        ∃ y : Q.flow.Slice ⟨s, B.greatest.1⟩, Nonempty (B.RadiusAtlas ν y) := by
  obtain ⟨B,_,h⟩ := H.exists_firstBlowup_radius_atlas_with_distances
    hB hdom e he t p l hc s q ha
  exact ⟨B,h⟩

end BryantBlueprint.SmoothCylindricalModel
