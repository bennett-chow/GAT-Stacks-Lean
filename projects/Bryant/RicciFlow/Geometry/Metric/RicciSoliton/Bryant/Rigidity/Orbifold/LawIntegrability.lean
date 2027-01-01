/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.FieldRestriction
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.SublevelVolume

/-! # Global and exterior weighted integrability of the same tensor

Law, Lemma 3.7, measures the corrected strain in the original volume. A continuous
global tensor has a finite weighted integral on the compact core. On the regular end
the comparison is exact by measure transport and the two-slot metric isometry. -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open scoped Topology Manifold ContDiff
namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [T2Space X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}
  {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N]
  [T3Space N] [SigmaCompactSpace N] (E : SmoothExterior g f N)
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The weighted estimate for an intrinsic two-tensor can equivalently be verified
on its specified smooth exterior representative. -/
theorem SmoothExterior.weighted_tensor_integrable_iff (hs : SolitonEquations g f)
    (hproper : IsProperMap (f : X → ℝ))
    (S : TensorField A) (U : E.TensorRepresentative S) :
    Integrable (fun x : X => Real.exp (f x) * S.normSq g x) g.volume ↔
      Integrable (fun y : N => Real.exp (E.potential y) * normSq0S E.metric y 2 (U.field y))
        (riemannianVolumeMeasure model N E.metric) := by
  let F (x : X) := Real.exp (f x) * S.normSq g x
  have hc : Continuous F := f.continuous.rexp.mul (S.normSq g).continuous
  let _ : IsLocallyFiniteMeasure g.volume := g.hasVolume_volume.locallyFinite
  have hcomp : IsCompact E.project.targetᶜ := by
    convert hs.compact_sublevels hproper E.threshold using 1
    ext x
    simp [E.target_eq]
  have hcore : IntegrableOn F E.project.targetᶜ g.volume :=
    hc.continuousOn.integrableOn_compact hcomp
  have hrest : IntegrableOn F E.project.target g.volume ↔ Integrable (F ∘ E.project)
      (riemannianVolumeMeasure model N E.metric) := by
    rw [IntegrableOn, ← E.map_volume g.hasVolume_volume,
      (E.project.isOpenEmbedding E.full_source).measurableEmbedding.integrable_map_iff]
  have hfield (y : N) : (F ∘ E.project) y =
      Real.exp (E.potential y) * normSq0S E.metric y 2 (U.field y) := by
    change Real.exp (f (E.project y)) * S.normSq g (E.project y) = _
    rw [E.potential_project, (U.trace_norm_project y).2]
  change Integrable F g.volume ↔ _
  rw [← funext hfield, ← hrest]
  refine ⟨fun h => h.integrableOn, fun h => ?_⟩
  simpa only [union_compl_self, integrableOn_univ] using h.union hcore

end BryantOrbifold
