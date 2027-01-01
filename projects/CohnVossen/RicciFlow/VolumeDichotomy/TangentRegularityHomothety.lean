/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentMetricRegularity
import RicciFlow.Bamler.MetricFlow.Soliton
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

/-! Intrinsic metric regularity is invariant under genuine homotheties.
The actual native metric-soliton model then propagates slice regularity;
no additional homothetic-slice conclusion is assumed. -/
noncomputable section
open Set Filter Metric DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- A genuine metric dilation transports a local Riemannian model, by scaling
its actual smooth Riemannian metric by the square of the distance ratio. -/
theorem IsMetricRegularPoint.map_dilation
    {X Y : Type u} [MetricSpace X] [MetricSpace Y] {n : ℕ} {x : X}
    (hx : IsMetricRegularPoint n x) (e : X ≃ᵈ Y) : IsMetricRegularPoint n (e x) := by
  obtain ⟨P,φ,hφ,hp,hlocal⟩ := hx
  let a : ℝ≥0 := Dilation.ratio e
  have ha : 0 < (a : ℝ) := NNReal.coe_pos.mpr (Dilation.ratio_pos e)
  let P' : PointedRiemannianManifold.{u,0,0} 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) :=
    {P with metric := scaleMetric ((a : ℝ) ^ 2) (sq_pos_of_pos ha) P.metric}
  refine ⟨P',e ∘ φ,e.toHomeomorph.isOpenEmbedding.comp hφ,congrArg e hp,?_⟩
  intro p
  obtain ⟨U,hU,h⟩ := hlocal p
  refine ⟨U,hU,fun b hb c hc => ?_⟩
  change edist (e (φ b)) (e (φ c)) =
    riemannianEDistOf (scaleMetric ((a : ℝ) ^ 2) (sq_pos_of_pos ha) P.metric) b c
  rw [Dilation.edist_eq, h b hb c hc, DifferentialGeometry.edistOf_scale]
  have hsqrt : Real.sqrt ((a : ℝ) ^ 2) = (a : ℝ) := Real.sqrt_sq ha.le
  have hcoef : ENNReal.ofReal (Real.sqrt ((a : ℝ) ^ 2)) = (a : ℝ≥0∞) := by
    rw [hsqrt]
    exact ENNReal.ofReal_coe_nnreal
  exact congrArg (fun r : ℝ≥0∞ => r * riemannianEDistOf P.metric b c) hcoef.symm

/-- Intrinsic metric regularity is a homothety invariant. -/
theorem metricRegularPoint_dilation_iff
    {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    (n : ℕ) (e : X ≃ᵈ Y) (x : X) :
    IsMetricRegularPoint n (e x) ↔ IsMetricRegularPoint n x :=
  ⟨fun h => by simpa using h.map_dilation e.symm, fun h => h.map_dilation e⟩

/-- The primary native metric-soliton model transports regularity from one
actual slice to every actual slice, using its genuine rescaled model maps. -/
theorem metricSoliton_metricRegular_all_slices
    {I : Set ℝ} {F : Bamler.MetricFlow.{u} I} {μ : F.ConjugateHeatFlow}
    (hsol : Bamler.MetricFlow.IsMetricSoliton F μ) (n : ℕ) (s : I)
    (hs : ∀ x : F.Slice s, IsMetricRegularPoint n x) :
    ∀ t : I, ∀ y : F.Slice t, IsMetricRegularPoint n y := by
  obtain ⟨hI,X,hX,hXm,hXb,⟨S⟩⟩ := hsol
  let _ : MetricSpace X := hX
  let _ : MeasurableSpace X := hXm
  let _ : BorelSpace X := hXb
  intro t y
  let _ : NeZero (Bamler.MetricFlow.solitonScale s) :=
    ⟨(Bamler.MetricFlow.solitonScale_pos (hI.neg s.2)).ne'⟩
  let _ : NeZero (Bamler.MetricFlow.solitonScale t) :=
    ⟨(Bamler.MetricFlow.solitonScale_pos (hI.neg t.2)).ne'⟩
  let e : F.Slice s ≃ᵈ F.Slice t :=
    (S.slice s).toDilationEquiv |>.trans
      (ScaledMetric.dilationEquiv (Bamler.MetricFlow.solitonScale s) X).symm |>.trans
      (ScaledMetric.dilationEquiv (Bamler.MetricFlow.solitonScale t) X) |>.trans
      (S.slice t).symm.toDilationEquiv
  simpa only [DilationEquiv.apply_symm_apply] using (hs (e.symm y)).map_dilation e

end RicciFlow.VolumeDichotomy
