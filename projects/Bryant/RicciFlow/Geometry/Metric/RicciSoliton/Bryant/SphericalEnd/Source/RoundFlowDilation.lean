/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundDilatedHeatLaw

/-! # Dilation on the slices of round metric flow presentations -/
noncomputable section
open Set Function MeasureTheory Manifold Bamler
open scoped Topology ENNReal NNReal ContDiff Manifold
namespace BryantBlueprint.SphericalEnd
universe u v
private abbrev PC := (𝓡 3).prod 𝓘(ℝ, ℝ)
private abbrev sm (φ : RoundCylinder → ℝ) := ContMDiff PC 𝓘(ℝ) ∞ φ
variable {F : MetricFlow.{u} (Iio (0 : ℝ))} {G : MetricFlow.{v} (Iio (0 : ℝ))}
  (e : SliceCoordinates RoundCylinder F) (e' : SliceCoordinates RoundCylinder G)
  {c : ℝ} (hc : 0 < c)

/-- Coordinates are evaluated in the actual flow slices at the two corresponding times. -/
def roundFlowDilation (t : Iio (0 : ℝ)) : F.Slice t ≃ₜ G.Slice (dilatedRoundTime c hc t) :=
  (e t).symm.trans ((roundAxisDilation c hc).toHomeomorph.trans (e' (dilatedRoundTime c hc t)))

variable {e e'} (h : IsGeometricPresentation e cylinderSliceEDist sm cylinderHeatOperator)
  (h' : IsGeometricPresentation e' cylinderSliceEDist sm cylinderHeatOperator)
include h h'

theorem roundFlowDilation_edist (t : Iio (0 : ℝ)) (x y : F.Slice t) :
    edist (roundFlowDilation e e' hc t x) (roundFlowDilation e e' hc t y) =
      ENNReal.ofReal c * edist x y := by
  obtain ⟨z,rfl⟩ := (e t).surjective x
  obtain ⟨w,rfl⟩ := (e t).surjective y
  simp only [roundFlowDilation,Homeomorph.trans_apply,Homeomorph.symm_apply_apply,h.distance,
    h'.distance]
  exact roundAxisDilation_edist hc t z w

omit h h' in
private theorem map_coordinates_probability {K : MetricFlow.{u} (Iio (0 : ℝ))}
    (k : SliceCoordinates RoundCylinder K) {s t : Iio (0 : ℝ)} (hst : s ≤ t) (x : RoundCylinder) :
    (transitionProbabilityIn k s t hst x).toMeasure.map (k s) = K.kernel s t hst (k t x) := by
  exact MeasurableEquiv.map_map_symm (k s).toMeasurableEquiv

theorem roundFlowDilation_kernel {s t : Iio (0 : ℝ)} (hst : s < t) (x : F.Slice t) :
    (F.kernel s t hst.le x).map (roundFlowDilation e e' hc s) =
      G.kernel (dilatedRoundTime c hc s) (dilatedRoundTime c hc t)
        (mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ t from hst.le) (sq_nonneg c))
        (roundFlowDilation e e' hc t x) := by
  obtain ⟨z,rfl⟩ := (e t).surjective x
  let ψ := roundAxisDilation c hc
  let s' := dilatedRoundTime c hc s
  let t' := dilatedRoundTime c hc t
  have hst' : s' ≤ t' := mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ t from hst.le) (sq_nonneg c)
  have htime : roundFlowDilation e e' hc t (e t z) = e' t' (ψ z) := by
    simp [roundFlowDilation,ψ,t']
  rw [htime,← map_coordinates_probability e hst.le z,
    ← map_coordinates_probability e' hst' (ψ z)]
  have hscomp : roundFlowDilation e e' hc s ∘ e s = e' s' ∘ ψ := by
    ext y
    simp [roundFlowDilation,s',ψ]
  rw [Measure.map_map (roundFlowDilation e e' hc s).continuous.measurable
    (e s).continuous.measurable,
    hscomp,← Measure.map_map (e' s').continuous.measurable ψ.continuous.measurable]
  apply congrArg (Measure.map (e' s'))
  exact congrArg ProbabilityMeasure.toMeasure (round_transition_dilate h h' hc hst z)

omit h h' in
theorem roundFlowDilation_probability (μ : F.ConjugateHeatFlow) (ν : G.ConjugateHeatFlow)
    (hμ : ∀ t : Iio (0 : ℝ), (cylinderConjugate t).map (e t) = (μ.probability t).toMeasure)
    (hν : ∀ t : Iio (0 : ℝ), (cylinderConjugate t).map (e' t) = (ν.probability t).toMeasure)
    (t : Iio (0 : ℝ)) :
    (μ.probability t).toMeasure.map (roundFlowDilation e e' hc t) =
      (ν.probability (dilatedRoundTime c hc t)).toMeasure := by
  let ψ := roundAxisDilation c hc
  let t' := dilatedRoundTime c hc t
  have hcomp : roundFlowDilation e e' hc t ∘ e t = e' t' ∘ ψ := by
    ext y
    simp [roundFlowDilation,t',ψ]
  rw [← hμ,Measure.map_map (roundFlowDilation e e' hc t).continuous.measurable
    (e t).continuous.measurable,hcomp,← Measure.map_map (e' t').continuous.measurable
    ψ.continuous.measurable,roundAxisDilation_conjugate,hν]

end BryantBlueprint.SphericalEnd
