/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.Coverage.TranslatedSections
import RicciFlow.CheegerNaber2015.Slicing.CoverageConstants.FixedDirection
import RicciFlow.CheegerNaber2015.Slicing.CoverageConstants.SourceBall

/-! Fubini applied to the actual source-ball measure and Euclidean image. -/

noncomputable section

open Bundle Manifold Set Metric MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry

open Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Mass of missed values in the inner target ball follows from the
fixed-direction estimate. The source tuple is only measurable locally. -/
theorem IsComponentSplittingOnBall.inner_image_deficit_of_fixed_directions
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g) {k : ℕ}
    {u : Fin k → M → ℝ} {p : M} {δ θ C ρ τ a : ℝ} (hu : IsComponentSplittingOnBall g u p 2 δ)
    (hδ : δ ≤ 1) (hfix : HasFixedDirectionImageBound g p u θ δ C)
    (hτ : 0 < τ) (hτ1 : τ < 1) (hθ : 0 < θ) (ha1 : a ≤ 1)
    (hvis : ρ + slicingMapOscillationConstant k * τ ≤ a) (hspeed : τ + (1 + 2 * θ) * a < 1) :
    let f := euclideanTuple u
    let μ := riemannianVolumeMeasure I M g
    μ (riemannianBallOf g p τ) * volume (ball (f p) ρ \ f '' riemannianBallOf g p 1) ≤
      volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) *
        (ENNReal.ofReal (C * δ) * μ (riemannianBallOf g p 2)) := by
  intro f μ
  let A := riemannianBallOf g p τ
  let B := riemannianBallOf g p 1
  let S := ball (f p) ρ \ f '' B
  let V := ball (0 : EuclideanSpace ℝ (Fin k)) a
  let ν := μ.restrict A
  have hA : IsOpen A := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hA2 := riemannianBallOf_mono g p (hτ1.le.trans (by norm_num : (1 : ℝ) ≤ 2))
  have hmA : μ A ≠ ⊤ := ((measure_mono hA2).trans_lt hu.mass_ne_top.lt_top).ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hmA
  have hf : AEMeasurable f ν :=
    ((HorizontalLift.contMDiffOn_euclideanTuple hu.smooth).continuousOn.mono hA2).aemeasurable
      hA.measurableSet
  have hS : MeasurableSet S := isOpen_ball.measurableSet.diff hu.measurableSet_image_unitBall
  have hv : ∀ᵐ z ∂ν, (fun v => hf.mk f z + v) ⁻¹' S ⊆ V := by
    filter_upwards [ae_restrict_mem (μ := μ) hA.measurableSet, hf.ae_eq_mk] with z hz he
    intro v hv
    have h1 : ‖f z + v - f p‖ < ρ := by
      rw [he]
      exact mem_ball_iff_norm.mp hv.1
    have h2 := hu.norm_euclideanTuple_sub_center_le hg hδ hτ hτ1.le hz
    have htri := norm_sub_le (f z + v - f p) (f z - f p)
    have hev : (f z + v - f p) - (f z - f p) = v := by abel
    rw [hev] at htri
    apply mem_ball_zero_iff.mpr
    exact htri.trans_lt ((add_lt_add_of_lt_of_le h1 h2).trans_le hvis)
  have hmiss (v) (hv : v ∈ V) :
      ν ((fun z => hf.mk f z + v) ⁻¹' S) ≤ ENNReal.ofReal (C * δ) * μ (riemannianBallOf g p 2) := by
    have hs : ‖v‖ < a := mem_ball_zero_iff.mp hv
    have hh := hfix τ hτ hτ1 v (hs.le.trans ha1) ((add_le_add_right
      (mul_le_mul_of_nonneg_left hs.le (by linarith : 0 ≤ 1 + 2 * θ)) τ).trans_lt hspeed)
    have hcongr : ((fun z => hf.mk f z + v) ⁻¹' S) =ᵐ[ν] ((fun z => f z + v) ⁻¹' S) := by
      filter_upwards [hf.ae_eq_mk] with z hz
      simp only [mem_preimage, ← hz]
    rw [measure_congr hcongr, show ν = μ.restrict A from rfl,
      Measure.restrict_apply' hA.measurableSet]
    apply (measure_mono _).trans hh
    intro z hz
    exact ⟨hz.2, hz.1.2⟩
  have h := measure_mul_le_of_translated_sections ν volume hf.measurable_mk
    (show MeasurableSet V from isOpen_ball.measurableSet) hS hv hmiss
  rw [show ν univ = μ A from Measure.restrict_apply_univ A] at h
  exact h.trans (mul_le_mul' (measure_mono (ball_subset_ball ha1)) le_rfl)

end DifferentialGeometry
