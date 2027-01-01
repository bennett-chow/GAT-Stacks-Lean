/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompactAnchor
import OriginalBallExponentialSources
import DifferentialGeometry.Analysis.Integration.Measure.ChartIntegral

/-! # Transfer local anchor bounds to the normalized volume -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
variable [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

open Metric

/-- Bound the integral in the normalized physical reference
volume using local estimates against the unweighted model Haar. -/
def nativeReferenceAnchorContract (g : SmoothRiemannianMetric II M) : Prop :=
  let ν := riemannianVolumeMeasure II M g
  let μ := (ν univ)⁻¹ • ν
  ∀ P : (M → ℝ) → Prop,
    (∀ x : M, let c := chartAt E x
      ∃ r : ℝ, 0 < r ∧ closedBall (c x) r ⊆ c.target ∧
        ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, ∀ f : M → ℝ, P f → Continuous f → (∀ z, 0 ≤ f z) →
          (∃ p ∈ ball (c x) r, f (c.symm p) ≤ B) →
          (∫ p in ball (c x) r, f (c.symm p) ∂modelHaar) ≤ C) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → ℝ, P f → Continuous f → (∀ z, 0 ≤ f z) →
      (∃ y, f y = 0) → (∫ z, f z ∂μ) ≤ C

open IsManifold

omit [ConnectedSpace M] in
private theorem anchor_chart_estimate (g : SmoothRiemannianMetric II M) (x : M) (r : ℝ) :
    let c := chartAt E x
    let V := ball (c x) r
    let ν := riemannianVolumeMeasure II M g
    closedBall (c x) r ⊆ c.target →
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f : M → ℝ, Continuous f → (∀ z, 0 ≤ f z) →
      (∫ z in c.symm '' V, f z ∂ν) ≤ D * ∫ p in V, f (c.symm p) ∂modelHaar := by
  intro c V ν h
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let K := closedBall (c x) r
  let U := c.symm '' V
  have hv : V ⊆ c.target := ball_subset_closedBall.trans h
  have ho : IsOpen U := c.symm.isOpen_image_of_subset_source isOpen_ball hv
  have hk : IsCompact K := isCompact_closedBall _ _
  have hs := c.continuousOn_symm.mono h
  have ht : (extChartAt II x).target = c.target := by
    rw [extChartAt_target]
    ext y
    exact ⟨fun hy => hy.1, fun hy => ⟨hy, y, rfl⟩⟩
  let a := fun p => chartDensity g x (c.symm p)
  have ha : ContinuousOn a K := by
    have hh := (chartDensityOnE_contDiffOn g x).continuousOn
    rw [ht] at hh
    exact hh.mono h
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn ha
  refine ⟨|C|, abs_nonneg _, ?_⟩
  intro f hf hn
  have hK : IsCompact (c.symm '' K) := hk.image_of_continuousOn hs
  have hts : tsupport (U.indicator f) ⊆ c.source := by
    have hsup : Function.support (U.indicator f) ⊆ c.symm '' K := by
      intro z hz
      by_contra hbad
      exact hz (indicator_of_notMem (fun hu => hbad (image_mono ball_subset_closedBall hu)) f)
    refine (closure_minimal hsup hK.isClosed).trans ?_
    rintro _ ⟨p, hp, rfl⟩
    exact c.map_target (h hp)
  have heq : (∫ z in U, f z ∂ν) = ∫ p in V, a p * f (c.symm p) ∂modelHaar := by
    rw [← integral_indicator ho.measurableSet]
    unfold ν
    rw [integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset g x
      (HasCompactSupport.of_compactSpace _) hts
      (hf.measurable.indicator ho.measurableSet).aestronglyMeasurable, ht]
    have hcut : (∫ p in c.target, V.indicator (fun p => a p * f (c.symm p)) p ∂modelHaar) =
        ∫ p in V, a p * f (c.symm p) ∂modelHaar := by
      rw [setIntegral_indicator measurableSet_ball, inter_eq_self_of_subset_right hv]
    refine Eq.trans (setIntegral_congr_fun c.open_target.measurableSet ?_) hcut
    intro p hp
    change a p * U.indicator f (c.symm p) = _
    by_cases hy : p ∈ V
    · rw [indicator_of_mem (show c.symm p ∈ U from ⟨p, hy, rfl⟩), indicator_of_mem hy]
    have hnot : c.symm p ∉ U := by
      rintro ⟨q, hq, he⟩
      exact hy ((c.symm.injOn (hv hq) hp he) ▸ hq)
    rw [indicator_of_notMem hnot, indicator_of_notMem hy, mul_zero]
  rw [heq, ← integral_const_mul]
  have hc := hf.comp_continuousOn hs
  refine setIntegral_mono_on
    (((ha.mul hc).integrableOn_compact hk).mono_set ball_subset_closedBall)
    (((continuousOn_const.mul hc).integrableOn_compact hk).mono_set ball_subset_closedBall)
    measurableSet_ball ?_
  intro p hp
  exact mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans ((hC p (ball_subset_closedBall hp)).trans (le_abs_self C))) (hn _)

/-- Propagate in the actual volume and divide once by its total
mass after the bound is uniform in the choice of the zero. -/
theorem native_reference_anchor (g : SmoothRiemannianMetric II M) :
    nativeReferenceAnchorContract g := by
  unfold nativeReferenceAnchorContract
  intro ν μ P hall
  let : IsFiniteMeasure ν := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : ν.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  suffices hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → ℝ, P f → Continuous f → (∀ z, 0 ≤ f z) →
      (∃ y, f y = 0) → (∫ z, f z ∂ν) ≤ C by
    obtain ⟨C, hc, hC⟩ := hb
    refine ⟨((ν univ)⁻¹).toReal * C, by positivity, ?_⟩
    intro f hp hf hn hz
    unfold μ
    rw [integral_smul_measure, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hC f hp hf hn hz) ENNReal.toReal_nonneg
  apply native_compact_anchor ν P
  intro x
  let c := chartAt E x
  obtain ⟨r, hr, ht, h⟩ := hall x
  let V := ball (c x) r
  have hv : V ⊆ c.target := ball_subset_closedBall.trans ht
  obtain ⟨D, hd, hD⟩ := anchor_chart_estimate g x r ht
  refine ⟨c.symm '' V, c.symm.isOpen_image_of_subset_source isOpen_ball hv,
    ⟨c x, mem_ball_self hr, c.left_inv (mem_chart_source E x)⟩, ?_⟩
  intro B hB
  obtain ⟨C, hC⟩ := h B hB
  refine ⟨D * C, ?_⟩
  rintro f hp hf hn ⟨_, ⟨p, hy, rfl⟩, hfy⟩
  exact (hD f hf hn).trans (mul_le_mul_of_nonneg_left (hC f hp hf hn ⟨p, hy, hfy⟩) hd)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_reference_anchor))

end DifferentialGeometry.PDE.RicciFlow
end
