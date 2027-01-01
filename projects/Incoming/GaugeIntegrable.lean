/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the affine reference gauge.
-/
import IncomingVolumeEquation
import DifferentialGeometry.Tensor.Exterior.Descent

/-! # Integrability for a change of initial background

The holomorphic parametrization is only required on the test domain.
Both products are supported on the compact support of the test.
-/

open Bundle Manifold ComplexManifold Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
open FCapacityPotentialRicciFlowProof

noncomputable section
namespace MMPCheck
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
private local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

omit [FiniteDimensional ℂ E] in
private theorem current_continuous_at (A : DifferentialForm II V 2)
    (ψ : E → V) {z : E} (hψ : ContMDiffAt IC IC ∞ ψ z) (v w : E) :
    ContinuousAt (currentComponent A ψ v w) z := by
  have hr : ContMDiffAt II II ∞ ψ z := by
    rw [contMDiffAt_iff] at hψ ⊢
    refine ⟨hψ.1, ?_⟩
    simpa only [mfld_simps] using hψ.2.restrict_scalars ℝ
  have hc := hr.alternating_pullback (α := fun y => A y) (A.contMDiff (ψ z))
  rw [contMDiffAt_section] at hc
  have he := (ContinuousAlternatingMap.apply ℝ E ℝ ![v, w]).continuous.continuousAt.comp
    hc.continuousAt
  refine he.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp only [Function.comp_apply, continuousAlternatingMap_trivializationAt_apply,
    TangentBundle.symmL_model_space, ContinuousAlternatingMap.apply_apply]
  change currentComponent A ψ v w y = A (ψ y) (fun i => mfderiv II II ψ y (![v, w] i))
  unfold currentComponent
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Pair the background form with a compactly supported coefficient test. -/
theorem gauge_form_integrable (A : DifferentialForm II V 2) (D : Set E) (ψ : E → V)
    (_ho : IsOpen D)
    (hψ : ∀ z ∈ D, ContMDiffAt IC IC ∞ ψ z ∧ Function.Injective (mfderiv II II ψ z))
    (v w : E) (η : E → ℝ) (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η)
    (hs : tsupport η ⊆ D) :
    Integrable (fun z => currentComponent A ψ v w z * η z) modelHaar := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport η) ?_).mp
  · have hc : ContinuousOn (currentComponent A ψ v w) (tsupport η) :=
      fun z hz => (current_continuous_at A ψ (hψ z (hs hz)).1 v w).continuousWithinAt
    exact (hc.mul hη.continuous.continuousOn).integrableOn_compact hk
  intro z hz
  exact subset_tsupport η (right_ne_zero_of_mul hz)

omit [IsManifold 𝓘(ℂ, E) ∞ V] in
/-- A bounded upper semicontinuous initial representative can be paired
with the two derivatives of the test in any ordered pair of slots. -/
theorem gauge_pair_integrable (u : V → ℝ) (hu : UpperSemicontinuous u)
    (hub : ∃ L : ℝ, ∀ x, |u x| ≤ L) (D : Set E) (ψ : E → V) (_ho : IsOpen D)
    (hψ : ∀ z ∈ D, ContMDiffAt IC IC ∞ ψ z ∧ Function.Injective (mfderiv II II ψ z))
    (v w : E) (η : E → ℝ) (hη : ContDiff ℝ ∞ η) (hk : HasCompactSupport η)
    (hs : tsupport η ⊆ D) :
    Integrable (fun z => u (ψ z) * modelDdc η z v w) modelHaar := by
  obtain ⟨L, hL⟩ := hub
  have hk' : IsCompact (tsupport η) := hk
  have hc : ContinuousOn ψ (tsupport η) :=
    fun z hz => (hψ z (hs hz)).1.continuousAt.continuousWithinAt
  let μ : Measure E := modelHaar
  have hu' : AEStronglyMeasurable (u ∘ ψ) (μ.restrict (tsupport η)) :=
    (hu.measurable.comp_aemeasurable (hc.aemeasurable hk'.measurableSet)).aestronglyMeasurable
  have : IsFiniteMeasure (μ.restrict (tsupport η)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hk'.measure_lt_top⟩
  have hi : Integrable (u ∘ ψ) (μ.restrict (tsupport η)) := by
    apply (integrable_const L).mono' hu'
    exact ae_of_all _ fun z => by simpa only [Function.comp_apply, Real.norm_eq_abs] using hL (ψ z)
  have hd : Continuous (fun z => modelDdc η z v w) := by
    have hf : (fun z => modelDdc η z v w) = fun z => currentTranspose v w η z / 2 := by
      funext z
      rw [current_transpose_ddc hη]
      ring
    rw [hf]
    exact (current_transpose_smooth hη v w).continuous.div_const _
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport η) ?_).mp
  · obtain ⟨B, hB⟩ := hk'.bddAbove_image hd.norm.continuousOn
    exact hi.mul_bdd hd.aestronglyMeasurable (c := B)
      ((ae_restrict_mem hk'.measurableSet).mono (fun z hz => hB ⟨z, hz, rfl⟩))
  intro z hz
  by_contra hn
  have h := current_transpose_ddc hη v w z
  rw [current_transpose_zero_off v w hn] at h
  exact hz (show u (ψ z) * modelDdc η z v w = 0 by
    rw [show modelDdc η z v w = 0 by linarith, mul_zero])

end MMPCheck
end
