/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticPhysicalDomination
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.TestConvergence

/-! # One-point Harnack on smooth heat-evolved data implies row domination

Pass from smooth nonnegative compact tests to measure domination using
smooth Urysohn cutoffs, inner approximation of open sets by compact sets,
and outer regularity. This approach uses only the forward heat semigroup.
-/
open Set MeasureTheory Function Real Bamler MetricFlow
open scoped ENNReal NNReal Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [LocallyCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

/-- Smooth compact positive test inequalities characterize domination of
the actual finite Borel measures on a sigma-compact manifold. -/
theorem measure_le_smul_of_contMDiff_tests
    (μ ν : Measure M) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (C : ℝ≥0)
    (h : ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      (∫ x, φ x ∂μ) ≤ (C : ℝ) * ∫ x, φ x ∂ν) : μ ≤ C • ν := by
  have hopen (U : Set M) (hU : IsOpen U) : μ U ≤ (C • ν) U := by
    apply le_of_forall_lt
    intro b hb
    obtain ⟨K, hKU, hK, hbK⟩ := hU.exists_lt_isCompact hb
    obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
    obtain ⟨φ, hzero, hone, hφ⟩ :=
      exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) I isOpen_interior.isClosed_compl
        hK.isClosed (disjoint_left.mpr fun x hx hxK => hx (hKL hxK))
    have hsup : HasCompactSupport (φ : M → ℝ) := HasCompactSupport.intro' hL hL.isClosed
      fun x hx => hzero (fun hxi => hx (interior_subset hxi))
    have hlow : μ K ≤ ENNReal.ofReal (∫ x, φ x ∂μ) :=
      (φ.contMDiff.continuous.integrable_of_hasCompactSupport hsup).measure_le_integral
        (Filter.Eventually.of_forall fun x => (hφ x).1) (fun x hx => (hone hx).ge)
    have hhigh : ENNReal.ofReal (∫ x, φ x ∂ν) ≤ ν U := integral_le_measure
      (fun x _ => (hφ x).2) (fun x hx => (hzero (fun hi => hx (hLU (interior_subset hi)))).le)
    apply hbK.trans_le (hlow.trans _)
    apply (ENNReal.ofReal_le_ofReal (h φ φ.contMDiff hsup (fun x => (hφ x).1))).trans
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, Measure.smul_apply]
    exact mul_le_mul_of_nonneg_left hhigh zero_le
  intro S
  rw [S.measure_eq_iInf_isOpen (C • ν)]
  exact le_iInf fun U => le_iInf fun hSU => le_iInf fun hU => (measure_mono hSU).trans (hopen U hU)

variable {F : MetricFlow.{u} (Iio (0 : ℝ))} (e : SliceCoordinates M F)
  (t : Iio (0 : ℝ)) (p : M)

/-- A test-function Harnack comparison may use a smooth translation of
the early datum. The testing class need not contain indicators of balls. -/
theorem physicalHeatDepthDomination_of_smooth_test_harnack
    (hh : ∀ a b : Iio (t : ℝ), b ≤ a → ∃ T : M ≃ᵢ M,
      ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
        (∫ x, φ (T x) ∂(backwardProbabilityIn e t p a).toMeasure) ≤
          (((t : ℝ) - b) / ((t : ℝ) - a)) ^ 2 *
          ∫ x, φ x ∂(backwardProbabilityIn e t p b).toMeasure) :
    HasPhysicalHeatDepthDomination e t p := by
  intro a b hba
  obtain ⟨T,hT⟩ := hh a b hba
  refine ⟨T, ?_⟩
  let C : ℝ≥0 := ⟨(((t : ℝ) - b) / ((t : ℝ) - a)) ^ 2, sq_nonneg _⟩
  have H := measure_le_smul_of_contMDiff_tests (I := I)
    ((backwardProbabilityIn e t p a).toMeasure.map T)
    (backwardProbabilityIn e t p b).toMeasure C (fun φ hφ hs hn => by
      rw [integral_map T.continuous.measurable.aemeasurable
        hφ.continuous.stronglyMeasurable.aestronglyMeasurable]
      exact hT φ hφ hs hn)
  change _ ≤ ENNReal.ofReal (C : ℝ) • _
  rw [ENNReal.ofReal_coe_nnreal]
  intro S
  exact H S

end
end BryantBlueprint.SphericalEnd
