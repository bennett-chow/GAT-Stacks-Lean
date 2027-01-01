/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryEuclideanHeatConstant
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashMassScaling
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # The same physical Gram normalizes probability and the terminal trace -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open scoped Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy.Closing

/-- A literal linear change of variables for the density. Its normalization
is the displayed Jacobian identity, not an assumed mass equality. -/
theorem linear_map_normalized_weighted_density
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [Measure.IsAddHaarMeasure μ] (L : V ≃L[ℝ] V) (J : ℝ)
    (hJac : J * |(L : V →L[ℝ] V).det| = 1) (g : V → ℝ) :
    (μ.withDensity (fun x => ENNReal.ofReal (g x * J))).map L.symm =
      μ.withDensity (fun x => ENNReal.ofReal (g (L x))) := by
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply L.symm.continuous.measurable hA,
    withDensity_apply _ (L.symm.continuous.measurable hA),
    withDensity_apply _ hA]
  have hset : L.symm ⁻¹' A = L '' A := by
    ext x
    constructor
    · intro hx
      exact ⟨L.symm x,hx,L.apply_symm_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      change L.symm (L y) ∈ A
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hy
  rw [hset]
  have hchange := lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hA
    (fun x _ => (L.toContinuousLinearMap.hasFDerivAt).hasFDerivWithinAt) L.injective.injOn
    (fun y => ENNReal.ofReal (g y * J))
  change (∫⁻ x in L '' A, ENNReal.ofReal (g x * J) ∂μ) =
    ∫⁻ x in A, ENNReal.ofReal |(L : V →L[ℝ] V).det| * ENNReal.ofReal (g (L x) * J) ∂μ
    at hchange
  rw [hchange]
  apply lintegral_congr_ae
  apply ae_of_all
  intro x
  change ENNReal.ofReal |(L : V →L[ℝ] V).det| * ENNReal.ofReal (g (L x) * J) =
    ENNReal.ofReal (g (L x))
  rw [← ENNReal.ofReal_mul (abs_nonneg (L : V →L[ℝ] V).det)]
  congr 1
  calc
    |(L : V →L[ℝ] V).det| * (g (L x) * J) = g (L x) * (J * |(L : V →L[ℝ] V).det|) := by ring
    _ = g (L x) := by rw [hJac,mul_one]

/-- Probability rows with the actual limiting physical density become
ordinary Euclidean probability rows under the same fixed positive-definite
square root used in the heat operator. Their terminal trace is preserved. -/
theorem constant_metric_exists_normalized_probability_rows
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℝ) (hG : G.PosDef)
    (u : ℝ → EuclideanSpace ℝ ι → ℝ)
    (ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ ι))
    (hdensity : ∀ σ : ℝ, 0 < σ → (ν σ : Measure (EuclideanSpace ℝ ι)) =
      volume.withDensity (fun x => ENNReal.ofReal (u σ x * Real.sqrt G.det)))
    (htrace : Tendsto ν (𝓝[>] (0 : ℝ))
      (𝓝 (⟨Measure.dirac (0 : EuclideanSpace ℝ ι),Measure.dirac.isProbabilityMeasure⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ ι)))) :
    let L := spdSqrtEquiv G⁻¹ hG.inv
    ∃ ξ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ ι),
      (∀ σ : ℝ, 0 < σ → (ξ σ : Measure (EuclideanSpace ℝ ι)) =
        volume.withDensity (fun x => ENNReal.ofReal (u σ (L x)))) ∧
      Tendsto ξ (𝓝[>] (0 : ℝ))
        (𝓝 (⟨Measure.dirac (0 : EuclideanSpace ℝ ι),Measure.dirac.isProbabilityMeasure⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ ι))) := by
  intro L
  let ξ := fun σ => (ν σ).map L.symm
  refine ⟨ξ,?_,?_⟩
  · intro σ hσ
    change (ν σ : Measure (EuclideanSpace ℝ ι)).map L.symm = _
    rw [hdensity σ hσ]
    apply linear_map_normalized_weighted_density
    exact constant_metric_density_mul_normalization_jacobian G hG
  · let δ : ProbabilityMeasure (EuclideanSpace ℝ ι) :=
      ⟨Measure.dirac 0,Measure.dirac.isProbabilityMeasure⟩
    have hδ : δ.map L.symm = δ := by
      apply Subtype.ext
      change (Measure.dirac (0 : EuclideanSpace ℝ ι)).map L.symm = Measure.dirac 0
      rw [Measure.map_dirac]
      simp only [map_zero]
    have ht :=
      (ProbabilityMeasure.continuous_map L.symm.continuous).continuousAt.tendsto.comp htrace
    change Tendsto ξ (𝓝[>] (0 : ℝ)) (𝓝 (δ.map L.symm)) at ht
    rw [hδ] at ht
    exact ht

end RicciFlow.VolumeDichotomy.Closing
