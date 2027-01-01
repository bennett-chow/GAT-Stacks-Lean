/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentProductWasserstein
import RicciFlow.MeasureTheory.GromovWassersteinOne.Separation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Full support and uniqueness for a retained Gaussian line in a static
Gromov--W₁ limit. Positive elapsed time is essential for full support.
The variance `2τ` agrees with the Euclidean heat equation convention in
Bamler's arXiv:2008.09298v2 Example 3.48 (`Ex_Rn_Gaussian`). -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology
namespace RicciFlow.VolumeDichotomy

/-- The actual real Gaussian probability with the prescribed mean and variance. -/
def tangentGaussianProbability (m : ℝ) (v : ℝ≥0) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal m v, inferInstance⟩

/-- A line heat measure at elapsed time τ has variance 2τ. -/
def tangentLineGaussian (τ : ℝ≥0) : ProbabilityMeasure ℝ :=
  tangentGaussianProbability 0 (2 * τ)

/-- Every finite Gaussian moment exists, including degenerate variance zero. -/
theorem tangentGaussianProbability_memLp_id (m : ℝ) (v : ℝ≥0)
    (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp id p (tangentGaussianProbability m v : Measure ℝ) :=
  memLp_id_gaussianReal' p hp

/-- In particular, the Gaussian factor has a finite first moment. -/
theorem tangentGaussianProbability_integrable_id (m : ℝ) (v : ℝ≥0) :
    Integrable id (tangentGaussianProbability m v : Measure ℝ) :=
  memLp_one_iff_integrable.mp (tangentGaussianProbability_memLp_id m v 1 (by norm_num))

/-- Nondegenerate real Gaussians have full support in the actual metric line. -/
theorem tangentGaussianProbability_isOpenPosMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (tangentGaussianProbability m v : Measure ℝ).IsOpenPosMeasure :=
  (gaussianReal_absolutelyContinuous' m hv).isOpenPosMeasure

/-- Full support of the Gaussian heat line requires strictly positive time. -/
theorem tangentLineGaussian_isOpenPosMeasure {τ : ℝ≥0} (hτ : 0 < τ) :
    (tangentLineGaussian τ : Measure ℝ).IsOpenPosMeasure :=
  tangentGaussianProbability_isOpenPosMeasure 0
    (mul_ne_zero (by norm_num : (2 : ℝ≥0) ≠ 0) hτ.ne')

/-- Full support is retained under the genuine L² probability product. -/
theorem tangentProductProbability_isOpenPosMeasure
    {X Z : Type*} [MetricSpace X] [MetricSpace Z]
    [MeasurableSpace X] [MeasurableSpace Z] [BorelSpace X] [BorelSpace Z]
    [SecondCountableTopology X] [SecondCountableTopology Z]
    (μ : ProbabilityMeasure X) (η : ProbabilityMeasure Z)
    [(μ : Measure X).IsOpenPosMeasure] [(η : Measure Z).IsOpenPosMeasure] :
    (tangentProductProbability μ η : Measure (WithLp 2 (X × Z))).IsOpenPosMeasure := by
  change (((μ : Measure X).prod (η : Measure Z)).map (WithLp.toLp 2)).IsOpenPosMeasure
  exact (WithLp.prod_continuous_toLp 2 X Z).isOpenPosMeasure_map
    (WithLp.equiv 2 (X × Z)).symm.surjective

universe u v

/-- Native Gromov--W₁ limits of one varying-space sequence have zero mutual
Gromov--W₁ distance. Full-support separation is a subsequent step. -/
theorem gromovWassersteinOne_eq_zero_of_common_limit
    {X : ℕ → Type u} [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, BorelSpace (X n)]
    {Y Z : Type u} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : ∀ n, ProbabilityMeasure (X n)) (ν : ProbabilityMeasure Y) (ξ : ProbabilityMeasure Z)
    (hν : Tendsto (fun n => ProbabilityMeasure.gromovWassersteinOne (μ n) ν) atTop (𝓝 0))
    (hξ : Tendsto (fun n => ProbabilityMeasure.gromovWassersteinOne (μ n) ξ) atTop (𝓝 0)) :
    ProbabilityMeasure.gromovWassersteinOne ν ξ = 0 := by
  have hle (n : ℕ) : ProbabilityMeasure.gromovWassersteinOne ν ξ ≤
      ProbabilityMeasure.gromovWassersteinOne (μ n) ν +
        ProbabilityMeasure.gromovWassersteinOne (μ n) ξ := by
    simpa only [ProbabilityMeasure.gromovWassersteinOne_comm ν (μ n)] using
      ProbabilityMeasure.gromovWassersteinOne_triangle ν (μ n) ξ
  have hz : ProbabilityMeasure.gromovWassersteinOne ν ξ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      (show Tendsto (fun n => ProbabilityMeasure.gromovWassersteinOne (μ n) ν +
        ProbabilityMeasure.gromovWassersteinOne (μ n) ξ) atTop (𝓝 0) from
          by simpa only [zero_add] using hν.add hξ) (Eventually.of_forall hle)
  exact le_antisymm hz bot_le

/-- A second full-support limit of the tensor sequence is genuinely isometric
to the retained product. This uses the primary native separation theorem. -/
theorem exists_tangentProduct_isometryEquiv_of_common_limit
    {X : ℕ → Type u} [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, BorelSpace (X n)]
    {Y : Type u} [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {Z : Type v} [MetricSpace Z] [CompleteSpace Z] [SeparableSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {T : Type (max u v)} [MetricSpace T] [CompleteSpace T] [SeparableSpace T]
    [MeasurableSpace T] [BorelSpace T]
    (μ : ∀ n, ProbabilityMeasure (X n)) (ν : ProbabilityMeasure Y) (η : ProbabilityMeasure Z)
    (ξ : ProbabilityMeasure T)
    [(ν : Measure Y).IsOpenPosMeasure] [(η : Measure Z).IsOpenPosMeasure]
    [(ξ : Measure T).IsOpenPosMeasure]
    (hν : Tendsto (fun n => ProbabilityMeasure.gromovWassersteinOne (μ n) ν) atTop (𝓝 0))
    (hξ : Tendsto (fun n => ProbabilityMeasure.gromovWassersteinOne
      (tangentProductProbability (μ n) η) ξ) atTop (𝓝 0)) :
    ∃ e : WithLp 2 (Y × Z) ≃ᵢ T,
      ProbabilityMeasure.map (tangentProductProbability ν η) e = ξ := by
  let _ : (tangentProductProbability ν η : Measure (WithLp 2 (Y × Z))).IsOpenPosMeasure :=
    tangentProductProbability_isOpenPosMeasure ν η
  have hz := gromovWassersteinOne_eq_zero_of_common_limit
    (fun n => tangentProductProbability (μ n) η) (tangentProductProbability ν η) ξ
    (tendsto_gromovWassersteinOne_tangentProduct μ ν η hν) hξ
  exact (ProbabilityMeasure.gromovWassersteinOne_eq_zero_iff_isometryEquiv
    (tangentProductProbability ν η) ξ).mp hz

end RicciFlow.VolumeDichotomy
