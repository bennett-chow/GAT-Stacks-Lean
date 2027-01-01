/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.InteriorGaussianSplit
import RicciFlow.VolumeDichotomy.TangentGaussianHeat
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! # Extending the product transition law from dense sets of later poles

Both sides use the weak topology on probabilities on the very same
earlier slice. The real variance is twice elapsed time, including the
degenerate case of coincident times.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow
open scoped ENNReal NNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- The real heat measure depends continuously on its center with the exact
variance of the native Euclidean flow. -/
theorem continuous_tangentGaussianProbability_center {I : Set ℝ} (s t : I) (hst : s ≤ t) :
    Continuous (fun z : ℝ => tangentGaussianProbability z (2 * Real.toNNReal ((t:ℝ)-s))) := by
  let G := Bamler.euclideanFlow 1 I
  let e := tangentEuclideanLineIsometry
  have hc := (ProbabilityMeasure.continuous_map e.continuous).comp
    ((G.continuous_kernelProbability s t hst).comp e.symm.continuous)
  convert hc using 1
  funext z
  apply ProbabilityMeasure.toMeasure_injective
  symm
  change ((G.kernel s t hst) (e.symm z)).map e =
    gaussianReal z (2 * Real.toNNReal ((t:ℝ)-s))
  simpa only [e,LinearIsometryEquiv.apply_symm_apply] using
    euclideanFlow_line_kernel_map_eq_gaussianReal I s t hst (e.symm z)

variable {I : Set ℝ} (P F : MetricFlow.{u} I)
  (e : ∀ t : I, WithLp 2 (F.Slice t × ℝ) ≃ᵢ P.Slice t)

/-- The candidate product row is expressed back in the original slice,
allowing equality of the two measures to be tested at original poles. -/
def closedLineProductRow (s t : I) (hst : s ≤ t) (y : P.Slice t) : ProbabilityMeasure (P.Slice s) :=
  ProbabilityMeasure.map
    (tangentProductProbability (F.kernelProbability s t hst ((e t).symm y).fst)
      (tangentGaussianProbability ((e t).symm y).snd (2 * Real.toNNReal ((t:ℝ)-s)))) (e s)

theorem continuous_closedLineProductRow (s t : I) (hst : s ≤ t) :
    Continuous (closedLineProductRow P F e s t hst) := by
  let A := fun y : P.Slice t => F.kernelProbability s t hst ((e t).symm y).fst
  let B := fun y : P.Slice t => tangentGaussianProbability ((e t).symm y).snd
    (2 * Real.toNNReal ((t:ℝ)-s))
  have ha : Continuous A :=
    (F.continuous_kernelProbability s t hst).comp
      ((WithLp.continuous_fst ..).comp (e t).symm.continuous)
  have hb : Continuous B := (continuous_tangentGaussianProbability_center s t hst).comp
    ((WithLp.continuous_snd ..).comp (e t).symm.continuous)
  exact (ProbabilityMeasure.continuous_map (e s).continuous).comp
    ((ProbabilityMeasure.continuous_map (WithLp.prod_continuous_toLp 2 (F.Slice s) ℝ)).comp
      (ProbabilityMeasure.continuous_prod.comp (ha.prodMk hb)))

/-- The original flow's equal-time kernel and both product factors are
Dirac rows at precisely the given pole. -/
theorem closedLineProductRow_refl (t : I) (y : P.Slice t) :
    closedLineProductRow P F e t t le_rfl y = P.kernelProbability t t le_rfl y := by
  apply ProbabilityMeasure.toMeasure_injective
  let v := (e t).symm y
  change (((F.kernel t t le_rfl v.fst).prod
    (gaussianReal v.snd (2 * Real.toNNReal ((t:ℝ)-t)))).map (WithLp.toLp 2)).map (e t) =
    P.kernel t t le_rfl y
  rw [F.kernel_refl,P.kernel_refl]
  simp only [Kernel.id_apply,sub_self,Real.toNNReal_zero,mul_zero,gaussianReal_zero_var,
    Measure.dirac_prod_dirac,Measure.map_dirac' (WithLp.measurable_toLp 2 _),
    Measure.map_dirac' (e t).continuous.measurable]
  exact congrArg Measure.dirac ((e t).apply_symm_apply y)

/-- For every fixed pair of strict times, it suffices to identify rows at
a dense set of later poles. The conclusion includes coincident times. -/
theorem closedLineProductRow_eq_of_dense
    (A : ∀ t, Set (P.Slice t)) (hA : ∀ t, Dense (A t))
    (hrows : ∀ s t (hst : s < t), ∀ y ∈ A t,
      closedLineProductRow P F e s t hst.le y = P.kernelProbability s t hst.le y) :
    ∀ s t (hst : s ≤ t) (y : P.Slice t),
      closedLineProductRow P F e s t hst y = P.kernelProbability s t hst y := by
  intro s t hst y
  rcases hst.lt_or_eq with h|rfl
  · exact congrFun (Continuous.ext_on (hA t) (continuous_closedLineProductRow P F e s t h.le)
      (P.continuous_kernelProbability s t h.le) (fun _ hy => hrows s t h _ hy)) y
  · exact closedLineProductRow_refl P F e _ y

/-- The full metric-flow splitting consumed in Appendix B, with only
strict-time transition identities on the indicated dense sets. -/
def interiorGaussianSplit_of_dense_rows
    {h : ℝ} (P F : MetricFlow.{u} (Iio h))
    (e : ∀ t, WithLp 2 (F.Slice t × ℝ) ≃ᵢ P.Slice t)
    (A : ∀ t, Set (P.Slice t)) (hA : ∀ t, Dense (A t))
    (hrows : ∀ s t (hst : s < t), ∀ y ∈ A t,
      closedLineProductRow P F e s t hst.le y = P.kernelProbability s t hst.le y) :
    InteriorGaussianSplit P where
  factor := F
  identify := e
  kernel s t hst x z := by
    let v := WithLp.toLp 2 (x,z)
    have H := congrArg ProbabilityMeasure.toMeasure
      (closedLineProductRow_eq_of_dense P F e A hA hrows s t hst (e t v))
    simpa only [closedLineProductRow,ProbabilityMeasure.toMeasure_map,
      IsometryEquiv.symm_apply_apply,v,WithLp.toLp_fst,WithLp.toLp_snd,
      kernelProbability,Measure.coe_toProbabilityMeasure] using H

end RicciFlow.VolumeDichotomy
