/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable Helper2, Claude-assisted)
-/
/-
Unit P1 (the related development); elaborated in the final whole-chain run. No `sorry`, `admit`, `axiom`,
`native_decide` or placeholder proof.

NEW lemma: a top form whose value on a fixed real basis is pointwise nonnegative has
nonnegative `ComplexManifold.topIntegral`. Route: holomorphic chart coefficients are the value
on the basis times the (positive) Jacobian determinant of a holomorphic coordinate change,
and the partition functions are nonnegative. No orientation hypothesis on the basis and no
O3 is needed.
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.PositiveCone

/-!
# Nonnegativity of oriented top integrals (Helper2 P1, fresh proof copy)

P014 repairs: module docstring; `private` borel instances; no local `LocallyCompactSpace` instance
(as A03); `omit` on the one theorem with unused section variables.
-/

noncomputable section

open Set Filter MeasureTheory Bundle IsManifold ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

namespace ComplexManifold.PotentialCurrent.PositiveIntegral

open DifferentialGeometry
open DifferentialGeometry.DifferentialForm (chartTopCoefficient chartTopIntegral wedge)

universe uE uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [SecondCountableTopology M]

attribute [local instance] ComplexManifold.realIsManifold

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SecondCountableTopology M] in
/-- In the chart at `x`, at the image of `x`, the coefficient is the value on the basis. -/
theorem chartTopCoefficient_chartAt_self {N : ℕ} (b : Module.Basis (Fin N) ℝ E)
    (τ : DifferentialForm 𝓘(ℝ, E) M N) (x : M) :
    chartTopCoefficient (chartAt E x) b τ (chartAt E x x) =
      τ x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) := by
  have hci : (extChartAt 𝓘(ℝ, E) x) x ∈ interior (extChartAt 𝓘(ℝ, E) x).target :=
    (ModelWithCorners.isInteriorPoint_iff (I := 𝓘(ℝ, E))).1 BoundarylessManifold.isInteriorPoint
  have hS : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm
      ((extChartAt 𝓘(ℝ, E) x) x) : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
    rw [← mfderivWithin_of_mem_nhds (mem_of_superset (mem_interior_iff_mem_nhds.mp hci)
      (extChartAt_target_subset_range x))]
    exact mfderivWithin_range_extChartAt_symm
  have hfun : (⇑(extChartAt 𝓘(ℝ, E) x).symm : E → M) = ⇑(chartAt E x).symm := by
    rw [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id]
  have hpt : (extChartAt 𝓘(ℝ, E) x) x = chartAt E x x := by
    rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  rw [hfun, hpt] at hS
  have hcx : (chartAt E x).symm (chartAt E x x) = x :=
    (chartAt E x).left_inv (mem_chart_source E x)
  let G : M → (E [⋀^Fin N]→L[ℝ] ℝ) := fun p => τ p
  have hG : G ((chartAt E x).symm (chartAt E x x)) = G x := congrArg G hcx
  change G ((chartAt E x).symm (chartAt E x x))
      (fun i => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm (chartAt E x x) : E →L[ℝ] E)
        (b i)) = G x (fun i => b i)
  rw [hS, hG]
  rfl

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SecondCountableTopology M] in
/-- A holomorphic chart coefficient inherits the sign of the value on the basis. -/
theorem chartTopCoefficient_nonneg_of_mem_maximalAtlas {N : ℕ} {c : OpenPartialHomeomorph M E}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) (b : Module.Basis (Fin N) ℝ E)
    (τ : DifferentialForm 𝓘(ℝ, E) M N) {z : E} (hz : z ∈ c.target)
    (hτ : 0 ≤ τ (c.symm z) (fun i => (b i : TangentSpace 𝓘(ℝ, E) (c.symm z)))) :
    0 ≤ chartTopCoefficient c b τ z := by
  have hcR : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := ComplexManifold.maximalAtlas_real hc
  have hxs : c.symm z ∈ (chartAt E (c.symm z)).source := mem_chart_source E (c.symm z)
  rw [DifferentialGeometry.DifferentialForm.chartTopCoefficient_eq_det_mul c
    (chartAt E (c.symm z)) (contMDiffOn_symm_of_mem_maximalAtlas hcR) contMDiffOn_chart
    contMDiffOn_chart_symm b τ hz hxs]
  refine mul_nonneg ?_ ?_
  · have hdet := ComplexManifold.fderiv_coordChange_det_pos hc
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) (c.symm z))
      ⟨c.map_target hz, hxs⟩
    rw [c.right_inv hz] at hdet
    exact hdet.le
  · rw [chartTopCoefficient_chartAt_self]
    exact hτ

omit [FiniteDimensional ℂ E] [T2Space M] [SecondCountableTopology M] in
/-- NEW: nonnegative coefficient on a basis ⇒ nonnegative oriented top integral. -/
theorem topIntegral_nonneg_of_apply_nonneg {N : ℕ} (b : Module.Basis (Fin N) ℝ E)
    (τ : DifferentialForm 𝓘(ℝ, E) M N)
    (hτ : ∀ x : M, 0 ≤ τ x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x))) :
    0 ≤ ComplexManifold.topIntegral b τ := by
  unfold ComplexManifold.topIntegral DifferentialGeometry.orientedTopIntegral
  split_ifs with h
  · unfold DifferentialGeometry.finiteChartIntegral
    refine Finset.sum_nonneg fun i _ => ?_
    unfold chartTopIntegral
    refine setIntegral_nonneg (h.choose_spec.choose.chart i).open_target.measurableSet
      fun z hz => ?_
    rw [DifferentialGeometry.DifferentialForm.chartTopCoefficient_fun_smul]
    exact mul_nonneg (h.choose_spec.choose.ρ.nonneg i _)
      (chartTopCoefficient_nonneg_of_mem_maximalAtlas (h.choose_spec.choose.chart_mem i) b τ hz
        (hτ _))
  · exact le_rfl

omit [T2Space M] [SecondCountableTopology M] in
/-- The Output 4(i) integrand form: `∫ castForm _ (wedge τ η) ≥ 0` for semipositive (1,1)
`τ` and strongly positive `η` of test degree `m = 2 (n - 1)`. -/
theorem topIntegral_wedge_nonneg_of_isSemipositive11 {n m : ℕ} (hm : m + 2 = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hb : ComplexManifold.IsComplexOriented b)
    {τ : Form E M 2} (hτ : IsSemipositive11 τ) (hmp : m = 2 * (n - 1))
    {η : Form E M m} (hη : IsStronglyPositive (castForm hmp η)) :
    0 ≤ ComplexManifold.topIntegral b (castForm (by omega : 2 + m = n * 2) (wedge τ η)) :=
  topIntegral_nonneg_of_apply_nonneg b _ fun x =>
    PositiveCone.wedge_apply_nonneg_of_isSemipositive11 hm b hb hτ hmp hη x

end ComplexManifold.PotentialCurrent.PositiveIntegral
