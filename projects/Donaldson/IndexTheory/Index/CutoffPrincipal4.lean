import IndexTheory.Index.CutoffSymbolChart4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.CutoffPrincipal4
open Bundle Set Filter
open DifferentialGeometry DifferentialGeometry.Analysis.Sobolev.Chart
open ChartCoefficients4 CutoffSymbolChart4 HermitianSectionChartL2
open scoped Manifold ContDiff Topology
private theorem principal_smul {n : ℕ} {κ F G : Type*} [Fintype κ]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (W : κ → EuclideanSpace ℝ (Fin n)) (L : κ → F →L[ℝ] G)
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (v : F) :
    (∑ j, ChartCoefficientAlgebra.principalCoefficient W L j
      (T (EuclideanSpace.single j 1) • v)) = ∑ r, T (W r) • L r v := by
  have hT (r : κ) : T (W r) = ∑ j, W r j * T (EuclideanSpace.single j 1) := by
    have hw : W r = ∑ j, W r j • EuclideanSpace.single j 1 := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (W r)).symm
    calc
      T (W r) = T (∑ j, W r j • EuclideanSpace.single j 1) := congrArg T hw
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  simp only [ChartCoefficientAlgebra.principalCoefficient, sum_apply, smul_apply,
    map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [hT, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)

include hχ in
/-- The actual pulled-back cutoff differential on an actual pushed metric frame. -/
theorem cutoff_derivative_frame (a b : M) (r : Fin 4) {y : EuStd}
    (hy : y ∈ chartCoefficientDomain (C := C) a b) :
    fderiv ℝ (fun z => χ (chartInverse (I := I) a z)) y
      (pushedFrameDirection (C := C) g q a b r y) =
    mvfderiv I χ (chartInverse (I := I) a y)
      (((q (C.indexAt b) (chartInverse (I := I) a y)).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1)) := by
  have hz := ((mem_chartCoefficientDomain (C := C) a b y).mp hy).1
  have ht : y ∈ chartTargetEuclid (I := I) a := by
    exact ⟨toEuclidean.symm y, hz, toEuclidean.apply_symm_apply y⟩
  have heq : pushed I a χ =ᶠ[𝓝 y] (fun z => χ (chartInverse (I := I) a z)) := by
    filter_upwards [(chartTargetEuclid_isOpen (I := I) a).mem_nhds ht] with z hz
    exact pushed_apply_of_mem I a χ hz
  have h := DiracChartEstimate4.mvfderiv_inverseChart_eq_fderiv_pushed a hz
    ((hχ.mdifferentiable (by simp)) _)
    (fun x => ((q (C.indexAt b) x).toContinuousLinearEquiv g).symm
      (EuclideanSpace.single r 1))
  have h' : mvfderiv I χ (chartInverse (I := I) a y)
      (((q (C.indexAt b) (chartInverse (I := I) a y)).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1)) =
      fderiv ℝ (pushed I a χ) y (pushedFrameDirection (C := C) g q a b r y) := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply, chartInverse, pushedFrameDirection] using h
  rw [heq.fderiv_eq] at h'
  exact h'.symm

/-- The real cutoff correction is exactly the principal-coordinate commutator,
with the original chart and all finite directions retained. -/
theorem positiveCutoffMatrix_eq_principal (a b : M) {y : EuStd}
    (hy : y ∈ chartCoefficientDomain (C := C) a b) (v : positiveSpinors) :
    positiveCutoffMatrix (C := C) g q hχ a b y v =
      ∑ j, positivePrincipalCoefficient (C := C) g q a b j y
        (fderiv ℝ (fun z => χ (chartInverse (I := I) a z)) y
          (EuclideanSpace.single j 1) • v) := by
  rw [positiveCutoffMatrix_eq]
  simp only [sum_apply, smul_apply]
  change (∑ r : Fin 4, _) = ∑ j,
    ChartCoefficientAlgebra.principalCoefficient
      (fun r => pushedFrameDirection (C := C) g q a b r y)
      (fun r => (chiralSymbolPlus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ) j
      (fderiv ℝ (fun z => χ (chartInverse (I := I) a z)) y (EuclideanSpace.single j 1) • v)
  rw [principal_smul]
  apply Finset.sum_congr rfl
  intro r _
  rw [cutoff_derivative_frame g q hχ a b r hy]

/-- The real cutoff correction is exactly the principal-coordinate commutator,
with the original chart and all finite directions retained. -/
theorem negativeCutoffMatrix_eq_principal (a b : M) {y : EuStd}
    (hy : y ∈ chartCoefficientDomain (C := C) a b) (v : negativeSpinors) :
    negativeCutoffMatrix (C := C) g q hχ a b y v =
      ∑ j, negativePrincipalCoefficient (C := C) g q a b j y
        (fderiv ℝ (fun z => χ (chartInverse (I := I) a z)) y
          (EuclideanSpace.single j 1) • v) := by
  rw [negativeCutoffMatrix_eq]
  simp only [sum_apply, smul_apply]
  change (∑ r : Fin 4, _) = ∑ j,
    ChartCoefficientAlgebra.principalCoefficient
      (fun r => pushedFrameDirection (C := C) g q a b r y)
      (fun r => (chiralSymbolMinus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ) j
      (fderiv ℝ (fun z => χ (chartInverse (I := I) a z)) y (EuclideanSpace.single j 1) • v)
  rw [principal_smul]
  apply Finset.sum_congr rfl
  intro r _
  rw [cutoff_derivative_frame g q hχ a b r hy]

end IndexTheory.Index.Spin4.CutoffPrincipal4
#lint- only unusedArguments simpNF synTaut
