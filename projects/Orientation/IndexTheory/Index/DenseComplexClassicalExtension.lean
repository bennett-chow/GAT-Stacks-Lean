import IndexTheory.Index.DenseClassicalChart
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
namespace IndexTheory.Index.DenseComplexClassicalExtension
open Filter Set
open scoped Topology BoundedContinuousFunction ContDiff
variable {S X E F : Type*} [AddCommGroup S] [Module ℂ S]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]

private local instance firstOperatorGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private local instance firstOperatorSpace : NormedSpace ℂ (E →L[ℝ] F) := inferInstance
private local instance firstChartGroup : NormedAddCommGroup (E →ᵇ (E →L[ℝ] F)) := inferInstance
private local instance firstChartSpace : NormedSpace ℂ (E →ᵇ (E →L[ℝ] F)) := inferInstance
private local instance secondOperatorGroup : NormedAddCommGroup (E →L[ℝ] (E →L[ℝ] F)) := inferInstance
private local instance secondOperatorSpace : NormedSpace ℂ (E →L[ℝ] (E →L[ℝ] F)) := inferInstance
private local instance secondChartGroup : NormedAddCommGroup (E →ᵇ (E →L[ℝ] (E →L[ℝ] F))) := inferInstance
private local instance secondChartSpace : NormedSpace ℂ (E →ᵇ (E →L[ℝ] (E →L[ℝ] F))) := inferInstance

/-- Differentiation is linear in a smooth complex-linear family; the domain S
has no norm. This is the actual real Frechet derivative, with original order. -/
def derivativeFamily (c : S →ₗ[ℂ] (E → F)) (hc : ∀ s, ContDiff ℝ ∞ (c s)) :
    S →ₗ[ℂ] (E → (E →L[ℝ] F)) where
  toFun s := fderiv ℝ (c s)
  map_add' s t := by
    ext x v
    have he := congrArg (fun f : E → F => fderiv ℝ f x) (c.map_add s t)
    exact congrArg (fun A : E →L[ℝ] F => A v)
      (he.trans (fderiv_add ((hc s).differentiable (by simp) x)
        ((hc t).differentiable (by simp) x)))
  map_smul' r s := by
    ext x v
    have he := congrArg (fun f : E → F => fderiv ℝ f x) (c.map_smul r s)
    exact congrArg (fun A : E →L[ℝ] F => A v)
      (he.trans (fderiv_const_smul ((hc s).differentiable (by simp) x) r))

private def boundedFamily
    (e : S →ₗ[ℂ] X) (c : S →ₗ[ℂ] (E → F)) (hc : ∀ s, Continuous (c s))
    (K : ℝ) (hbound : ∀ s x, ‖c s x‖ ≤ K * ‖e s‖) : S →ₗ[ℂ] (E →ᵇ F) where
  toFun s := BoundedContinuousFunction.ofNormedAddCommGroup (c s) (hc s) (K * ‖e s‖) (hbound s)
  map_add' s t := by ext x; exact congrFun (c.map_add s t) x
  map_smul' r s := by ext x; exact congrFun (c.map_smul r s) x

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
private theorem extend_bounded_family [CompleteSpace F]
    (e : S →ₗ[ℂ] X) (he : DenseRange e)
    (c : S →ₗ[ℂ] (E → F)) (hc : ∀ s, Continuous (c s))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ s x, ‖c s x‖ ≤ K * ‖e s‖) :
    ∃ T : X →L[ℂ] (E →ᵇ F), (∀ s x, T (e s) x = c s x) ∧ ‖T‖ ≤ K := by
  let f := boundedFamily e c hc K hbound
  have hf : ∀ s, ‖f s‖ ≤ K * ‖e s‖ := fun s =>
    (BoundedContinuousFunction.norm_le (mul_nonneg hK (norm_nonneg _))).mpr (hbound s)
  refine ⟨f.extendOfNorm e,?_,LinearMap.opNorm_extendOfNorm_le he hK hf⟩
  intro s x
  exact congrArg (fun v : E →ᵇ F => v x) (LinearMap.extendOfNorm_eq he ⟨K,hf⟩ s)

/-- Genuine uniform smooth first-derivative bounds construct the completed
continuous derivative and prove C1 for the already identified value chart.
No norm on S, completed differentiability, or derivative representative is assumed. -/
theorem exists_C1_derivative_extension [CompleteSpace F]
    (e : S →ₗ[ℂ] X) (he : DenseRange e)
    (c : S →ₗ[ℂ] (E → F)) (hc : ∀ s, ContDiff ℝ ∞ (c s))
    (T₀ : X → (E →ᵇ F)) (h₀ : Continuous T₀)
    (hagree : ∀ s x, T₀ (e s) x = c s x)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ s x, ‖fderiv ℝ (c s) x‖ ≤ K * ‖e s‖) :
    ∃ T₁ : X →L[ℂ] (E →ᵇ (E →L[ℝ] F)),
      (∀ s x, T₁ (e s) x = fderiv ℝ (c s) x) ∧ ‖T₁‖ ≤ K ∧
      ∀ u, ContDiff ℝ 1 (T₀ u) ∧ ∀ x, HasFDerivAt (T₀ u) (T₁ u x) x := by
  obtain ⟨T₁,hT₁,hNorm⟩ := extend_bounded_family e he (derivativeFamily c hc)
    (fun s => (hc s).continuous_fderiv (by simp)) hK hbound
  have hder (s : S) (x : E) : HasFDerivAt (T₀ (e s)) (T₁ (e s) x) x := by
    have hf : (T₀ (e s) : E → F) = c s := funext (hagree s)
    rw [hf,hT₁ s x]
    exact ((hc s).differentiable (by simp) x).hasFDerivAt
  exact ⟨T₁,hT₁,hNorm,fun u =>
    ⟨DenseClassicalChart.contDiff_one_of_dense_charts e he T₀ T₁ h₀ T₁.continuous hder u,
      DenseClassicalChart.hasFDerivAt_of_dense_charts e he T₀ T₁ h₀ T₁.continuous hder u⟩⟩

/-- Genuine smooth first and ordered second operator bounds give actual C2
on the SAME original completion. Both derivative maps are constructed, not
assumed. The original continuous value chart is retained literally. -/
theorem exists_C2_derivative_extensions [CompleteSpace F]
    (e : S →ₗ[ℂ] X) (he : DenseRange e)
    (c : S →ₗ[ℂ] (E → F)) (hc : ∀ s, ContDiff ℝ ∞ (c s))
    (T₀ : X → (E →ᵇ F)) (h₀ : Continuous T₀)
    (hagree : ∀ s x, T₀ (e s) x = c s x)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hbound₁ : ∀ s x, ‖fderiv ℝ (c s) x‖ ≤ K₁ * ‖e s‖)
    (hbound₂ : ∀ s x, ‖fderiv ℝ (fderiv ℝ (c s)) x‖ ≤ K₂ * ‖e s‖) :
    ∃ (T₁ : X →L[ℂ] (E →ᵇ (E →L[ℝ] F)))
      (T₂ : X →L[ℂ] (E →ᵇ (E →L[ℝ] (E →L[ℝ] F)))),
      (∀ s x, T₁ (e s) x = fderiv ℝ (c s) x) ∧
      (∀ s x, T₂ (e s) x = fderiv ℝ (fderiv ℝ (c s)) x) ∧
      ‖T₁‖ ≤ K₁ ∧ ‖T₂‖ ≤ K₂ ∧
      ∀ u, ContDiff ℝ 2 (T₀ u) ∧
        (∀ x, HasFDerivAt (T₀ u) (T₁ u x) x) ∧
        (∀ x, HasFDerivAt (T₁ u) (T₂ u x) x) := by
  obtain ⟨T₁,hT₁,hN₁,hClass⟩ := exists_C1_derivative_extension e he c hc T₀ h₀ hagree hK₁ hbound₁
  let dc := derivativeFamily c hc
  have hdc (s : S) : ContDiff ℝ ∞ (dc s) := (hc s).fderiv_right (by simp)
  obtain ⟨T₂,hT₂,hN₂⟩ := extend_bounded_family e he (derivativeFamily dc hdc)
    (fun s => (hdc s).continuous_fderiv (by simp)) hK₂ hbound₂
  have hder₀ (s : S) (x : E) := (hClass (e s)).2 x
  have hder₁ (s : S) (x : E) : HasFDerivAt (T₁ (e s)) (T₂ (e s) x) x := by
    have hf : (T₁ (e s) : E → (E →L[ℝ] F)) = dc s := funext (hT₁ s)
    rw [hf,hT₂ s x]
    exact ((hdc s).differentiable (by simp) x).hasFDerivAt
  exact ⟨T₁,T₂,hT₁,hT₂,hN₁,hN₂,
    DenseClassicalChart.contDiff_two_of_dense_charts e he T₀ T₁ T₂
      h₀ T₁.continuous T₂.continuous hder₀ hder₁⟩

end IndexTheory.Index.DenseComplexClassicalExtension
#lint- only unusedArguments simpNF synTaut
