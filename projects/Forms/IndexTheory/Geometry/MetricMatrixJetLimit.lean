import IndexTheory.Geometry.MetricCoefficientMatrixLimit
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-! # Uniform convergence of the actual metric matrix two-jet -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]

private local instance : NormedAddCommGroup (E →L[ℝ] Matrix ι ι ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] Matrix ι ι ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] Matrix ι ι ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- The actual rescaled metric matrix, its first derivative, and its second
 derivative converge jointly and uniformly to the constant reference matrix jet. -/
theorem tendstoUniformlyOn_metricCoefficientMatrix_twoJet_rescale
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (b : ι → E) (B : E →L[ℝ] E →L[ℝ] ℝ) {C τ R₀ a : ℝ}
    (hC : 0 ≤ C) (hτ : 0 < τ) (ha : 0 < a)
    (hU : ∀ y : E, R₀ ≤ ‖y‖ → y ∈ U)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ y : E, R₀ ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k (fun z => metricCoefficientsOnOpen U g z - B) y‖ ≤
        C * ‖y‖ ^ (-τ - (k : ℝ))) :
    let G : ℝ → E → Matrix ι ι ℝ := fun R x =>
      bilinearComponentMap b (metricCoefficientsOnOpen U g (R • x))
    TendstoUniformlyOn
      (fun R x => (G R x, fderiv ℝ (G R) x, fderiv ℝ (fderiv ℝ (G R)) x))
      (fun _ => (bilinearComponentMap b B,0,0)) atTop {x : E | a ≤ ‖x‖} := by
  intro G
  let L := bilinearComponentMap b
  let F : ℝ → E → Matrix ι ι ℝ := fun R x => L (metricCoefficientsOnOpen U g (R • x)-B)
  have h := tendstoUniformlyOn_metricCoefficientMatrix_error_twoJet_rescale
    U g b B hC hτ ha hU hdecay
  change TendstoUniformlyOn
    (fun R x => (F R x,fderiv ℝ (F R) x,fderiv ℝ (fderiv ℝ (F R)) x))
    (fun _ => (0,0,0)) atTop {x : E | a ≤ ‖x‖} at h
  have hder (R : ℝ) : fderiv ℝ (F R) = fderiv ℝ (G R) := by
    funext x
    dsimp only [F]
    simp_rw [map_sub]
    exact fderiv_sub_const (L B)
  have hc : UniformContinuous (fun J : Matrix ι ι ℝ × (E →L[ℝ] Matrix ι ι ℝ) ×
      (E →L[ℝ] E →L[ℝ] Matrix ι ι ℝ) => (J.1+L B,J.2)) :=
    (uniformContinuous_fst.add uniformContinuous_const).prodMk uniformContinuous_snd
  have hshift := hc.comp_tendstoUniformlyOn h
  change TendstoUniformlyOn
    (fun R x => (F R x+L B,fderiv ℝ (F R) x,fderiv ℝ (fderiv ℝ (F R)) x))
    (fun _ => (0+L B,0,0)) atTop {x : E | a ≤ ‖x‖} at hshift
  simp only [hder,zero_add] at hshift
  simpa only [F,map_sub,sub_add_cancel,L,G] using hshift

end IndexTheory
