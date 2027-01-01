import IndexTheory.Analysis.TwoJetDilationLimit
import IndexTheory.Analysis.BilinearComponents
import IndexTheory.Geometry.MetricChartCoefficients
import Mathlib.Analysis.Matrix.Normed

/-! # Uniform convergence of the actual rescaled matrix coefficient two-jet -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private local instance : NormedAddCommGroup (E →L[ℝ] Matrix ι ι ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] Matrix ι ι ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] Matrix ι ι ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance : NormedAddCommGroup
    ((E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] Matrix ι ι ℝ) := by
  exact ContinuousLinearMap.toNormedAddCommGroup
    (E := E →L[ℝ] E →L[ℝ] ℝ) (F := Matrix ι ι ℝ)

private local instance (k : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) (Matrix ι ι ℝ)) := by
  exact ContinuousMultilinearMap.normedAddCommGroup'
    (𝕜 := ℝ) (G' := E) (G := Matrix ι ι ℝ) (ι := Fin k)

/-- Exterior C² decay of the actual bilinear metric coefficients produces
uniform decay of the full finite matrix two-jet in any fixed frame. Every
spatial point is retained, uniformly on the stated positive-radius exterior. -/
theorem tendstoUniformlyOn_metricCoefficientMatrix_error_twoJet_rescale
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (b : ι → E) (B : E →L[ℝ] E →L[ℝ] ℝ) {C τ R₀ a : ℝ}
    (hC : 0 ≤ C) (hτ : 0 < τ) (ha : 0 < a)
    (hU : ∀ y : E, R₀ ≤ ‖y‖ → y ∈ U)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ y : E, R₀ ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k (fun z => metricCoefficientsOnOpen U g z - B) y‖ ≤
        C * ‖y‖ ^ (-τ - (k : ℝ))) :
    let G : ℝ → E → Matrix ι ι ℝ := fun R x =>
      bilinearComponentMap b (metricCoefficientsOnOpen U g (R • x) - B)
    TendstoUniformlyOn
      (fun R x => (G R x, fderiv ℝ (G R) x, fderiv ℝ (fderiv ℝ (G R)) x))
      (fun _ => (0,0,0)) atTop {x : E | a ≤ ‖x‖} := by
  intro G
  let L := bilinearComponentMap b
  let f := fun z => metricCoefficientsOnOpen U g z - B
  have hbound : ∀ k : ℕ, k ≤ 2 → ∀ y : E, R₀ ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k (L ∘ f) y‖ ≤
        (‖L‖ * C) * ‖y‖ ^ (-τ - (k : ℝ)) := by
    intro k hk y hy
    have hf : ContDiffAt ℝ ∞ f y :=
      (contDiffAt_metricCoefficientsOnOpen U g ⟨y,hU y hy⟩).sub contDiffAt_const
    erw [L.iteratedFDeriv_comp_left (i := k) hf (by simp)]
    calc
      ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ k f y)‖ ≤
          ‖L‖ * ‖iteratedFDeriv ℝ k f y‖ := L.norm_compContinuousMultilinearMap_le _
      _ ≤ ‖L‖ * (C * ‖y‖ ^ (-τ - (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (hdecay k hk y hy) (norm_nonneg _)
      _ = (‖L‖ * C) * ‖y‖ ^ (-τ - (k : ℝ)) := by ring
  exact tendstoUniformlyOn_twoJet_rescale (L ∘ f) (mul_nonneg (norm_nonneg _) hC)
    hτ ha hbound

end IndexTheory
