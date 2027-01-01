import IndexTheory.Index.DivergencePrincipal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ScalarSystemEnergy
open scoped BigOperators InnerProductSpace
/-- Scalar ellipticity acts componentwise on the genuine Euclidean target. -/
theorem vector_gram_lower_bound {d m : ℕ} (G : Fin d → Fin d → ℝ) (ell : ℝ)
    (hG : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ell * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, G i j * ξ i * ξ j)
    (v : Fin d → EuclideanSpace ℝ (Fin m)) :
    ell * (∑ i, ‖v i‖ ^ 2) ≤ ∑ i, ∑ j, G i j * ⟪v i,v j⟫_ℝ := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
    hG (WithLp.toLp 2 (fun i : Fin d => v i k)))
  simp only [EuclideanSpace.real_norm_sq_eq,PiLp.inner_apply,
    Real.inner_apply] at h ⊢
  simp only [Finset.mul_sum] at h ⊢
  rw [Finset.sum_comm] at h
  have he : (∑ k : Fin m, ∑ i : Fin d, ∑ j : Fin d, G i j * v i k * v j k) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin m, G i j * (v i k * v j k) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  exact h.trans_eq he

/-- Transport uses an actual isometry, retaining the target's inherited norm. -/
theorem vector_gram_lower_bound_of_isometry {d m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (G : Fin d → Fin d → ℝ) (ell : ℝ)
    (hG : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ell * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, G i j * ξ i * ξ j) (v : Fin d → F) :
    ell * (∑ i, ‖v i‖ ^ 2) ≤ ∑ i, ∑ j, G i j * ⟪v i,v j⟫_ℝ := by
  simpa only [T.norm_map,T.inner_map_map] using
    vector_gram_lower_bound G ell hG (fun i => T (v i))

/-- Every finite real inner-product target uses its actual orthonormal coordinates. -/
theorem vector_gram_lower_bound_inner {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (G : Fin d → Fin d → ℝ) (ell : ℝ)
    (hG : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ell * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, G i j * ξ i * ξ j) (v : Fin d → F) :
    ell * (∑ i, ‖v i‖ ^ 2) ≤ ∑ i, ∑ j, G i j * ⟪v i,v j⟫_ℝ :=
  vector_gram_lower_bound_of_isometry (stdOrthonormalBasis ℝ F).repr G ell hG v

open Set MeasureTheory VariablePrincipalIntegration DivergencePrincipal ScalarPrincipalCutoff
open scoped ContDiff Topology
section Integral
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [FiniteDimensional ℝ F] in
private theorem integrable_gradient_square (e : Fin d → E) (u : E → F)
    (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    Integrable (fun x => ∑ i, ‖fderiv ℝ u x (e i)‖ ^ 2) volume := by
  apply integrable_finsetSum
  intro i _
  have hc : HasCompactSupport (fun x => ‖fderiv ℝ u x (e i)‖ ^ 2) := by
    apply (huc.fderiv_apply ℝ (e i)).mono
    intro x hx he
    apply hx
    simp only [he,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
  exact (((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport hc

/-- Integrated vector coercivity on genuine compact test support. Neither
integrability nor the vector coercivity inequality is supplied as a premise. -/
theorem integral_gram_coercivity {Ω : Set E} (hΩ : IsOpen Ω)
    (G : E → Fin d → Fin d → ℝ)
    (hG : ∀ i j, ContDiffOn ℝ 1 (fun x => G x i j) Ω)
    (e : Fin d → E) (u : E → F) (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) (huΩ : tsupport u ⊆ Ω) (ell : ℝ)
    (hell : ∀ x ∈ tsupport u, ∀ ξ : E,
      ell * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, G x i j * ξ i * ξ j) :
    Integrable (fun x => ∑ i, ‖fderiv ℝ u x (e i)‖ ^ 2) volume ∧
    Integrable (fun x => ∑ i, ∑ j, G x i j *
      ⟪fderiv ℝ u x (e i),fderiv ℝ u x (e j)⟫_ℝ) volume ∧
    ell * (∫ x, ∑ i, ‖fderiv ℝ u x (e i)‖ ^ 2) ≤
      ∫ x, ∑ i, ∑ j, G x i j * ⟪fderiv ℝ u x (e i),fderiv ℝ u x (e j)⟫_ℝ := by
  have hi := integrable_gradient_square e u hu huc
  have hb := integration_energy hΩ G hG e u u hu hu huc huΩ
  refine ⟨hi,hb.2.1,?_⟩
  rw [← integral_const_mul]
  apply integral_mono (hi.const_mul ell) hb.2.1
  intro x
  by_cases hx : x ∈ tsupport u
  · exact vector_gram_lower_bound_inner (G x) ell (hell x hx) (fun i => fderiv ℝ u x (e i))
  · simp only [fderiv_of_notMem_tsupport ℝ hx,zero_apply,norm_zero,
      zero_pow (by norm_num : (2:ℕ) ≠ 0),inner_zero_left,mul_zero,Finset.sum_const_zero,le_refl]

/-- Exact divergence and nondivergence energy lower bounds. The latter keeps
the genuine first derivative of the variable Gram coefficient. -/
theorem compact_support_energy {Ω : Set E} (hΩ : IsOpen Ω)
    (G : E → Fin d → Fin d → ℝ)
    (hG : ∀ i j, ContDiffOn ℝ 1 (fun x => G x i j) Ω)
    (e : Fin d → E) (u : E → F) (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) (huΩ : tsupport u ⊆ Ω) (ell : ℝ)
    (hell : ∀ x ∈ tsupport u, ∀ ξ : E,
      ell * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, G x i j * ξ i * ξ j) :
    Integrable (fun x => ⟪u x,divergence G e u x⟫_ℝ) volume ∧
    Integrable (fun x => ⟪u x,principal G e u x⟫_ℝ) volume ∧
    Integrable (fun x => ∑ i, ∑ j, fderiv ℝ (fun y => G y i j) x (e i) *
      ⟪u x,fderiv ℝ u x (e j)⟫_ℝ) volume ∧
    ell * (∫ x, ∑ i, ‖fderiv ℝ u x (e i)‖ ^ 2) ≤
      -(∫ x, ⟪u x,divergence G e u x⟫_ℝ) ∧
    ell * (∫ x, ∑ i, ‖fderiv ℝ u x (e i)‖ ^ 2) ≤
      -(∫ x, ⟪u x,principal G e u x⟫_ℝ) -
        ∫ x, ∑ i, ∑ j, fderiv ℝ (fun y => G y i j) x (e i) *
          ⟪u x,fderiv ℝ u x (e j)⟫_ℝ := by
  have hg := integral_gram_coercivity hΩ G hG e u hu huc huΩ ell hell
  have hd := integration_energy hΩ G hG e u u hu hu huc huΩ
  have hp := principal_integration_by_parts hΩ G hG e u u hu hu huc huΩ
  refine ⟨hd.1,hp.1,hp.2.2.1,?_,?_⟩
  · rw [hd.2.2,neg_neg]
    exact hg.2.2
  · have he := hp.2.2.2
    linarith [hg.2.2]
end Integral
end IndexTheory.Index.ScalarSystemEnergy
#lint- only unusedArguments simpNF synTaut
