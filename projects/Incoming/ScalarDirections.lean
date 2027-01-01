/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import ScalarPlane
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-! # The trace test from a real orthonormal basis

For each real orthonormal basis b, Jb is another such basis. Summing
the operators along (bᵢ,Jbᵢ) therefore gives twice the real Laplacian,
without choosing complex coordinates adapted to the real basis.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff Laplacian

noncomputable section
namespace MMPCheck

/-- The complex structure is an isometry for the underlying real space. -/
def scalarRealJ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
    E ≃ₗᵢ[ℝ] E := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  exact
    { toFun := fun v => Complex.I • v
      invFun := fun v => -(Complex.I • v)
      map_add' := fun _ _ => smul_add _ _ _
      map_smul' := fun a v => smul_comm Complex.I a v
      left_inv := fun v => by simp only [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
      right_inv := fun v => by
        simp only [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
      norm_map' := fun v => by
        change ‖Complex.I • v‖ = ‖v‖
        rw [norm_smul, Complex.norm_I, one_mul] }

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {η : E → ℝ}

theorem scalar_plane_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (J : E ≃ₗᵢ[ℝ] E) (hη : ContDiff ℝ ∞ η) (x : E) :
    (∑ i, scalarPlane (b i) (J (b i)) η x) = 2 * Δ η x := by
  have h (e : OrthonormalBasis ι ℝ E) :
      (∑ i, fderiv ℝ (fderiv ℝ η) x (e i) (e i)) = Δ η x := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis η e]
    simp only [iteratedFDeriv_two_apply]
    rfl
  simp only [scalarPlane_hessian hη, Finset.sum_add_distrib]
  rw [h b, show (∑ i, fderiv ℝ (fderiv ℝ η) x (J (b i)) (J (b i))) = Δ η x
    from h (b.map J), two_mul]

variable [MeasurableSpace E] [BorelSpace E] {K : Set E} {μ : Measure E}
  {φ : ℝ → E → ℝ} {u : E → ℝ}

private theorem scalar_plane_integral_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (J : E ≃ₗᵢ[ℝ] E) (hK : IsCompact K)
    (hη : ContDiff ℝ ∞ η) {f : E → ℝ} (hf : IntegrableOn f K μ) :
    (∑ i, ∫ x in K, f x * scalarPlane (b i) (J (b i)) η x ∂μ) =
      2 * ∫ x in K, f x * Δ η x ∂μ := by
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun x => f x * scalarPlane (b i) (J (b i)) η x) (μ.restrict K) := by
    have hp := (scalarPlane_smooth hη (b i) (J (b i))).continuous
    obtain ⟨B, hB⟩ := hK.bddAbove_image hp.norm.continuousOn
    exact hf.integrable.mul_bdd (c := B) hp.aestronglyMeasurable
      ((ae_restrict_mem hK.measurableSet).mono (fun x hx => hB (mem_image_of_mem _ hx)))
  rw [← integral_finsetSum Finset.univ hi, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (∑ i, f x * scalarPlane (b i) (J (b i)) η x) = 2 * (f x * Δ η x)
  rw [← Finset.mul_sum, scalar_plane_sum b J hη]
  ring

/-- The real trace tests use the very same χ coefficients. -/
theorem scalar_laplace_from_planes (J : E ≃ₗᵢ[ℝ] E) (hK : IsCompact K)
    (hη : ContDiff ℝ ∞ η) (hu : IntegrableOn u K μ)
    (hφ : ∀ᶠ t in 𝓝[>] 0, IntegrableOn (φ t) K μ)
    (hp : ∀ v : E, ∃ d : ℝ, Tendsto (fun t =>
      (∫ x in K, (φ t x - u x) * scalarPlane v (J v) η x ∂μ) + t * d)
      (𝓝[>] 0) (𝓝 0)) :
    ∃ d : ℝ, Tendsto (fun t => (∫ x in K, (φ t x - u x) * Δ η x ∂μ) + t * d)
      (𝓝[>] 0) (𝓝 0) := by
  let b := stdOrthonormalBasis ℝ E
  choose d hd using hp
  refine ⟨(∑ i, d (b i)) / 2, ?_⟩
  have h := (tendsto_finsetSum Finset.univ (fun i _ => hd (b i))).div_const 2
  simp only [Finset.sum_const_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [hφ] with t ht
  have hi : IntegrableOn (fun x => φ t x - u x) K μ := ht.integrable.sub' hu.integrable
  rw [Finset.sum_add_distrib, scalar_plane_integral_sum b J hK hη hi, ← Finset.mul_sum]
  ring

end MMPCheck
end
