import Continuation.SignatureDeRhamLocal.Primitive
import Continuation.SignatureUnifiedDeRham.SimplexIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Continuation.DeterminantThom.Calibration.ModelSimplex

/-! On the actual positive affine simplex, integration of a supported top form has unit sign. -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open Set TopologicalSpace MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace IndexTheory.DeRham

/-! ### The standard top form -/

theorem detAux_eq (n : ℕ) (v : Fin n → Fin n → ℝ) :
    (Pi.basisFun ℝ (Fin n)).det v = Matrix.det (Matrix.of fun i j => v j i) := by
  rw [Module.Basis.det_apply]
  congr 1

theorem continuous_detAux (n : ℕ) :
    Continuous fun v : Fin n → Fin n → ℝ => (Pi.basisFun ℝ (Fin n)).det v := by
  simp only [detAux_eq]
  exact Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply i).comp (continuous_apply j))

/-- The determinant, as a continuous alternating `n`-form on `ℝ^n`. -/
def detForm (n : ℕ) : (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ :=
  { toContinuousMultilinearMap :=
      ⟨(Pi.basisFun ℝ (Fin n)).det.toMultilinearMap, continuous_detAux n⟩
    map_eq_zero_of_eq' := fun v _ _ h hij => (Pi.basisFun ℝ (Fin n)).det.map_eq_zero_of_eq v h hij }

theorem detForm_apply (n : ℕ) (v : Fin n → Fin n → ℝ) :
    detForm n v = (Pi.basisFun ℝ (Fin n)).det v :=
  rfl

theorem detForm_smul_stdBasis (n : ℕ) (c : ℝ) :
    detForm n (fun i => c • stdBasis n i) = c ^ n := by
  rw [detForm_apply, AlternatingMap.map_smul_univ]
  have h : (stdBasis n : Fin n → Fin n → ℝ) = ⇑(Pi.basisFun ℝ (Fin n)) := by
    funext i
    rw [Pi.basisFun_apply]
    rfl
  rw [h, Module.Basis.det_self, smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
theorem hasFDerivAt_tauMap (n : ℕ) (x : Fin n → ℝ) :
    HasFDerivAt (tauMap n) (((n : ℝ) + 1) • ContinuousLinearMap.id ℝ (Fin n → ℝ)) x := by
  unfold tauMap
  exact ((hasFDerivAt_id x).const_smul ((n : ℝ) + 1)).sub_const (fun _ : Fin n => (1 : ℝ))


/-- The top form `φ · det` on `ℝ^n`. -/
def bumpForm (n : ℕ) (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    DifferentialForm 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) n :=
  formOfCoord 𝓘(ℝ, Fin n → ℝ) (fun y => φ y • detForm n) (fun x => by
    rw [formCoord_modelSpace]
    exact contMDiffAt_iff_contDiffAt.2 (hφ.smul contDiff_const).contDiffAt)

theorem bumpForm_apply (n : ℕ) (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (y : Fin n → ℝ) :
    bumpForm n φ hφ y = φ y • detForm n :=
  rfl

theorem pullbackModel_bumpForm_tauMap (n : ℕ) (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (x : Fin n → ℝ) :
    pullbackModel (bumpForm n φ hφ) (tauMap n) x (stdBasis n) =
      ((n : ℝ) + 1) ^ n * φ (tauMap n x) := by
  change ((bumpForm n φ hφ (tauMap n x)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) (tauMap n) x)) (stdBasis n) = _
  rw [mfderiv_eq_fderiv, (hasFDerivAt_tauMap n x).fderiv]
  change (φ (tauMap n x) • detForm n) (fun i => ((n : ℝ) + 1) • stdBasis n i) = _
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, detForm_smul_stdBasis, mul_comm]

/-- Change of variables: the integral of `φ · det` over `τ` is `∫ φ`, when `φ` is supported in
`τ(Δ^n)`. -/
theorem integralSimplex_bumpForm_tau (n : ℕ) (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ y, φ y ≠ 0 → (∀ i, -1 ≤ y i) ∧ ∑ i, y i ≤ 1) :
    integralSimplex (bumpForm n φ hφ) (tauSimplex n) = ∫ y, φ y := by
  rw [tauSimplex, integralSimplex_ofContMDiff, integralStd]
  simp only [pullbackModel_bumpForm_tauMap]
  rw [integral_const_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    by_contra h
    obtain ⟨h1, h2⟩ := hsupp _ h
    apply hx
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ⟨fun i => ?_, ?_⟩
    · have := h1 i
      simp only [tauMap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      nlinarith
    · simp only [tauMap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h2
      nlinarith)]
  have hc : ∫ x, φ (tauMap n x) = ∫ x : Fin n → ℝ,
      (fun z : Fin n → ℝ => φ (z - fun _ : Fin n => (1 : ℝ))) (((n : ℝ) + 1) • x) := rfl
  rw [hc, Measure.integral_comp_smul (μ := volume)
    (fun z : Fin n → ℝ => φ (z - fun _ : Fin n => (1 : ℝ))) ((n : ℝ) + 1),
    integral_sub_right_eq_self (μ := volume) φ, Module.finrank_fin_fun,
    smul_eq_mul, ← mul_assoc]
  have hn : (0 : ℝ) < ((n : ℝ) + 1) ^ n := by positivity
  rw [abs_of_pos (inv_pos.2 hn), mul_inv_cancel₀ hn.ne', one_mul]
/-- A top form supported in the test simplex integrates there
to its coordinate integral. -/
theorem integralSimplex_tau_of_support (n : ℕ)
    (α : DifferentialForm 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) n)
    (hsupp : ∀ y, α y ≠ 0 → (∀ i, -1 ≤ y i) ∧ ∑ i, y i ≤ 1) :
    integralSimplex α (tauSimplex n) = ∫ y, α y (stdBasis n) := by
  let φ : (Fin n → ℝ) → ℝ := fun y => α y (stdBasis n)
  have hφ : ContDiff ℝ ∞ φ :=
    (ContinuousAlternatingMap.apply ℝ (Fin n → ℝ) ℝ (stdBasis n)).contDiff.comp
      (contDiff_modelSpaceForm α)
  have hα : α = bumpForm n φ hφ := by
    apply ContMDiffSection.ext
    intro y
    have hb : (stdBasis n : Fin n → Fin n → ℝ) = ⇑(Pi.basisFun ℝ (Fin n)) := by
      funext i
      rw [Pi.basisFun_apply]
      rfl
    ext v
    have h := congrArg (fun F : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ => F v)
      ((α y).toAlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin n)))
    change α y v = φ y * (Pi.basisFun ℝ (Fin n)).det v
    change α y v = α y (Pi.basisFun ℝ (Fin n)) * (Pi.basisFun ℝ (Fin n)).det v at h
    simpa only [φ, hb] using h
  calc integralSimplex α (tauSimplex n) = integralSimplex (bumpForm n φ hφ) (tauSimplex n) :=
        congrArg (fun form => integralSimplex form (tauSimplex n)) hα
    _ = ∫ y, φ y := integralSimplex_bumpForm_tau n φ hφ
      (fun y hy => hsupp y (fun hzero => hy (by
        change α y (stdBasis n) = 0
        rw [hzero]
        rfl)))


end IndexTheory.DeRham
