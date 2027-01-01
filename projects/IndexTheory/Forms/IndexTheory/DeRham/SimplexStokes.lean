import IndexTheory.DeRham.SimplexSlantChange
import IndexTheory.DeRham.SimplexFubini
import IndexTheory.DeRham.StandardSimplex
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Stokes' theorem on the standard simplex for model forms

For a `k`-form `η` on `ℝ^{k+1}` that is `C¹` on an open neighbourhood of the standard
`(k+1)`-simplex,
`∫_{Δ^{k+1}} dη = ∑ᵢ (-1)^i ∫_{Δ^k} (faceMap i)^* η`.

The proof evaluates `dη` on the standard basis as `∑ⱼ (-1)^j ∂ⱼ gⱼ` with
`gⱼ x = η x (e with e_j removed)`, evaluates the face pullbacks on the standard basis, and
combines the Fubini/fundamental-theorem identity on each coordinate direction with the change of
variables on the slanted face.

The analytic inputs are `integral_stdSimplexAff_fderiv_coord` (Fubini and the fundamental
theorem of calculus, from `SimplexFubini`) and `integral_slantCoord_eq_slantCoord_zero`
(change of variables, from `SimplexSlantChange`). The algebraic part is
`integralStd_extDeriv_of_fubini_slantChange`, which takes them as hypotheses.
-/

noncomputable section
open MeasureTheory

namespace IndexTheory.DeRham

variable {k : ℕ}

/-- The linear map `y ↦ insertNth j (φ y) y`. -/
def insertNthLM (j : Fin (k + 1)) (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) where
  toFun y := Fin.insertNth j (φ y) y
  map_add' y z := by
    rw [map_add]
    exact Fin.insertNth_binop (α := fun _ => ℝ) (fun _ => (· + ·)) j (φ y) (φ z) y z
  map_smul' c y := by
    rw [map_smul]
    exact Fin.insertNth_binop (α := fun _ => ℝ) (fun _ a _ => c • a) j (φ y) (φ y) y y

/-- The sum of the coordinates, as a linear functional. -/
def coordSumLM : (Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun y := ∑ i, y i
  map_add' y z := by simp [Finset.sum_add_distrib]
  map_smul' c y := by simp [Finset.mul_sum]

/-- The coordinate face map is linear. -/
theorem zeroCoord_eq_insertNthLM (j : Fin (k + 1)) :
    zeroCoord j = ⇑(insertNthLM j 0) := rfl

/-- The slanted face map is affine: a constant plus a linear map. -/
theorem slantCoord_eq_add (j : Fin (k + 1)) :
    slantCoord j = fun y => Fin.insertNth j 1 0 + insertNthLM j (-coordSumLM) y := by
  funext y i
  refine Fin.succAboveCases j ?_ (fun l => ?_) i
  · simp [slantCoord, insertNthLM, coordSumLM, sub_eq_add_neg]
  · simp [slantCoord, insertNthLM]

/-- Derivative of the coordinate face map. -/
theorem hasFDerivAt_zeroCoord (j : Fin (k + 1)) (y : Fin k → ℝ) :
    HasFDerivAt (zeroCoord j) (LinearMap.toContinuousLinearMap (insertNthLM j 0)) y := by
  rw [zeroCoord_eq_insertNthLM]
  exact (LinearMap.toContinuousLinearMap (insertNthLM j 0)).hasFDerivAt

/-- Derivative of the slanted face map. -/
theorem hasFDerivAt_slantCoord (j : Fin (k + 1)) (y : Fin k → ℝ) :
    HasFDerivAt (slantCoord j)
      (LinearMap.toContinuousLinearMap (insertNthLM j (-coordSumLM))) y := by
  rw [slantCoord_eq_add]
  exact (LinearMap.toContinuousLinearMap (insertNthLM j (-coordSumLM))).hasFDerivAt.const_add _

/-- The derivative of the coordinate face map inserts a zero coordinate. -/
theorem fderiv_zeroCoord_apply (j : Fin (k + 1)) (y v : Fin k → ℝ) :
    fderiv ℝ (zeroCoord j) y v = Fin.insertNth j 0 v := by
  rw [(hasFDerivAt_zeroCoord j y).fderiv]
  rfl

/-- The derivative of the slanted face map inserts minus the coordinate sum. -/
theorem fderiv_slantCoord_apply (j : Fin (k + 1)) (y v : Fin k → ℝ) :
    fderiv ℝ (slantCoord j) y v = Fin.insertNth j (-∑ i, v i) v := by
  rw [(hasFDerivAt_slantCoord j y).fderiv]
  rfl

/-- Inserting a zero coordinate into a standard basis vector. -/
theorem insertNth_zero_single (j : Fin (k + 1)) (m : Fin k) :
    Fin.insertNth (α := fun _ => ℝ) j 0 (Pi.single m 1) = Pi.single (j.succAbove m) 1 := by
  funext i
  refine Fin.succAboveCases j ?_ (fun l => ?_) i
  · simp [(Fin.succAbove_ne j m).symm]
  · rw [Fin.insertNth_apply_succAbove]
    by_cases h : l = m
    · subst h
      simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne ((Fin.succAbove_right_injective).ne h)]

/-- The slanted face map sends `e_m` to `e_{m+1} - e_0` at the level of derivatives. -/
theorem insertNth_slant_single (m : Fin k) :
    Fin.insertNth (α := fun _ => ℝ) 0 (-∑ i, (Pi.single m 1 : Fin k → ℝ) i) (Pi.single m 1) =
      (Pi.single m.succ 1 - Pi.single 0 1 : Fin (k + 1) → ℝ) := by
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · simp [(Fin.succ_ne_zero m).symm]
  · by_cases h : l = m
    · subst h
      simp [Fin.succ_ne_zero]
    · simp [h, Fin.succ_ne_zero]

/-- The alternating identity behind the slanted face: for a `k`-linear alternating form on
`ℝ^{k+1}` with standard basis `e`, `f (e₁ - e₀, …, e_k - e₀) = ∑ⱼ (-1)^j f (e with e_j removed)`. -/
theorem alternating_apply_single_succ_sub_single_zero (f : (Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℝ) :
    f (fun m => Pi.single m.succ 1 - Pi.single 0 1) =
      ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) *
        f (Fin.removeNth j (fun i => (Pi.single i 1 : Fin (k + 1) → ℝ))) := by
  set e : Fin (k + 1) → (Fin (k + 1) → ℝ) := fun i => Pi.single i 1 with he
  set σ : (Fin (k + 1) → ℝ) →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj i with hσ
  have hσe : ∀ i, σ (e i) = 1 := by
    intro i
    simp [hσ, he]
  set A := ContinuousAlternatingMap.alternatizeUncurryFin (σ.smulRight f) with hA
  set w : Fin (k + 1) → (Fin (k + 1) → ℝ) := Fin.cons (e 0) (fun m => e m.succ - e 0) with hw
  have h1 : A e = ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) * f (Fin.removeNth j e) := by
    rw [hA, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.smulRight_apply, hσe, one_smul]
    simp
  have h2 : A w = f (fun m => e m.succ - e 0) := by
    rw [hA, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ]
    have hz : ∀ m : Fin k, σ (w m.succ) = 0 := by
      intro m
      rw [hw, Fin.cons_succ, map_sub, hσe, hσe, sub_self]
    simp only [ContinuousLinearMap.smulRight_apply, hz, zero_smul]
    rw [hw, Fin.cons_zero, hσe, one_smul, Fin.removeNth_zero, Fin.tail_cons]
    simp
  have hdet : (Pi.basisFun ℝ (Fin (k + 1))).det w = 1 := by
    rw [Module.Basis.det_apply, Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
      refine Fin.cases ?_ (fun l => ?_) i
      · simp [hw, he]
      · simp [hw, he, Fin.succ_ne_zero]
    · intro i j hij
      rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
      have hi0 : i ≠ 0 := Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le j) hij)
      revert hij
      refine Fin.cases ?_ (fun l => ?_) j
      · intro _
        simp [hw, he, hi0]
      · intro hij
        have hne : i ≠ l.succ := ne_of_gt hij
        simp [hw, he, hi0, hne]
  have hbasis : ⇑(Pi.basisFun ℝ (Fin (k + 1))) = e := by
    funext i
    simp [he]
  have h3 : A w = A e := by
    have := congrArg (fun F : (Fin (k + 1) → ℝ) [⋀^Fin (k + 1)]→ₗ[ℝ] ℝ => F w)
      (A.toAlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin (k + 1))))
    simp only [AlternatingMap.smul_apply, hdet, hbasis, smul_eq_mul, mul_one] at this
    exact this
  rw [← h1, ← h3, h2]

/-- The pullback along the coordinate face `j+1`, evaluated on the standard basis. -/
theorem facePullback_succ_apply_stdBasis (j : Fin (k + 1))
    (η : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℝ) (y : Fin k → ℝ) :
    facePullback j.succ η y (stdBasis k) =
      η (zeroCoord j y) (Fin.removeNth j (stdBasis (k + 1))) := by
  rw [facePullback, faceMap_succ, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext m
  rw [Function.comp_apply, stdBasis, fderiv_zeroCoord_apply, insertNth_zero_single]
  rfl

/-- The pullback along the slanted face `0`, evaluated on the standard basis. -/
theorem facePullback_zero_apply_stdBasis
    (η : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℝ) (y : Fin k → ℝ) :
    facePullback 0 η y (stdBasis k) =
      ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) *
        η (slantCoord 0 y) (Fin.removeNth j (stdBasis (k + 1))) := by
  rw [facePullback, faceMap_zero, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have h : (⇑(fderiv ℝ (slantCoord 0) y) ∘ stdBasis k) =
      fun m => (Pi.single m.succ 1 - Pi.single 0 1 : Fin (k + 1) → ℝ) := by
    funext m
    rw [Function.comp_apply, stdBasis, fderiv_slantCoord_apply, insertNth_slant_single]
  rw [h, alternating_apply_single_succ_sub_single_zero]
  rfl

/-- The exterior derivative evaluated on the standard basis, as an alternating sum of
partial derivatives of the coefficient functions. -/
theorem extDeriv_apply_stdBasis {U : Set (Fin (k + 1) → ℝ)} (hU : IsOpen U)
    {η : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℝ} (hη : ContDiffOn ℝ 1 η U)
    {x : Fin (k + 1) → ℝ} (hx : x ∈ U) :
    extDeriv η x (stdBasis (k + 1)) = ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) *
      fderiv ℝ (fun z => η z (Fin.removeNth j (stdBasis (k + 1)))) x (Pi.single j 1) := by
  rw [extDeriv_apply ((hη.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zsmul_eq_mul]
  push_cast
  rfl

/-- Stokes' theorem on the standard simplex, assuming the Fubini/FTC identity `hF` on the
coordinate directions and the change of variables `hC` on the slanted face. -/
theorem integralStd_extDeriv_of_fubini_slantChange {U : Set (Fin (k + 1) → ℝ)} (hU : IsOpen U)
    (hΔ : stdSimplexAff (k + 1) ⊆ U)
    (η : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℝ) (hη : ContDiffOn ℝ 1 η U)
    (hF : ∀ (j : Fin (k + 1)) (g : (Fin (k + 1) → ℝ) → ℝ), ContDiffOn ℝ 1 g U →
      ∫ x in stdSimplexAff (k + 1), fderiv ℝ g x (Pi.single j 1) =
        (∫ y in stdSimplexAff k, g (slantCoord j y)) - ∫ y in stdSimplexAff k, g (zeroCoord j y))
    (hC : ∀ (j : Fin (k + 1)) (g : (Fin (k + 1) → ℝ) → ℝ), ContDiffOn ℝ 1 g U →
      ∫ y in stdSimplexAff k, g (slantCoord j y) = ∫ y in stdSimplexAff k, g (slantCoord 0 y)) :
    integralStd (extDeriv η) =
      ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * integralStd (facePullback i η) := by
  set g : Fin (k + 1) → (Fin (k + 1) → ℝ) → ℝ :=
    fun j z => η z (Fin.removeNth j (stdBasis (k + 1))) with hg_def
  have hg : ∀ j, ContDiffOn ℝ 1 (g j) U := fun j =>
    (ContinuousAlternatingMap.apply ℝ (Fin (k + 1) → ℝ) ℝ
      (Fin.removeNth j (stdBasis (k + 1)))).contDiff.comp_contDiffOn hη
  -- integrability of the pieces
  have hint1 : ∀ j, IntegrableOn (fun x => fderiv ℝ (g j) x (Pi.single j 1))
      (stdSimplexAff (k + 1)) := fun j =>
    (((hg j).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      continuousOn_const).mono hΔ |>.integrableOn_compact (isCompact_stdSimplexAff _)
  have hint2 : ∀ j, IntegrableOn (fun y => g j (slantCoord 0 y)) (stdSimplexAff k) := fun j =>
    ((hg j).continuousOn.comp (continuous_slantCoord 0).continuousOn
      fun _ hy => hΔ (slantCoord_mem_stdSimplexAff 0 hy)).integrableOn_compact
        (isCompact_stdSimplexAff _)
  -- left-hand side
  have hL : integralStd (extDeriv η) = ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) *
      ((∫ y in stdSimplexAff k, g j (slantCoord 0 y)) -
        ∫ y in stdSimplexAff k, g j (zeroCoord j y)) := by
    rw [integralStd, setIntegral_congr_fun (isCompact_stdSimplexAff _).measurableSet
      (fun x hx => extDeriv_apply_stdBasis hU hη (hΔ hx)),
      integral_finsetSum _ (fun j _ => (hint1 j).const_mul _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, hF j (g j) (hg j), hC j (g j) (hg j)]
  -- right-hand side
  have h0 : integralStd (facePullback 0 η) = ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) *
      ∫ y in stdSimplexAff k, g j (slantCoord 0 y) := by
    rw [integralStd, funext (facePullback_zero_apply_stdBasis η),
      integral_finsetSum _ (fun j _ => (hint2 j).const_mul _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
  have hs : ∀ j : Fin (k + 1), integralStd (facePullback j.succ η) =
      ∫ y in stdSimplexAff k, g j (zeroCoord j y) := fun j => by
    rw [integralStd, funext (facePullback_succ_apply_stdBasis j η)]
  rw [hL, Fin.sum_univ_succ (n := k + 1), h0]
  simp only [hs, Fin.val_zero, pow_zero, one_mul, Fin.val_succ, mul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Stokes' theorem on the standard simplex** for a `k`-form on `ℝ^{k+1}` that is `C¹` on an
open neighbourhood of the standard `(k+1)`-simplex. -/
theorem integralStd_extDeriv {U : Set (Fin (k + 1) → ℝ)} (hU : IsOpen U)
    (hΔ : stdSimplexAff (k + 1) ⊆ U)
    (η : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℝ) (hη : ContDiffOn ℝ 1 η U) :
    integralStd (extDeriv η) =
      ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * integralStd (facePullback i η) :=
  integralStd_extDeriv_of_fubini_slantChange hU hΔ η hη
    (fun j _ hg => integral_stdSimplexAff_fderiv_coord j hU hΔ hg)
    (fun j g _ => integral_slantCoord_eq_slantCoord_zero j g)

end IndexTheory.DeRham
