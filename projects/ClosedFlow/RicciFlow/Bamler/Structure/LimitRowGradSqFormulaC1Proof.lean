/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import RicciFlow.Bamler.Structure.LimitRowGradSqChartReadC1Proof
import RicciFlow.Bamler.Structure.LimitRowScalarChartGramC3BoundProof

/-! # (G-2b-alg): the chart formula of `|∇f|²` has uniform `C¹` bounds (job J499)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753), at the
row level; Bamler II, arXiv:2008.09298v2, Theorem 9.31 (`Thm_smooth_convergence`).

Target: (G-2b-2) `LimitRowGradSqFormulaC1Statement` (`LimitRowGradSqChartReadC1Proof.lean`).

*Proof.* `lrgsDualSq G ℓ = ⟪ℓ, A⁻¹ ℓ⟫` with `A = toEuclideanCLM G` and the ring inverse of
`ℝⁿ →L ℝⁿ` (`lrgsDualSq_eq_inner`). Generic estimate (`lrgsf_quotient_bound`): if `A` is
coercive, `λ |u|² ≤ ⟪u, A u⟫`, then `‖A⁻¹‖ ≤ λ⁻¹`, `D(A⁻¹) = -A⁻¹ (DA) A⁻¹`
(`hasFDerivAt_ringInverse`), and the quotient `⟪v, A⁻¹ v⟫ / Φ²` with `Φ ≥ c₀ > 0` has value and
derivative bounded by a polynomial in `K ≥ ‖v‖, ‖Dv‖, ‖DA‖, ‖DΦ‖`, `λ⁻¹` and `c₀⁻¹`. Inputs, all
uniform in `k` on `B̄(w, ε)`: `limitRowScalarChartGramC3Bound` (`‖DG‖`), the (KJ-3) hypothesis
(`‖DΦ‖`, `‖D²Φ‖`), `LimitRowSpacetimeMapsAlong'.chartLower` (coercivity of `G`, through the
basis `chartModelBasis`) and `density_lower` at `σ = 0` (`Φ ≥ c₀`).

Proved here: `limitRowGradSqFormulaC1` ((G-2b-alg), hypothesis-free) and
`limitRowGradSqChartReadC1_of_identity` ((G-2b) over (G-2b-id) alone).

No `NashRowStarCover`, `NashRowOriginalRadius*`, `Box216BridgeTransport`, CurvBall hypothesis,
`hessTensorAt`, all-`φ` or all-`Δ` hypothesis, and no `ℛ = ℛ*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis (coefficientGram coefficientGramCLM)
open scoped Matrix
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis)
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Generic: the dual quadratic form through the operator inverse -/

section Generic

/-- **Matrices as operators of Euclidean space**, as a continuous linear map on `ι → ι → ℝ`. -/
def lrgsfOp (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ι → ι → ℝ) →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun G => Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of G)
      map_add' := fun G H =>
        map_add (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) (Matrix.of G) (Matrix.of H)
      map_smul' := fun r G => map_smul (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) r (Matrix.of G) }

theorem lrgsfOp_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ι → ι → ℝ) :
    lrgsfOp ι G = Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of G) := rfl

/-- **`ℓᵀ G⁻¹ ℓ` through the ring inverse of operators** (for every `G`; both sides vanish when
`G` is singular). -/
theorem lrgsDualSq_eq_inner {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ι → ι → ℝ)
    (ℓ : ι → ℝ) :
    lrgsDualSq G ℓ = ⟪WithLp.toLp 2 ℓ, Ring.inverse (lrgsfOp ι G) (WithLp.toLp 2 ℓ)⟫ := by
  have hT : Matrix.toEuclideanCLM (𝕜 := ℝ) ((Matrix.of G)⁻¹) =
      Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of G)) := by
    by_cases h : IsUnit (Matrix.of G).det
    · let U : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)ˣ :=
        ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of G),
          Matrix.toEuclideanCLM (𝕜 := ℝ) ((Matrix.of G)⁻¹),
          by rw [← map_mul, Matrix.mul_nonsing_inv _ h, map_one],
          by rw [← map_mul, Matrix.nonsing_inv_mul _ h, map_one]⟩
      exact (Ring.inverse_unit U).symm
    · have h1 : ¬ IsUnit (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of G)) := by
        intro hu
        apply h
        have h2 : IsUnit (Matrix.of G) := by
          have h3 := hu.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)).symm
          simpa using h3
        exact (Matrix.isUnit_iff_isUnit_det _).1 h2
      rw [Ring.inverse_non_unit _ h1, Matrix.nonsing_inv_apply_not_isUnit _ h, map_zero]
  rw [lrgsDualSq, lrgsfOp_apply, ← hT, Matrix.inner_toEuclideanCLM]

/-- **A coercive operator is a unit with `‖A⁻¹‖ ≤ λ⁻¹`.** -/
theorem lrgsf_inverse_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {A : V →L[ℝ] V} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ u, lam * ‖u‖ ^ 2 ≤ ⟪u, A u⟫) :
    ∃ U : (V →L[ℝ] V)ˣ, (U : V →L[ℝ] V) = A ∧ ‖(↑U⁻¹ : V →L[ℝ] V)‖ ≤ lam⁻¹ := by
  have hinj : Function.Injective A := by
    intro u v huv
    have h := hA (u - v)
    rw [map_sub, huv, sub_self, inner_zero_right] at h
    have h4 : ‖u - v‖ ^ 2 ≤ 0 := by
      by_contra hc
      linarith [mul_pos hlam (not_le.1 hc)]
    have h0 : ‖u - v‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _))
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  have hsurj : Function.Surjective A :=
    LinearMap.surjective_of_injective (f := (A : V →ₗ[ℝ] V)) hinj
  obtain ⟨U, hU⟩ := ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hinj, hsurj⟩
  refine ⟨U, hU, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hlam.le) fun y => ?_⟩
  set z := (↑U⁻¹ : V →L[ℝ] V) y with hz
  have hAz : A z = y := by
    have h := congrArg (fun T : V →L[ℝ] V => T y) U.mul_inv
    rw [← hU]
    exact h
  have h1 := hA z
  rw [hAz] at h1
  have h2 : lam * ‖z‖ ^ 2 ≤ ‖z‖ * ‖y‖ := h1.trans (real_inner_le_norm z y)
  have h3 : lam * ‖z‖ ≤ ‖y‖ := by
    rcases (norm_nonneg z).eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact norm_nonneg y
    · nlinarith
  rw [inv_mul_eq_div, le_div_iff₀ hlam]
  linarith

/-- The explicit bound of `lrgsf_quotient_bound`, with `u = λ⁻¹` and `w = c₀⁻¹`. -/
def lrgsfBound (K u w : ℝ) : ℝ :=
  K * (u * K) * w ^ 2 +
    (K * (u * K) * (2 * K * w ^ 3) + w ^ 2 * (K * (u * K + u ^ 2 * K * K) + K * (u * K)))

/-- **Generic: `C¹` bound of `⟪v, A⁻¹ v⟫ / Φ²`.** If `A` is coercive at `x`
(`λ |u|² ≤ ⟪u, A x u⟫`), `Φ x ≥ c₀ > 0`, and `‖v x‖, ‖Dv‖, ‖DA‖, ‖DΦ‖ ≤ K`, then value plus
derivative norm of `y ↦ ⟪v y, A(y)⁻¹ v y⟫ / Φ(y)²` at `x` is at most
`lrgsfBound K λ⁻¹ c₀⁻¹`. -/
theorem lrgsf_quotient_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {A : X → V →L[ℝ] V} {v : X → V} {Φ : X → ℝ} {x : X}
    {A' : X →L[ℝ] V →L[ℝ] V} {v' : X →L[ℝ] V} {Φ' : X →L[ℝ] ℝ}
    (hA : HasFDerivAt A A' x) (hv : HasFDerivAt v v' x) (hΦ : HasFDerivAt Φ Φ' x)
    {lam c₀ K : ℝ} (hlam : 0 < lam) (hc₀ : 0 < c₀) (hK : 0 ≤ K)
    (hcoer : ∀ u, lam * ‖u‖ ^ 2 ≤ ⟪u, A x u⟫) (hΦx : c₀ ≤ Φ x)
    (hvK : ‖v x‖ ≤ K) (hv'K : ‖v'‖ ≤ K) (hA'K : ‖A'‖ ≤ K) (hΦ'K : ‖Φ'‖ ≤ K) :
    ‖⟪v x, Ring.inverse (A x) (v x)⟫ / Φ x ^ 2‖ +
      ‖fderiv ℝ (fun y => ⟪v y, Ring.inverse (A y) (v y)⟫ / Φ y ^ 2) x‖ ≤
      lrgsfBound K lam⁻¹ c₀⁻¹ := by
  obtain ⟨U, hUA, hUn⟩ := lrgsf_inverse_bound hlam hcoer
  have hu0 : 0 ≤ lam⁻¹ := inv_nonneg.2 hlam.le
  have hw0 : 0 ≤ c₀⁻¹ := inv_nonneg.2 hc₀.le
  have hΦpos : 0 < Φ x := hc₀.trans_le hΦx
  have hRi : Ring.inverse (A x) = ↑U⁻¹ := by
    rw [← hUA]
    exact Ring.inverse_unit U
  -- the inverse
  have hI : HasFDerivAt (fun y => Ring.inverse (A y))
      ((-ContinuousLinearMap.mulLeftRight ℝ (V →L[ℝ] V) ↑U⁻¹ ↑U⁻¹).comp A') x := by
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) U
    rw [hUA] at h
    exact h.comp x hA
  set I' := (-ContinuousLinearMap.mulLeftRight ℝ (V →L[ℝ] V) ↑U⁻¹ ↑U⁻¹).comp A' with hI'
  have hI'n : ‖I'‖ ≤ lam⁻¹ ^ 2 * K := by
    calc ‖I'‖ ≤ ‖-ContinuousLinearMap.mulLeftRight ℝ (V →L[ℝ] V) ↑U⁻¹ ↑U⁻¹‖ * ‖A'‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖(↑U⁻¹ : V →L[ℝ] V)‖ * ‖(↑U⁻¹ : V →L[ℝ] V)‖) * K := by
          rw [norm_neg]
          exact mul_le_mul
            (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℝ (V →L[ℝ] V) _ _) hA'K
            (norm_nonneg _) (by positivity)
      _ ≤ lam⁻¹ ^ 2 * K := by
          rw [sq]
          gcongr
  -- the vector `g = A⁻¹ v`
  have hg := hI.clm_apply hv
  set g' := (Ring.inverse (A x)).comp v' + I'.flip (v x) with hg'
  have hgx : ‖Ring.inverse (A x) (v x)‖ ≤ lam⁻¹ * K := by
    rw [hRi]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hUn hvK (norm_nonneg _) hu0)
  have hg'n : ‖g'‖ ≤ lam⁻¹ * K + lam⁻¹ ^ 2 * K * K := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [hRi]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hUn hv'K (norm_nonneg _) hu0)
    · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [ContinuousLinearMap.opNorm_flip]
      exact mul_le_mul hI'n hvK (norm_nonneg _) (by positivity)
  -- the numerator `Q = ⟪v, g⟫`
  have hQ := hv.inner ℝ hg
  set Q' := (fderivInnerCLM ℝ (v x, Ring.inverse (A x) (v x))).comp (v'.prod g') with hQ'
  have hQx : |⟪v x, Ring.inverse (A x) (v x)⟫| ≤ K * (lam⁻¹ * K) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hvK hgx (norm_nonneg _) hK)
  have hQ'n : ‖Q'‖ ≤ K * (lam⁻¹ * K + lam⁻¹ ^ 2 * K * K) + K * (lam⁻¹ * K) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    rw [hQ', ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    have e1 : |⟪v x, g' h⟫| ≤ K * ((lam⁻¹ * K + lam⁻¹ ^ 2 * K * K) * ‖h‖) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hvK
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hg'n (norm_nonneg _))) (norm_nonneg _) hK)
    have e2 : |⟪v' h, Ring.inverse (A x) (v x)⟫| ≤ (K * ‖h‖) * (lam⁻¹ * K) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hv'K (norm_nonneg _))) hgx (norm_nonneg _)
          (by positivity))
    nlinarith [e1, e2]
  -- the weight `W = (Φ²)⁻¹`
  have hΦ2 : Φ x ^ 2 ≠ 0 := by positivity
  have hW := (hasFDerivAt_inv hΦ2).comp x (hΦ.pow 2)
  set W' := (ContinuousLinearMap.toSpanSingleton ℝ (-((Φ x ^ 2) ^ 2)⁻¹)).comp
    (((2 : ℕ) • Φ x ^ (2 - 1)) • Φ') with hW'
  have hWx : |(Φ x ^ 2)⁻¹| ≤ c₀⁻¹ ^ 2 := by
    rw [abs_of_pos (by positivity), ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hc₀ hΦx) 2
  have hW'n : ‖W'‖ ≤ 2 * K * c₀⁻¹ ^ 3 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_toSpanSingleton, norm_smul, norm_neg, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have h1 : ((Φ x ^ 2) ^ 2)⁻¹ * (((2 : ℕ) • Φ x ^ (2 - 1)) * ‖Φ'‖) =
        2 * (Φ x ^ 3)⁻¹ * ‖Φ'‖ := by
      rw [nsmul_eq_mul]
      field_simp
      ring
    have h2 : (Φ x ^ 3)⁻¹ ≤ c₀⁻¹ ^ 3 := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hc₀ hΦx) 3
    rw [h1]
    have h3 : 0 ≤ (Φ x ^ 3)⁻¹ := by positivity
    nlinarith [norm_nonneg Φ']
  -- the product
  have hF : HasFDerivAt (fun y => ⟪v y, Ring.inverse (A y) (v y)⟫ / Φ y ^ 2)
      (⟪v x, Ring.inverse (A x) (v x)⟫ • W' + (Φ x ^ 2)⁻¹ • Q') x := by
    have h := hQ.mul hW
    simp only [div_eq_mul_inv]
    exact h
  rw [hF.fderiv, div_eq_mul_inv, Real.norm_eq_abs, abs_mul]
  have hb1 : |⟪v x, Ring.inverse (A x) (v x)⟫| * |(Φ x ^ 2)⁻¹| ≤
      K * (lam⁻¹ * K) * c₀⁻¹ ^ 2 :=
    mul_le_mul hQx hWx (abs_nonneg _) (by positivity)
  have hb2 : ‖⟪v x, Ring.inverse (A x) (v x)⟫ • W' + (Φ x ^ 2)⁻¹ • Q'‖ ≤
      K * (lam⁻¹ * K) * (2 * K * c₀⁻¹ ^ 3) +
        c₀⁻¹ ^ 2 * (K * (lam⁻¹ * K + lam⁻¹ ^ 2 * K * K) + K * (lam⁻¹ * K)) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hQx hW'n (norm_nonneg _) (by positivity)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hWx hQ'n (norm_nonneg _) (by positivity)
  unfold lrgsfBound
  linarith

end Generic

/-! ## The chart data: partials, basis coordinates and coercivity -/

section Chart

/-- **The spatial partials** `f ↦ (f(0, e_i))_i` in `chartModelBasis`, as a continuous linear
map into Euclidean space. -/
def lrgsfPartials (d : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :=
  (EuclideanSpace.equiv _ ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), chartModelBasis (EuclideanSpace ℝ (Fin d)) i))

theorem lrgsfPartials_apply (d : ℕ) (f : ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    lrgsfPartials d f =
      WithLp.toLp 2 (fun i => f ((0 : ℝ), chartModelBasis (EuclideanSpace ℝ (Fin d)) i)) :=
  rfl

/-- **The coordinates in `chartModelBasis`**, as a continuous linear map into Euclidean space. -/
def lrgsfCoord (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :=
  (EuclideanSpace.equiv _ ℝ).symm.toContinuousLinearMap.comp
    ((chartModelBasis (EuclideanSpace ℝ (Fin d))).equivFun.toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) → ℝ))

theorem lrgsfCoord_symm (d : ℕ)
    (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))))) :
    lrgsfCoord d ((chartModelBasis (EuclideanSpace ℝ (Fin d))).equivFun.symm (WithLp.ofLp u)) =
      u := by
  change (EuclideanSpace.equiv _ ℝ).symm ((chartModelBasis (EuclideanSpace ℝ (Fin d))).equivFun
    ((chartModelBasis (EuclideanSpace ℝ (Fin d))).equivFun.symm (WithLp.ofLp u))) = u
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- **The quadratic form of a coefficient matrix** is the bilinear form at the vector with these
coordinates. -/
theorem lrgsf_dot_gram {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (b : V →L[ℝ] V →L[ℝ] ℝ) (w : Fin (Module.finrank ℝ V) → ℝ) :
    w ⬝ᵥ (Matrix.of (coefficientGramCLM V b) *ᵥ w) =
      b ((chartModelBasis V).equivFun.symm w) ((chartModelBasis V).equivFun.symm w) := by
  simp only [Module.Basis.equivFun_symm_apply, map_sum, map_smul, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, dotProduct,
    Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  have h : coefficientGramCLM V b m l = b (chartModelBasis V m) (chartModelBasis V l) := rfl
  rw [h]
  ring

/-- **Coercivity of the coefficient operator** from the coercivity of the bilinear form. -/
theorem lrgsf_coercive {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hb : ∀ v, lam * ‖v‖ ^ 2 ≤ b v v)
    (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))))) :
    lam / (‖lrgsfCoord d‖ + 1) ^ 2 * ‖u‖ ^ 2 ≤
      ⟪u, lrgsfOp _ (coefficientGramCLM (EuclideanSpace ℝ (Fin d)) b) u⟫ := by
  set z := (chartModelBasis (EuclideanSpace ℝ (Fin d))).equivFun.symm (WithLp.ofLp u) with hz
  have h1 : ⟪u, lrgsfOp _ (coefficientGramCLM (EuclideanSpace ℝ (Fin d)) b) u⟫ = b z z := by
    rw [lrgsfOp_apply, Matrix.inner_toEuclideanCLM, hz, ← lrgsf_dot_gram]
  have h2 : ‖u‖ ≤ (‖lrgsfCoord d‖ + 1) * ‖z‖ := by
    calc ‖u‖ = ‖lrgsfCoord d z‖ := by rw [hz, lrgsfCoord_symm]
      _ ≤ ‖lrgsfCoord d‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖lrgsfCoord d‖ + 1) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have h3 : ‖u‖ ^ 2 ≤ (‖lrgsfCoord d‖ + 1) ^ 2 * ‖z‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hpos : 0 < (‖lrgsfCoord d‖ + 1) ^ 2 := by positivity
  rw [h1]
  calc lam / (‖lrgsfCoord d‖ + 1) ^ 2 * ‖u‖ ^ 2
      ≤ lam / (‖lrgsfCoord d‖ + 1) ^ 2 * ((‖lrgsfCoord d‖ + 1) ^ 2 * ‖z‖ ^ 2) := by
        gcongr
    _ = lam * ‖z‖ ^ 2 := by field_simp
    _ ≤ b z z := hb z

end Chart

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (G-2b-alg) -/

/-- **(G-2b-alg) holds: the chart formula of `|∇f|²` has eventually uniform `C¹` bounds on
`B̄(w, ε)`** (`LimitRowGradSqFormulaC1Statement`). -/
theorem limitRowGradSqFormulaC1 : LimitRowGradSqFormulaC1Statement.{u} E := by
  intro _ Y Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball h3
  classical
  obtain ⟨BG, hBG⟩ := limitRowScalarChartGramC3Bound (E := E) Z hlim φ R C hZ M a hlt hS hI hIn
    hcompat D c c' hc' w ε hε hball
  obtain ⟨BΦ, hBΦ⟩ := h3
  obtain ⟨lam, hlam, k₀, hlower⟩ := D.chartLower c hc' w hε hball
  set Star := limitRowStar Z φ R C M a hI hIn hcompat with hStar
  have hw : w ∈ lrstChartRegion₀ c c' Star := hball (Metric.mem_ball_self (by linarith))
  have hwt : w.1 ∈ c.times := interior_subset hw.1
  set d₀ := c.toSpaceTime (c'.symm w.2, ⟨w.1, hwt⟩) with hd₀
  have hKs : Metric.closedBall w ε ⊆ lrstChartRegion₀ c c' Star :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  set Kc := lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c' '' Metric.closedBall w ε
    with hKcdef
  have hKc : IsCompact Kc := (isCompact_closedBall w ε).image_of_continuousOn
    ((continuousOn_lrstRead_id c c' d₀).mono fun q hq =>
      ⟨interior_subset (hKs hq).1, (hKs hq).2.1⟩)
  have hKcs : Kc ⊆ Star := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((mem_lrstChartRegion₀_iff c c' d₀ _ q).1 (hKs hq)).2.2
  obtain ⟨η, hη, c₀, hc₀, hden⟩ := D.density_lower Kc hKc hKcs
  set Λ := lrgsfPartials c.dim with hΛ
  set Op := lrgsfOp (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))) with hOp
  set S := |BΦ| + |BG| with hSdef
  set K := (‖Λ‖ + ‖Op‖ + 1) * S with hKdef
  set lam' := lam / (‖lrgsfCoord c.dim‖ + 1) ^ 2 with hlam'
  have hlam'0 : 0 < lam' := by positivity
  have hS0 : 0 ≤ S := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hKa : ∀ a t : ℝ, 0 ≤ a → a ≤ ‖Λ‖ + ‖Op‖ + 1 → 0 ≤ t → t ≤ S → a * t ≤ K :=
    fun a t _ haK ht0 ht => mul_le_mul haK ht ht0 (by positivity)
  refine ⟨lrgsfBound K lam'⁻¹ c₀⁻¹, ?_⟩
  filter_upwards [hBG, hBΦ, hden, eventually_ge_atTop k₀] with k hGk hΦk hdk hk q hq
  have hq1 : q.1 ∈ c.times := interior_subset (hKs hq).1
  obtain ⟨hGc, hGb⟩ := hGk q hq
  obtain ⟨hΦc, hΦb⟩ := hΦk q hq
  set Φ := lrphKernelRead (Z (φ k)) (D.map k) c c' with hΦdef
  set G := lrsChartGram (Z (φ k)).S.base.metric (Z (φ k)).T
    (lrstRead (D.map k) (Z (φ k)).p c c') with hGdef
  have hform : lrgsGradSqFormula (Z (φ k)) (D.map k) c c' = fun y =>
      ⟪Λ (fderiv ℝ Φ y), Ring.inverse (Op (G y)) (Λ (fderiv ℝ Φ y))⟫ / Φ y ^ 2 := by
    funext y
    rw [lrgsGradSqFormula, lrgsDualSq_eq_inner]
    rfl
  rw [hform]
  have hdΦ : DifferentiableAt ℝ (fderiv ℝ Φ) q :=
    (hΦc.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hΦd : DifferentiableAt ℝ Φ q := hΦc.differentiableAt (by simp)
  have hGd : DifferentiableAt ℝ G q := hGc.differentiableAt (by simp)
  -- the derivative norms
  have nΦ1 : ‖fderiv ℝ Φ q‖ ≤ S := by
    have e : ‖fderiv ℝ Φ q‖ = ‖iteratedFDeriv ℝ 1 Φ q‖ := by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (x := q) (f := fderiv ℝ Φ)]
      exact norm_iteratedFDeriv_fderiv
    have := norm_nonneg (Φ q)
    have := norm_nonneg (iteratedFDeriv ℝ 2 Φ q)
    have := norm_nonneg (iteratedFDeriv ℝ 3 Φ q)
    have := le_abs_self BΦ
    have := abs_nonneg BG
    linarith
  have nΦ2 : ‖fderiv ℝ (fderiv ℝ Φ) q‖ ≤ S := by
    have e : ‖fderiv ℝ (fderiv ℝ Φ) q‖ = ‖iteratedFDeriv ℝ 2 Φ q‖ := by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (x := q) (f := fderiv ℝ (fderiv ℝ Φ))]
      exact norm_iteratedFDeriv_fderiv.trans norm_iteratedFDeriv_fderiv
    have := norm_nonneg (Φ q)
    have := norm_nonneg (iteratedFDeriv ℝ 1 Φ q)
    have := norm_nonneg (iteratedFDeriv ℝ 3 Φ q)
    have := le_abs_self BΦ
    have := abs_nonneg BG
    linarith
  have nG1 : ‖fderiv ℝ G q‖ ≤ S := by
    have e : ‖fderiv ℝ G q‖ = ‖iteratedFDeriv ℝ 1 G q‖ := by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (x := q) (f := fderiv ℝ G)]
      exact norm_iteratedFDeriv_fderiv
    have := norm_nonneg (iteratedFDeriv ℝ 2 G q)
    have := norm_nonneg (iteratedFDeriv ℝ 3 G q)
    have := le_abs_self BG
    have := abs_nonneg BΦ
    linarith
  -- coercivity of `G q`
  have hGq : G q = coefficientGramCLM (EuclideanSpace ℝ (Fin c.dim))
      (pullbackMetricCoefficients ((Z (φ k)).S.base.metric ((Z (φ k)).T + q.1))
        (lrstSliceRead (D.map k) c c' q.1 hq1) q.2) := by
    change coefficientGram (pullbackMetricCoefficients
      ((Z (φ k)).S.base.metric ((Z (φ k)).T + q.1))
      (fun z => lrstRead (D.map k) (Z (φ k)).p c c' (q.1, z))) q.2 = _
    rw [lrstRead_slice_eq _ _ c c' hq1]
    rfl
  have hcoer : ∀ u, lam' * ‖u‖ ^ 2 ≤ ⟪u, Op (G q) u⟫ := by
    intro u
    rw [hGq]
    exact lrgsf_coercive _ hlam (fun v => hlower k hk q
      (Metric.closedBall_subset_closedBall (by linarith) hq) hq1 v) u
  -- the kernel floor
  have hlow : c₀ ≤ Φ q := by
    have hx : lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c' q =
        c.toSpaceTime (c'.symm q.2, ⟨q.1, hq1⟩) := lrstRead_id_of_mem c c' d₀ hq1
    have h0 := hdk 0 ⟨by linarith, by linarith⟩ _ ⟨q, hq, rfl⟩
    rw [hx, add_zero] at h0
    change c₀ ≤ lrphKernelRead (Z (φ k)) (D.map k) c c' q
    unfold lrphKernelRead
    simp only [hq1, ↓reduceDIte]
    exact h0
  exact lrgsf_quotient_bound (A := fun y => Op (G y)) (v := fun y => Λ (fderiv ℝ Φ y))
    (Op.hasFDerivAt.comp q hGd.hasFDerivAt) (Λ.hasFDerivAt.comp q hdΦ.hasFDerivAt)
    hΦd.hasFDerivAt hlam'0 hc₀ hK0 hcoer hlow
    ((Λ.le_opNorm _).trans (hKa _ _ (norm_nonneg _) (by linarith [norm_nonneg Op])
      (norm_nonneg _) nΦ1))
    ((Λ.opNorm_comp_le _).trans (hKa _ _ (norm_nonneg _) (by linarith [norm_nonneg Op])
      (norm_nonneg _) nΦ2))
    ((Op.opNorm_comp_le _).trans (hKa _ _ (norm_nonneg _) (by linarith [norm_nonneg Λ])
      (norm_nonneg _) nG1))
    ((one_mul ‖fderiv ℝ Φ q‖).symm.le.trans (hKa _ _ zero_le_one
      (by linarith [norm_nonneg Λ, norm_nonneg Op]) (norm_nonneg _) nΦ1))

/-- **(G-2b) over (G-2b-id) alone.** -/
theorem limitRowGradSqChartReadC1_of_identity
    (hid : LimitRowGradSqChartIdentityStatement.{u} E) :
    LimitRowGradSqChartReadC1Statement.{u} E :=
  limitRowGradSqChartReadC1_of_children hid limitRowGradSqFormulaC1

end RicciFlow.Bamler.Structure
