import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Bounded diagonal operators on real or complex Hilbert spaces

The operator is constructed in the original Hilbert space using its Hilbert
basis and Mathlib's uniformly bounded `lp.mapCLM`. It is linear over the
original scalar field. The coefficient law, rather than an arbitrary map
with a proposed name, identifies the construction.
-/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace HilbertBasis

variable {ι 𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The bounded diagonal operator with the specified coefficients in `b`. -/
def boundedDiagonal (b : HilbertBasis ι 𝕜 H) (a : ι → 𝕜)
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C) : H →L[𝕜] H :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lp.mapCLM 2 (fun i => a i • ContinuousLinearMap.id 𝕜 𝕜) hC
      (fun i => by
        simpa only [norm_smul, ContinuousLinearMap.norm_id, mul_one] using ha i)).comp
      b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The defining coordinate law holds for every vector, not only basis vectors. -/
theorem boundedDiagonal_repr (b : HilbertBasis ι 𝕜 H) (a : ι → 𝕜)
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C) (x : H) (i : ι) :
    b.repr (b.boundedDiagonal a hC ha x) i = a i * b.repr x i := by
  simp [boundedDiagonal]

/-- The construction satisfies its supplied uniform norm bound. -/
theorem boundedDiagonal_norm_le (b : HilbertBasis ι 𝕜 H) (a : ι → 𝕜)
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C) :
    ‖b.boundedDiagonal a hC ha‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  change ‖b.repr.symm ((lp.mapCLM 2
    (fun i => a i • ContinuousLinearMap.id 𝕜 𝕜) hC (fun i => by
        simpa only [norm_smul, ContinuousLinearMap.norm_id, mul_one] using ha i)) (b.repr x))‖ ≤ _
  rw [b.repr.symm.norm_map]
  exact ((lp.mapCLM 2 (fun i => a i • ContinuousLinearMap.id 𝕜 𝕜)
    hC (fun i => by
        simpa only [norm_smul, ContinuousLinearMap.norm_id, mul_one] using ha i)).le_of_opNorm_le
      (lp.norm_mapCLM_le _ _ _ _) _).trans_eq (by rw [b.repr.norm_map])

/-- A diagonal operator acts by its coefficient on each original basis vector. -/
theorem boundedDiagonal_apply_basis (b : HilbertBasis ι 𝕜 H) (a : ι → 𝕜)
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C) (i : ι) :
    b.boundedDiagonal a hC ha (b i) = a i • b i := by
  classical
  apply b.repr.injective
  ext j
  rw [boundedDiagonal_repr]
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [b.repr_self]
  by_cases hji : j = i
  · subst j; simp
  · simp [lp.single_apply, hji]

/-- A continuous linear map is determined by its values on a Hilbert basis. -/
theorem continuousLinearMap_ext (b : HilbertBasis ι 𝕜 H)
    {T U : H →L[𝕜] H} (h : ∀ i, T (b i) = U (b i)) : T = U := by
  apply ContinuousLinearMap.ext
  intro x
  exact ((b.hasSum_repr x).mapL T).unique
    (by simpa only [map_smul, h] using (b.hasSum_repr x).mapL U)

/-- The coefficient law characterizes this construction among bounded maps. -/
theorem boundedDiagonal_unique (b : HilbertBasis ι 𝕜 H) (a : ι → 𝕜)
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C) (T : H →L[𝕜] H)
    (hT : ∀ i, T (b i) = a i • b i) : T = b.boundedDiagonal a hC ha :=
  b.continuousLinearMap_ext (fun i => (hT i).trans
    (b.boundedDiagonal_apply_basis a hC ha i).symm)

/-- Real diagonal coefficients make the constructed bounded operator Hermitian. -/
theorem boundedDiagonal_isSymmetric [CompleteSpace H]
    (b : HilbertBasis ι 𝕜 H) (a : ι → 𝕜)
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C)
    (hreal : ∀ i, starRingEnd 𝕜 (a i) = a i) :
    (b.boundedDiagonal a hC ha).toLinearMap.IsSymmetric := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  change (b.boundedDiagonal a hC ha).adjoint = b.boundedDiagonal a hC ha
  apply b.continuousLinearMap_ext
  intro i
  apply ext_inner_right 𝕜
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left, boundedDiagonal_apply_basis,
    inner_smul_left, hreal]
  simpa only [b.repr_apply_apply] using b.boundedDiagonal_repr a hC ha x i

/-- Parseval as a real nonnegative sum, including for a complex Hilbert basis. -/
theorem hasSum_norm_sq_repr (b : HilbertBasis ι 𝕜 H) (x : H) :
    HasSum (fun i => ‖b.repr x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)

/-- The exact norm of a diagonal output is a weighted Parseval sum. -/
theorem boundedDiagonal_norm_sq (b : HilbertBasis ι 𝕜 H) (a : ι → 𝕜)
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C) (x : H) :
    ‖b.boundedDiagonal a hC ha x‖ ^ 2 =
      ∑' i, ‖a i‖ ^ 2 * ‖b.repr x i‖ ^ 2 := by
  simpa only [boundedDiagonal_repr, norm_mul, mul_pow] using
    (b.hasSum_norm_sq_repr (b.boundedDiagonal a hC ha x)).tsum_eq.symm

/-- Uniformly bounded diagonal coefficients converging individually give
strong convergence on every vector. Operator-norm convergence is not assumed. -/
theorem tendsto_boundedDiagonal {α : Type*} {l : Filter α}
    (b : HilbertBasis ι 𝕜 H) (a : α → ι → 𝕜) (a₀ : ι → 𝕜)
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ t i, ‖a t i‖ ≤ C)
    (ha₀ : ∀ i, ‖a₀ i‖ ≤ C)
    (hlim : ∀ i, Tendsto (fun t => a t i) l (𝓝 (a₀ i))) (x : H) :
    Tendsto (fun t => b.boundedDiagonal (a t) hC (ha t) x) l
      (𝓝 (b.boundedDiagonal a₀ hC ha₀ x)) := by
  let δ := fun t => b.boundedDiagonal (a t) hC (ha t) x -
    b.boundedDiagonal a₀ hC ha₀ x
  have hrepr (t : α) (i : ι) :
      b.repr (δ t) i = (a t i - a₀ i) * b.repr x i := by
    simp only [δ, map_sub, lp.coeFn_sub, Pi.sub_apply, boundedDiagonal_repr, sub_mul]
  have hs := (b.hasSum_norm_sq_repr x).summable.mul_left ((2 * C) ^ 2)
  have hsum : Tendsto (fun t => ∑' i, ‖a t i - a₀ i‖ ^ 2 * ‖b.repr x i‖ ^ 2)
      l (𝓝 0) := by
    have hp (i : ι) : Tendsto
        (fun t => ‖a t i - a₀ i‖ ^ 2 * ‖b.repr x i‖ ^ 2) l (𝓝 0) := by
      simpa using (((hlim i).sub_const (a₀ i)).norm.pow 2).mul_const (‖b.repr x i‖ ^ 2)
    have hb (t : α) (i : ι) :
        ‖‖a t i - a₀ i‖ ^ 2 * ‖b.repr x i‖ ^ 2‖ ≤
          (2 * C) ^ 2 * ‖b.repr x i‖ ^ 2 := by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_sub_le _ _).trans (by linarith [ha t i, ha₀ i])
    simpa using tendsto_tsum_of_dominated_convergence hs hp
      (Eventually.of_forall hb)
  have he (t : α) : ‖δ t‖ ^ 2 =
      ∑' i, ‖a t i - a₀ i‖ ^ 2 * ‖b.repr x i‖ ^ 2 := by
    simpa only [hrepr, norm_mul, mul_pow] using (b.hasSum_norm_sq_repr (δ t)).tsum_eq.symm
  have hn : Tendsto (fun t => ‖δ t‖ ^ 2) l (𝓝 0) := by
    simpa only [he] using hsum
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hn
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm,
    Real.sqrt_zero, dist_eq_norm, δ] using hroot

end HilbertBasis
