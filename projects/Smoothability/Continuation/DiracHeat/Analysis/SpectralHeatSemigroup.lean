import Continuation.DiracHeat.Analysis.HilbertDiagonal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Complex-linear spectral heat semigroups

Nonnegative rates and an actual Hilbert basis construct a contraction
semigroup over the original real or complex field. Time is nonnegative by
type. Strong continuity includes time zero and needs no heat-trace summability.
The subsequent energy specialization supplies the basis from the same compact
resolvent; an arbitrary basis here is not a geometric spectral identification.
-/

noncomputable section

open scoped Topology NNReal

namespace HilbertBasis

variable {ι 𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private theorem heat_weight_bound (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    (t : ℝ≥0) (i : ι) : ‖(Real.exp (-rate i * t) : 𝕜)‖ ≤ 1 := by
  rw [RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hrate i)) t.2)

/-- The heat operator with multiplier `exp (-rate * t)` on the given Hilbert basis. -/
def spectralHeat (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (t : ℝ≥0) : H →L[𝕜] H :=
  b.boundedDiagonal (fun i => (Real.exp (-rate i * t) : 𝕜)) zero_le_one
    (heat_weight_bound rate hrate t)

/-- Every coefficient evolves by the specified real exponential. -/
theorem spectralHeat_repr (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (t : ℝ≥0) (x : H) (i : ι) :
    b.repr (b.spectralHeat rate hrate t x) i =
      (Real.exp (-rate i * t) : 𝕜) * b.repr x i :=
  b.boundedDiagonal_repr _ _ _ x i

/-- The same original basis vectors are heat eigenvectors. -/
theorem spectralHeat_apply_basis (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (t : ℝ≥0) (i : ι) :
    b.spectralHeat rate hrate t (b i) = (Real.exp (-rate i * t) : 𝕜) • b i :=
  b.boundedDiagonal_apply_basis _ _ _ i

/-- Each spectral heat operator is a contraction. -/
theorem spectralHeat_norm_le (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (t : ℝ≥0) :
    ‖b.spectralHeat rate hrate t‖ ≤ 1 :=
  b.boundedDiagonal_norm_le _ _ _

/-- The constructed heat operator is the identity at time zero. -/
theorem spectralHeat_zero (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) : b.spectralHeat rate hrate 0 = ContinuousLinearMap.id 𝕜 H := by
  apply b.continuousLinearMap_ext
  intro i
  simp [spectralHeat_apply_basis]

/-- The constructed operators obey the semigroup law. -/
theorem spectralHeat_add (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (t s : ℝ≥0) :
    b.spectralHeat rate hrate (t + s) =
      (b.spectralHeat rate hrate t).comp (b.spectralHeat rate hrate s) := by
  apply b.continuousLinearMap_ext
  intro i
  simp only [ContinuousLinearMap.comp_apply, spectralHeat_apply_basis,
    map_smul, smul_smul, NNReal.coe_add, mul_add, Real.exp_add, RCLike.ofReal_mul]
  rw [mul_comm]

/-- Strong continuity holds for every vector at every nonnegative time,
including the initial time. It does not assert norm continuity at zero. -/
theorem spectralHeat_continuous (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (x : H) :
    Continuous (fun t : ℝ≥0 => b.spectralHeat rate hrate t x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply b.tendsto_boundedDiagonal
    (fun (s : ℝ≥0) i => (Real.exp (-rate i * s) : 𝕜))
    (fun i => (Real.exp (-rate i * t) : 𝕜)) zero_le_one
    (heat_weight_bound rate hrate) (heat_weight_bound rate hrate t)
  intro i
  have hc : Continuous (fun s : ℝ≥0 => (Real.exp (-rate i * s) : 𝕜)) := by fun_prop
  exact hc.tendsto t

/-- The spectral series converges to the constructed operator in the Hilbert norm. -/
theorem spectralHeat_hasSum (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (t : ℝ≥0) (x : H) :
    HasSum (fun i => ((Real.exp (-rate i * t) : 𝕜) * b.repr x i) • b i)
      (b.spectralHeat rate hrate t x) := by
  simpa only [spectralHeat_repr] using b.hasSum_repr (b.spectralHeat rate hrate t x)

/-- Real heat weights make the same complex-linear heat operator Hermitian. -/
theorem spectralHeat_isSymmetric [CompleteSpace H]
    (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (t : ℝ≥0) :
    (b.spectralHeat rate hrate t).toLinearMap.IsSymmetric :=
  b.boundedDiagonal_isSymmetric _ _ _ (fun _ => RCLike.conj_ofReal _)

/-- Positivity follows from the half-time factorization of the same semigroup. -/
theorem spectralHeat_isPositive [CompleteSpace H]
    (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (t : ℝ≥0) :
    (b.spectralHeat rate hrate t).IsPositive := by
  have hp := ContinuousLinearMap.isPositive_adjoint_comp_self (b.spectralHeat rate hrate (t / 2))
  rw [(b.spectralHeat_isSymmetric rate hrate (t / 2)).clm_adjoint_eq,
    ← spectralHeat_add, add_halves] at hp
  exact hp

/-- A heat operator has no kernel: all its diagonal weights are strictly positive. -/
theorem spectralHeat_injective (b : HilbertBasis ι 𝕜 H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (t : ℝ≥0) :
    Function.Injective (b.spectralHeat rate hrate t) := by
  intro x y hxy
  apply b.repr.injective
  ext i
  have he := congrArg (fun v => b.repr v i) hxy
  simp only [spectralHeat_repr] at he
  exact mul_left_cancel₀ (RCLike.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) he

end HilbertBasis
