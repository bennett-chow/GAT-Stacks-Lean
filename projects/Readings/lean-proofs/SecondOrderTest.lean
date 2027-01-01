/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Positive

/-! # The necessary second-order test at an interior maximum

Let `E` be a real normed space, let `f : E → ℝ`, and let `x` be a local maximum of `f`.
If `f` is twice differentiable at `x`, then

* the first derivative vanishes: `Df(x) = 0`;
* the second derivative is negative semidefinite: `D²f(x)(v, v) ≤ 0` for every `v ∈ E`.

Consequently, for every positive semidefinite matrix `A = (aᵢⱼ)` and every finite family of
vectors `e₁, …, eₖ`, the contraction `Σᵢⱼ aᵢⱼ D²f(x)(eᵢ, eⱼ)` is `≤ 0`. Taking `A = I` and an
orthonormal basis gives the flat Laplacian: `Δf(x) ≤ 0`. At a local minimum all the signs
reverse. These are the pointwise facts behind every maximum principle; see
ricciflow.org, `threetheorems/foundations/starting-and-continuing-flow/#spatial-derivative-tests`,
`harmonic-functions/comparison.html#support` and `heat-balls/maximum.html#hessian`.

Mathlib contains the first-order test (`IsLocalMax.fderiv_eq_zero`) and the *sufficient*
second-derivative test in one variable (`isLocalMax_of_deriv_deriv_neg`), but not the
*necessary* second-order condition proved here.

**Proof.** In one variable, suppose `f` has a local maximum at `a`, `f'` is the derivative of
`f` near `a`, and `f'` has derivative `c` at `a`. Then `f'(a) = 0`. If `c > 0`, Mathlib's
sufficient test makes `a` also a local minimum, so `f` is constant near `a`, hence `f' = 0` near
`a` and `c = 0`, a contradiction. In several variables, restrict `f` to the line
`t ↦ f(x + t v)`. Its first derivative is `t ↦ Df(x + t v) v`, and the derivative of that at
`t = 0` is `D²f(x)(v, v)`; the one-variable case gives `D²f(x)(v, v) ≤ 0`. For the trace, write
`A = Σₖ wₖ wₖᵀ` (spectral theorem) so that `Σᵢⱼ aᵢⱼ D²f(x)(eᵢ, eⱼ) = Σₖ D²f(x)(uₖ, uₖ)` with
`uₖ = Σᵢ (wₖ)ᵢ eᵢ`; only bilinearity of `D²f(x)` is used, not its symmetry.

**Conventions.** The second derivative is written `fderiv ℝ (fderiv ℝ f) x v w`, Mathlib's
derivative of the derivative, evaluated first at `v` and then at `w`. It is a continuous
bilinear map, so linearity in each slot is available by `map_add` and `map_smul`, and it is
what the chain rule along a line produces. It agrees with `iteratedFDeriv ℝ 2 f x ![v, w]`
(`iteratedFDeriv_two_apply`), the form in which Mathlib writes the Laplacian.
-/

namespace RicciFlow.Analysis.SecondOrderTest

open Filter Topology

/-! ### One variable -/

/-- **Necessary second-order test in one variable, maximum version.**
Let `f : ℝ → ℝ` have a local maximum at `a`. Suppose `f'` is the derivative of `f` at every
point near `a` (hypothesis `hf`) and `f'` itself has derivative `c` at `a` (hypothesis `hf'`),
so `c` is the second derivative `f''(a)`. Then `f'(a) = 0` and `c ≤ 0`.

The hypotheses are stated with `HasDerivAt` rather than `deriv`, so that no junk value of `deriv`
can enter. Only the derivative of `f'` *at the point* `a` is required, not continuity of `f'`. -/
theorem real_secondOrderTest_of_isLocalMax {f f' : ℝ → ℝ} {a c : ℝ} (hmax : IsLocalMax f a)
    (hf : ∀ᶠ t in 𝓝 a, HasDerivAt f (f' t) t) (hf' : HasDerivAt f' c a) :
    f' a = 0 ∧ c ≤ 0 := by
  have h0 : f' a = 0 := hmax.hasDerivAt_eq_zero hf.self_of_nhds
  refine ⟨h0, ?_⟩
  by_contra! hc
  -- `deriv f` agrees with `f'` near `a`, so `deriv (deriv f) a = c > 0`.
  have hd : deriv f =ᶠ[𝓝 a] f' := hf.mono fun t ht => ht.deriv
  -- Mathlib's sufficient test then makes `a` a local minimum as well.
  have hmin : IsLocalMin f a := by
    refine isLocalMin_of_deriv_deriv_pos ?_ ?_ hf.self_of_nhds.continuousAt
    · rw [hd.deriv_eq, hf'.deriv]
      exact hc
    · rw [hd.self_of_nhds, h0]
  -- A local maximum that is also a local minimum: `f` is constant near `a`.
  have hconst : ∀ᶠ t in 𝓝 a, f t = f a :=
    (hmax.and hmin).mono fun t ht => le_antisymm ht.1 ht.2
  -- Hence `f' = 0` near `a`, and its derivative at `a` is `0`, contradicting `c > 0`.
  have hzero : f' =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [hconst.eventually_nhds, hf] with t ht hft
    exact hft.unique ((hasDerivAt_const t (f a)).congr_of_eventuallyEq ht)
  have h0' : HasDerivAt f' 0 a := (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq hzero
  exact hc.ne' (hf'.unique h0')

/-- **Necessary second-order test in one variable, minimum version.**
If `f : ℝ → ℝ` has a local minimum at `a`, `f'` is the derivative of `f` near `a`, and `f'` has
derivative `c` at `a`, then `f'(a) = 0` and `c ≥ 0`. This is the maximum version applied to `-f`,
whose derivatives are `-f'` and `-c`. -/
theorem real_secondOrderTest_of_isLocalMin {f f' : ℝ → ℝ} {a c : ℝ} (hmin : IsLocalMin f a)
    (hf : ∀ᶠ t in 𝓝 a, HasDerivAt f (f' t) t) (hf' : HasDerivAt f' c a) :
    f' a = 0 ∧ 0 ≤ c := by
  have h := real_secondOrderTest_of_isLocalMax (f := fun t => -f t) (f' := fun t => -f' t)
    hmin.neg (hf.mono fun t ht => ht.neg) hf'.neg
  exact ⟨neg_eq_zero.mp h.1, neg_nonpos.mp h.2⟩

/-! ### Several variables, along a line -/

/-- **The second derivative at a local maximum is negative semidefinite.**
Let `E` be a real normed space (no finite dimension needed) and `f : E → ℝ` with a local maximum
at `x`. Assume `f` is differentiable at every point near `x` (hypothesis `hf`) and its derivative
`fderiv ℝ f` is differentiable at `x` (hypothesis `hf2`); this is "twice differentiable at `x`",
weaker than `C²`. Then `D²f(x)(v, v) ≤ 0` for every direction `v`, where
`D²f(x)(v, w) = fderiv ℝ (fderiv ℝ f) x v w`.

Proof: `g(t) = f(x + t v)` has a local maximum at `0`; `hf` gives `g'(t) = Df(x + t v) v` near `0`
and `hf2` gives `g''(0) = D²f(x)(v, v)`. Apply `real_secondOrderTest_of_isLocalMax`. -/
theorem fderiv_fderiv_apply_self_nonpos_of_isLocalMax {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x : E} (hmax : IsLocalMax f x)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hf2 : DifferentiableAt ℝ (fderiv ℝ f) x)
    (v : E) : fderiv ℝ (fderiv ℝ f) x v v ≤ 0 := by
  -- The line through `x` in direction `v`.
  let γ : ℝ → E := fun t => x + t • v
  have hγ : ∀ t, HasDerivAt γ v t := fun t => by
    have := ((hasDerivAt_id t).smul_const v).const_add x
    rwa [one_smul] at this
  have hγ0 : γ 0 = x := by simp [γ]
  have hγc : Tendsto γ (𝓝 0) (𝓝 x) := by
    simpa [hγ0] using (hγ 0).continuousAt.tendsto
  refine (real_secondOrderTest_of_isLocalMax (f := f ∘ γ)
    (f' := fun t => fderiv ℝ f (γ t) v) (a := 0) ?_ ?_ ?_).2
  · -- `f ∘ γ` has a local maximum at `0`.
    exact (hγ0 ▸ hmax).comp_continuous (hγ 0).continuousAt
  · -- First derivative along the line (chain rule, using `hf` near `x`).
    filter_upwards [hγc.eventually hf] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (hγ t)
  · -- Second derivative at `0` (chain rule for `Df ∘ γ` using `hf2`, then evaluation at `v`).
    have h1 : HasDerivAt (fun t => fderiv ℝ f (γ t)) (fderiv ℝ (fderiv ℝ f) x v) 0 := by
      have hx : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (γ 0) := by
        rw [hγ0]
        exact hf2.hasFDerivAt
      exact hx.comp_hasDerivAt 0 (hγ 0)
    simpa using h1.clm_apply (hasDerivAt_const 0 v)

/-- The second derivative of `-f` is minus the second derivative of `f`. No differentiability
is needed: both sides use Mathlib's convention that `fderiv` of a non-differentiable map is `0`. -/
theorem fderiv_fderiv_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ)
    (x : E) : fderiv ℝ (fderiv ℝ fun y => -f y) x = -fderiv ℝ (fderiv ℝ f) x := by
  have h : fderiv ℝ (fun y => -f y) = fun y => -fderiv ℝ f y := funext fun _ => fderiv_fun_neg
  rw [h, fderiv_fun_neg]

/-- **The second derivative at a local minimum is positive semidefinite.**
Same hypotheses as `fderiv_fderiv_apply_self_nonpos_of_isLocalMax`, with `IsLocalMin f x`;
the conclusion is `D²f(x)(v, v) ≥ 0`. Proof: apply the maximum version to `-f`. -/
theorem fderiv_fderiv_apply_self_nonneg_of_isLocalMin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x : E} (hmin : IsLocalMin f x)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hf2 : DifferentiableAt ℝ (fderiv ℝ f) x)
    (v : E) : 0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  have h2 : DifferentiableAt ℝ (fderiv ℝ fun y => -f y) x := by
    have h : fderiv ℝ (fun y => -f y) = fun y => -fderiv ℝ f y :=
      funext fun _ => fderiv_fun_neg
    rw [h]
    exact hf2.neg
  have h := fderiv_fderiv_apply_self_nonpos_of_isLocalMax hmin.neg
    (hf.mono fun y hy => hy.neg) h2 v
  rw [fderiv_fderiv_neg] at h
  simpa using h

/-! ### The `C²` form -/

/-- A function that is `C²` at `x` is differentiable near `x`, and its derivative is
differentiable at `x`. These are the two hypotheses of
`fderiv_fderiv_apply_self_nonpos_of_isLocalMax`. -/
theorem twiceDifferentiable_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (fderiv ℝ f) x :=
  ⟨(hf.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp),
    (hf.fderiv_right_succ (n := 1)).differentiableAt (by simp)⟩

/-- **Second-order test at a local maximum, `C²` form.**
If `f : E → ℝ` is `C²` at `x` (`ContDiffAt ℝ 2 f x`) and has a local maximum at `x`, then the
first derivative vanishes, `Df(x) = 0`, and the second derivative is negative semidefinite:
`D²f(x)(v, v) = iteratedFDeriv ℝ 2 f x ![v, v] ≤ 0` for every `v`. -/
theorem secondOrderTest_of_isLocalMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x) :
    fderiv ℝ f x = 0 ∧ ∀ v : E, iteratedFDeriv ℝ 2 f x ![v, v] ≤ 0 := by
  obtain ⟨h1, h2⟩ := twiceDifferentiable_of_contDiffAt hf
  refine ⟨hmax.fderiv_eq_zero, fun v => ?_⟩
  rw [iteratedFDeriv_two_apply]
  exact fderiv_fderiv_apply_self_nonpos_of_isLocalMax hmax h1 h2 v

/-- **Second-order test at a local minimum, `C²` form.**
If `f` is `C²` at `x` with a local minimum there, then `Df(x) = 0` and
`iteratedFDeriv ℝ 2 f x ![v, v] ≥ 0` for every `v`. -/
theorem secondOrderTest_of_isLocalMin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hmin : IsLocalMin f x) :
    fderiv ℝ f x = 0 ∧ ∀ v : E, 0 ≤ iteratedFDeriv ℝ 2 f x ![v, v] := by
  obtain ⟨h1, h2⟩ := twiceDifferentiable_of_contDiffAt hf
  refine ⟨hmin.fderiv_eq_zero, fun v => ?_⟩
  rw [iteratedFDeriv_two_apply]
  exact fderiv_fderiv_apply_self_nonneg_of_isLocalMin hmin h1 h2 v

/-! ### Contraction with a positive semidefinite matrix -/

/-- **Rewriting a positive semidefinite contraction as a sum of diagonal values.**
Let `B : E →L[ℝ] E →L[ℝ] ℝ` be any continuous bilinear form (not necessarily symmetric),
`A` a positive semidefinite real `ι × ι` matrix and `e : ι → E` a finite family of vectors. Then
`Σᵢⱼ aᵢⱼ B(eᵢ, eⱼ) = Σₖ B(uₖ, uₖ)` for some finite family `u`. Proof: by
`Matrix.posSemidef_iff_eq_sum_vecMulVec`, `A = Σₖ wₖ wₖᵀ`; take `uₖ = Σᵢ (wₖ)ᵢ eᵢ` and expand
`B(uₖ, uₖ)` by bilinearity. -/
theorem exists_sum_mul_eq_sum_apply_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (B : E →L[ℝ] E →L[ℝ] ℝ) {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (e : ι → E) : ∃ (m : ℕ) (u : Fin m → E),
      ∑ i, ∑ j, A i j * B (e i) (e j) = ∑ k, B (u k) (u k) := by
  obtain ⟨m, w, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  refine ⟨m, fun k => ∑ i, w k i • e i, ?_⟩
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, star_trivial, map_sum, map_smul,
    FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  -- Both sides are triple sums over `(k, i, j)`; bring them to the order `k, i, j`.
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, k]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Contraction of the second derivative at a local maximum with a positive semidefinite
matrix.** Let `f` be `C²` at `x` with a local maximum there, `A = (aᵢⱼ)` a positive
semidefinite real matrix, and `e : ι → E` any finite family of vectors (for instance a basis).
Then `Σᵢⱼ aᵢⱼ D²f(x)(eᵢ, eⱼ) ≤ 0`. With `A = g⁻¹` the inverse of a Gram matrix this is
`g^{ij} ∂ᵢ∂ⱼ f(x) ≤ 0`, the trace form used in maximum principles. -/
theorem sum_mul_fderiv_fderiv_nonpos_of_isLocalMax {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} [Fintype ι] {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hmax : IsLocalMax f x) {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (e : ι → E) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) x (e i) (e j) ≤ 0 := by
  obtain ⟨h1, h2⟩ := twiceDifferentiable_of_contDiffAt hf
  obtain ⟨m, u, hu⟩ := exists_sum_mul_eq_sum_apply_self (fderiv ℝ (fderiv ℝ f) x) hA e
  rw [hu]
  exact Finset.sum_nonpos fun k _ =>
    fderiv_fderiv_apply_self_nonpos_of_isLocalMax hmax h1 h2 (u k)

/-- **Contraction of the second derivative at a local minimum with a positive semidefinite
matrix.** If `f` is `C²` at `x` with a local minimum there, then `Σᵢⱼ aᵢⱼ D²f(x)(eᵢ, eⱼ) ≥ 0`
for every positive semidefinite `A` and every finite family `e`. -/
theorem sum_mul_fderiv_fderiv_nonneg_of_isLocalMin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} [Fintype ι] {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hmin : IsLocalMin f x) {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (e : ι → E) :
    0 ≤ ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) x (e i) (e j) := by
  obtain ⟨h1, h2⟩ := twiceDifferentiable_of_contDiffAt hf
  obtain ⟨m, u, hu⟩ := exists_sum_mul_eq_sum_apply_self (fderiv ℝ (fderiv ℝ f) x) hA e
  rw [hu]
  exact Finset.sum_nonneg fun k _ =>
    fderiv_fderiv_apply_self_nonneg_of_isLocalMin hmin h1 h2 (u k)

/-! ### The flat Laplacian -/

/-- **The Laplacian at a local maximum is nonpositive.**
`E` is a finite-dimensional real inner product space and `Δ f` is Mathlib's Laplacian
`Laplacian.laplacian f`, equal to `Σᵢ D²f(x)(bᵢ, bᵢ)` for any orthonormal basis `(bᵢ)`
(`InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis`; positive sign convention,
so `Δ(‖·‖²) = 2 dim E`). If `f` is `C²` at `x` with a local maximum there, `Δ f x ≤ 0`. -/
theorem laplacian_nonpos_of_isLocalMax {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x) : Laplacian.laplacian f x ≤ 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact Finset.sum_nonpos fun i _ => (secondOrderTest_of_isLocalMax hf hmax).2 _

/-- **The Laplacian at a local minimum is nonnegative.** If `f` is `C²` at `x` on a
finite-dimensional real inner product space and has a local minimum at `x`, then `Δ f x ≥ 0`. -/
theorem laplacian_nonneg_of_isLocalMin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hmin : IsLocalMin f x) : 0 ≤ Laplacian.laplacian f x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact Finset.sum_nonneg fun i _ => (secondOrderTest_of_isLocalMin hf hmin).2 _

/-! ### Coordinates on `ℝⁿ` -/

/-- **Flat Laplacian in coordinates at a local maximum.** On `ℝⁿ = EuclideanSpace ℝ (Fin n)`
with standard basis `eᵢ = EuclideanSpace.single i 1`, write `∂ᵢ∂ⱼ f(x) = D²f(x)(eᵢ, eⱼ)`. If `f`
is `C²` at `x` with a local maximum there, then `Σᵢ ∂ᵢ∂ᵢ f(x) ≤ 0`. -/
theorem euclidean_sum_fderiv_fderiv_nonpos_of_isLocalMax {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x) :
    ∑ i, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) ≤ 0 := by
  obtain ⟨h1, h2⟩ := twiceDifferentiable_of_contDiffAt hf
  exact Finset.sum_nonpos fun i _ => fderiv_fderiv_apply_self_nonpos_of_isLocalMax hmax h1 h2 _

/-- **Flat Laplacian in coordinates at a local minimum.** With the notation of
`euclidean_sum_fderiv_fderiv_nonpos_of_isLocalMax`, if `f` is `C²` at `x` with a local minimum
there, then `Σᵢ ∂ᵢ∂ᵢ f(x) ≥ 0`. -/
theorem euclidean_sum_fderiv_fderiv_nonneg_of_isLocalMin {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hmin : IsLocalMin f x) :
    0 ≤ ∑ i, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  obtain ⟨h1, h2⟩ := twiceDifferentiable_of_contDiffAt hf
  exact Finset.sum_nonneg fun i _ => fderiv_fderiv_apply_self_nonneg_of_isLocalMin hmin h1 h2 _

/-- **Coordinate trace with a positive semidefinite matrix at a local maximum.** On `ℝⁿ`, if `f`
is `C²` at `x` with a local maximum there and `A = (aᵢⱼ)` is positive semidefinite, then
`Σᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ f(x) ≤ 0`. -/
theorem euclidean_sum_mul_fderiv_fderiv_nonpos_of_isLocalMax {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) :
    ∑ i, ∑ j, A i j *
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ 0 :=
  sum_mul_fderiv_fderiv_nonpos_of_isLocalMax hf hmax hA fun i => EuclideanSpace.single i 1

/-- **Coordinate trace with a positive semidefinite matrix at a local minimum.** On `ℝⁿ`, if `f`
is `C²` at `x` with a local minimum there and `A` is positive semidefinite, then
`Σᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ f(x) ≥ 0`. -/
theorem euclidean_sum_mul_fderiv_fderiv_nonneg_of_isLocalMin {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hmin : IsLocalMin f x) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) :
    0 ≤ ∑ i, ∑ j, A i j *
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  sum_mul_fderiv_fderiv_nonneg_of_isLocalMin hf hmin hA fun i => EuclideanSpace.single i 1

end RicciFlow.Analysis.SecondOrderTest
