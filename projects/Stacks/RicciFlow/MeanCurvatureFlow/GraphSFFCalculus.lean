/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeanCurvatureFlow.GraphSecondFundamentalForm
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The second fundamental form of a graph: the calculus half

Source: *The second fundamental form of a graph*, Mean Curvature Flow, Smooth flows,
ricciflow.org/threetheorems/mean-curvature-flow/curvature/graph.html, section "Result".

Let `D` and `V` be finite-dimensional real inner product spaces and let `u : D → V` be `C²`
near `z`. The graph map is `X(y) = (y, u y)`, with values in `E = D ⊕ V` carrying the
Euclidean product norm, that is `WithLp 2 (D × V)`. Write `B = Du(z)`, `Bᵀ` for its adjoint and
`q = (I + B Bᵀ)⁻¹`. We use the extrinsic description of the second fundamental form: `A(v, w)`
is the normal part of the second derivative, `A(v, w) = Π (D²X(z)(v, w))`, where `Π` is the
orthogonal projection onto the normal space `(range DX(z))ᗮ`. The results are:

* `fderiv_fderiv_graph`: `D²X(z)(v, w) = (0, D²u(z)(v, w))`, because the first component of
  `X` is linear.
* `range_fderiv_graph`: the tangent space `range DX(z)` is the graph `{(p, B p)}` of `B`.
* `secondFundamentalForm_graph`: `A(v, w) = Π (0, D²u(v, w)) = (-Bᵀ q uᵥ_w, q uᵥ_w)`.
* `normSq_secondFundamentalForm_graph`: in an orthonormal basis `bᵢ` of `D` the induced metric
  is `gᵢⱼ = ⟨bᵢ, (I + BᵀB) bⱼ⟩`, and with `a = g⁻¹` we get
  `|A|² = a^{ip} a^{jl} ⟨uᵢⱼ, q u_{pl}⟩`.
* `secondFundamentalForm_graph_center`: where `Du(z) = 0`, `A = (0, D²u(z))`, the induced
  metric is the identity, and the mean curvature vector `H = g^{ij} A(bᵢ, bⱼ)` is `(0, Δu(z))`.

The linear algebra (the formula for `Π (0, v)` and `⟨Π (0, v), Π (0, w)⟩ = ⟨v, q w⟩`) is in
`RicciFlow.MeanCurvatureFlow.GraphSecondFundamentalForm`.
-/

namespace RicciFlow.MeanCurvatureFlow.GraphSFFCalculus

open RicciFlow.MeanCurvatureFlow.GraphSecondFundamentalForm

section Calculus

variable {D V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- **First derivative of a graph.** If `u` is differentiable at `y`, the graph map
`X(y) = (y, u y)` into `D ⊕₂ V` has derivative `DX(y) p = (p, Du(y) p)`. -/
theorem hasFDerivAt_graph {u : D → V} {y : D} (hu : DifferentiableAt ℝ u y) :
    HasFDerivAt (fun y => WithLp.toLp 2 (y, u y))
      (((WithLp.prodContinuousLinearEquiv 2 ℝ D V).symm : D × V →L[ℝ] WithLp 2 (D × V)) ∘L
        (ContinuousLinearMap.id ℝ D).prod (fderiv ℝ u y)) y :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ D V).symm.hasFDerivAt.comp y
    ((hasFDerivAt_id y).prodMk hu.hasFDerivAt)

/-- The derivative of the graph map applied to a vector: `DX(y) p = (p, Du(y) p)`. -/
theorem fderiv_graph_apply {u : D → V} {y : D} (hu : DifferentiableAt ℝ u y) (p : D) :
    fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) y p = WithLp.toLp 2 (p, fderiv ℝ u y p) := by
  rw [(hasFDerivAt_graph hu).fderiv]
  rfl

/-- **Second derivative of a graph.** If `u` is `C²` at `z`, the graph map
`X(y) = (y, u y)` into `D ⊕₂ V` has second derivative `D²X(z)(v, w) = (0, D²u(z)(v, w))`.
The first component `y ↦ y` is linear, so its second derivative vanishes. The `C²` hypothesis
makes `u` differentiable near `z` (so `DX(y) p = (p, Du(y) p)` near `z`) and makes `Du`
differentiable at `z`. -/
theorem fderiv_fderiv_graph (u : D → V) (z : D) (hu : ContDiffAt ℝ 2 u z) (v w : D) :
    fderiv ℝ (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y))) z v w =
      WithLp.toLp 2 ((0 : D), fderiv ℝ (fderiv ℝ u) z v w) := by
  have hev : ∀ᶠ y in nhds z, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have hdd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) one_add_one_eq_two.le).differentiableAt (by simp)
  let E : D × V →L[ℝ] WithLp 2 (D × V) := (WithLp.prodContinuousLinearEquiv 2 ℝ D V).symm
  let Ψ := ContinuousLinearMap.compL ℝ D V (WithLp 2 (D × V)) (E ∘L ContinuousLinearMap.inr ℝ D V)
  let K : D →L[ℝ] WithLp 2 (D × V) := E ∘L ContinuousLinearMap.inl ℝ D V
  have heq : fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) =ᶠ[nhds z]
      fun y => K + Ψ (fderiv ℝ u y) := by
    filter_upwards [hev] with y hy
    refine ContinuousLinearMap.ext fun p => ?_
    rw [fderiv_graph_apply hy]
    simp [K, Ψ, E, ← WithLp.toLp_add]
  have hG : HasFDerivAt (fun y => K + Ψ (fderiv ℝ u y)) (Ψ ∘L fderiv ℝ (fderiv ℝ u) z) z :=
    (Ψ.hasFDerivAt.comp z hdd.hasFDerivAt).const_add K
  rw [heq.fderiv_eq, hG.fderiv]
  simp [Ψ, E]

/-- **Tangent space of a graph.** If `u` is differentiable at `z`, the range of the derivative
of `X(y) = (y, u y)` is the graph `{(p, Du(z) p) : p ∈ D}` of `Du(z)`, transported to
`WithLp 2 (D × V)`. This is the subspace whose orthogonal complement is used in
`GraphSecondFundamentalForm.normalProjection_vertical`. -/
theorem range_fderiv_graph (u : D → V) (z : D) (hu : DifferentiableAt ℝ u z) :
    LinearMap.range (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z).toLinearMap =
      (LinearMap.graph (fderiv ℝ u z : D →ₗ[ℝ] V)).comap
        (WithLp.linearEquiv 2 ℝ (D × V)).toLinearMap := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    change (WithLp.ofLp (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z p)).2 =
      fderiv ℝ u z (WithLp.ofLp (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z p)).1
    rw [fderiv_graph_apply hu]
  · intro h
    change (WithLp.ofLp x).2 = fderiv ℝ u z (WithLp.ofLp x).1 at h
    refine ⟨(WithLp.ofLp x).1, ?_⟩
    change fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z (WithLp.ofLp x).1 = x
    rw [fderiv_graph_apply hu, ← h]

end Calculus

variable {D V : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Orthogonal projections onto the complements of equal subspaces agree. This is a transport
lemma: rewriting the subspace directly inside `Kᗮ.starProjection` is blocked by the
instance argument, which depends on `K`. -/
theorem starProjection_orthogonal_congr {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {K K' : Submodule ℝ W} (h : K = K')
    (x : W) : Kᗮ.starProjection x = K'ᗮ.starProjection x := by
  subst h
  rfl

/-- **Second fundamental form of a graph.** Let `u` be `C²` at `z`, `X(y) = (y, u y)`, and let
`Π` be the orthogonal projection of `D ⊕₂ V` onto the normal space `(range DX(z))ᗮ`. The
second fundamental form `A(v, w) = Π (D²X(z)(v, w))` equals `Π (0, D²u(z)(v, w))`, and,
with `B = Du(z)` and `q = (I + B Bᵀ)⁻¹`,
`A(v, w) = (-Bᵀ q D²u(z)(v, w), q D²u(z)(v, w))`. The first identity uses
`fderiv_fderiv_graph`; the second uses `range_fderiv_graph` (differentiability of `u` at `z`
comes from `C²`) and the projection formula `normalProjection_vertical`. -/
theorem secondFundamentalForm_graph (u : D → V) (z : D) (hu : ContDiffAt ℝ 2 u z) (v w : D) :
    (LinearMap.range (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z).toLinearMap)ᗮ.starProjection
        (fderiv ℝ (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y))) z v w) =
      (LinearMap.range (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z).toLinearMap)ᗮ.starProjection
        (WithLp.toLp 2 ((0 : D), fderiv ℝ (fderiv ℝ u) z v w)) ∧
    (LinearMap.range (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z).toLinearMap)ᗮ.starProjection
        (fderiv ℝ (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y))) z v w) =
      WithLp.toLp 2
        (-(ContinuousLinearMap.adjoint (fderiv ℝ u z)
            (Ring.inverse (1 + fderiv ℝ u z ∘L ContinuousLinearMap.adjoint (fderiv ℝ u z))
              (fderiv ℝ (fderiv ℝ u) z v w))),
          Ring.inverse (1 + fderiv ℝ u z ∘L ContinuousLinearMap.adjoint (fderiv ℝ u z))
            (fderiv ℝ (fderiv ℝ u) z v w)) := by
  have hd : DifferentiableAt ℝ u z := hu.differentiableAt (by simp)
  constructor
  · rw [fderiv_fderiv_graph u z hu]
  · rw [fderiv_fderiv_graph u z hu,
      starProjection_orthogonal_congr (range_fderiv_graph u z hd), normalProjection_vertical]

/-- **Norm squared of the second fundamental form of a graph.** Let `b` be an orthonormal basis
of `D`, `B = Du(z)`, and `g` the induced metric, the Gram matrix
`gᵢⱼ = ⟨DX(z) bᵢ, DX(z) bⱼ⟩`. Then `gᵢⱼ = ⟨bᵢ, (I + BᵀB) bⱼ⟩`, so `a = g⁻¹` is the matrix of
`(I + BᵀB)⁻¹`, and
`|A|² = Σ a^{ip} a^{jl} ⟨A(bᵢ, bⱼ), A(b_p, b_l)⟩ = Σ a^{ip} a^{jl} ⟨uᵢⱼ, q u_{pl}⟩`
with `uᵢⱼ = D²u(z)(bᵢ, bⱼ)` and `q = (I + B Bᵀ)⁻¹`. The second identity is
`secondFundamentalForm_graph` together with `inner_normalProjection_vertical`: only one factor
`q` survives in the inner product of two projected vertical vectors. -/
theorem normSq_secondFundamentalForm_graph {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : D → V) (z : D) (hu : ContDiffAt ℝ 2 u z) (b : OrthonormalBasis ι ℝ D) :
    (Matrix.of fun i j => inner ℝ (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z (b i))
        (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z (b j))) =
      Matrix.of (fun i j => inner ℝ (b i)
        ((1 + ContinuousLinearMap.adjoint (fderiv ℝ u z) ∘L fderiv ℝ u z) (b j))) ∧
    (∑ i, ∑ j, ∑ p, ∑ l,
        (Matrix.of fun i j => inner ℝ (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z (b i))
          (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z (b j)))⁻¹ i p *
        (Matrix.of fun i j => inner ℝ (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z (b i))
          (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z (b j)))⁻¹ j l *
        inner ℝ
          (Submodule.starProjection
            (LinearMap.range (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z).toLinearMap)ᗮ
            (fderiv ℝ (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y))) z (b i) (b j)))
          (Submodule.starProjection
            (LinearMap.range (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z).toLinearMap)ᗮ
            (fderiv ℝ (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y))) z (b p) (b l)))) =
      ∑ i, ∑ j, ∑ p, ∑ l,
        (Matrix.of fun i j => inner ℝ (b i)
          ((1 + ContinuousLinearMap.adjoint (fderiv ℝ u z) ∘L fderiv ℝ u z) (b j)))⁻¹ i p *
        (Matrix.of fun i j => inner ℝ (b i)
          ((1 + ContinuousLinearMap.adjoint (fderiv ℝ u z) ∘L fderiv ℝ u z) (b j)))⁻¹ j l *
        inner ℝ (fderiv ℝ (fderiv ℝ u) z (b i) (b j))
          (Ring.inverse (1 + fderiv ℝ u z ∘L ContinuousLinearMap.adjoint (fderiv ℝ u z))
            (fderiv ℝ (fderiv ℝ u) z (b p) (b l))) := by
  have hd : DifferentiableAt ℝ u z := hu.differentiableAt (by simp)
  have hG : (Matrix.of fun i j => inner ℝ (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z (b i))
        (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z (b j))) =
      Matrix.of (fun i j => inner ℝ (b i)
        ((1 + ContinuousLinearMap.adjoint (fderiv ℝ u z) ∘L fderiv ℝ u z) (b j))) := by
    ext i j
    simp only [Matrix.of_apply, fderiv_graph_apply hd, WithLp.prod_inner_apply,
      add_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right]
  refine ⟨hG, ?_⟩
  rw [hG]
  simp only [fderiv_fderiv_graph u z hu,
    starProjection_orthogonal_congr (range_fderiv_graph u z hd), inner_normalProjection_vertical]

/-- **At the center of a graph chart.** If `u` is `C²` at `z` and `Du(z) = 0`, then for every
orthonormal basis `b` of `D`:
* `A(v, w) = (0, D²u(z)(v, w))`: the projection fixes vertical vectors when `B = 0`
  (`normalProjection_vertical_of_eq_zero`);
* the induced metric `gᵢⱼ = ⟨DX(z) bᵢ, DX(z) bⱼ⟩` is the identity matrix;
* the mean curvature vector `H = Σ g^{ij} A(bᵢ, bⱼ)` (a trace, not a mean) equals
  `(0, Δu(z))`, where `Δu(z) = Σᵢ D²u(z)(bᵢ, bᵢ)`. -/
theorem secondFundamentalForm_graph_center {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : D → V) (z : D) (hu : ContDiffAt ℝ 2 u z) (hB : fderiv ℝ u z = 0)
    (b : OrthonormalBasis ι ℝ D) :
    (∀ v w : D,
      (LinearMap.range (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z).toLinearMap)ᗮ.starProjection
          (fderiv ℝ (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y))) z v w) =
        WithLp.toLp 2 ((0 : D), fderiv ℝ (fderiv ℝ u) z v w)) ∧
    (Matrix.of fun i j => inner ℝ (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z (b i))
        (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z (b j))) = 1 ∧
    ∑ i, ∑ j,
        (Matrix.of fun i j => inner ℝ (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z (b i))
          (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z (b j)))⁻¹ i j •
        (LinearMap.range (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z).toLinearMap)ᗮ.starProjection
          (fderiv ℝ (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y))) z (b i) (b j)) =
      WithLp.toLp 2 ((0 : D), ∑ i, fderiv ℝ (fderiv ℝ u) z (b i) (b i)) := by
  have hd : DifferentiableAt ℝ u z := hu.differentiableAt (by simp)
  have hA : ∀ v w : D,
      (LinearMap.range (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z).toLinearMap)ᗮ.starProjection
          (fderiv ℝ (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y))) z v w) =
        WithLp.toLp 2 ((0 : D), fderiv ℝ (fderiv ℝ u) z v w) := by
    intro v w
    rw [fderiv_fderiv_graph u z hu, starProjection_orthogonal_congr (range_fderiv_graph u z hd)]
    exact normalProjection_vertical_of_eq_zero _ hB _
  have hg : (Matrix.of fun i j => inner ℝ (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z (b i))
      (fderiv ℝ (fun y => WithLp.toLp 2 (y, u y)) z (b j))) = 1 := by
    ext i j
    rw [Matrix.of_apply, fderiv_graph_apply hd, fderiv_graph_apply hd, WithLp.prod_inner_apply,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp, hB]
    simp [Matrix.one_apply, orthonormal_iff_ite.mp b.orthonormal]
  refine ⟨hA, hg, ?_⟩
  rw [hg, inv_one]
  have hsum := map_sum (((WithLp.prodContinuousLinearEquiv 2 ℝ D V).symm :
      D × V →L[ℝ] WithLp 2 (D × V)) ∘L ContinuousLinearMap.inr ℝ D V)
    (fun i => fderiv ℝ (fderiv ℝ u) z (b i) (b i)) Finset.univ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hsum
  simp only [hA, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  exact hsum.symm

end RicciFlow.MeanCurvatureFlow.GraphSFFCalculus
