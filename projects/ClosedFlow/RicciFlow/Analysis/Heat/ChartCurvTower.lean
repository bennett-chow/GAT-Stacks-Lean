/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.ChartRicciDerivativeGrowth
import DifferentialGeometry.Geometry.Connection.ChartBridge.TensorDerivative
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalIterCov
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Covariant
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Components
import DifferentialGeometry.Tensor.Coordinates.Field

/-! # The curvature tower in a local parametrization

## Main results

* `chartCurvTower`: `ChartCurvTowerStatement E`, proved. For `Φ : ℝ^d → M` smooth and
  immersive on an open `U` (`d = dim M`), the pulled back components
  `T_l = chartCurv h Φ l = Φ^* (∇^l Rm_h)` are smooth on `U`, and
  `∂_u T_l(v) = T_{l+1}(u, v) + ∑_r T_l(…, Γ(u, v_r), …)` with `Γ = christoffelVec` of the
  `1`-jet of `G = Φ^* h`.

The proof pulls `h` back to the open set `W = U` of `ℝ^d` (`localPullMetric`, `Φ|_W` is a
local diffeomorphism), where `∇^l Rm` is natural (`curvCovDeriv_localPull`, from
`iter_cov_localPullMetric`), so `T_l` is `∇^l Rm` of the pulled back metric in the identity
chart of `W`. There the foundation's chart formula `totalNabla0S_chartComponent` gives the
identity on basis vectors, with the chart Christoffel symbols, which agree with
`christoffelVec` (both are characterised by `G(Γ(u, w), x) = ½ (∂_u G(w, x) + ∂_w G(u, x) -
∂_x G(u, w))`). Multilinearity (`tower_ext`) gives the identity for all vectors, and smoothness
follows from the smoothness of the chart components (`contDiffAt_of_basis_apply`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology Manifold

namespace RicciFlow.Analysis.Heat.ChartRicciGrowth

open _root_.Manifold DifferentialGeometry Bundle DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Analysis.Heat.ChartCurvature
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Bamler.Structure.ChartScalar (chartBasisVecFiber_opens_model'
  extChartAt_opens_model_symm')

universe u uE

/-! ## Multilinear algebra -/

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- Two continuous multilinear forms which agree on all tuples of basis vectors are equal. -/
theorem cmm_ext_basis {n : ℕ} {ι : Type*} (b : Module.Basis ι ℝ V)
    {f g : ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℝ}
    (h : ∀ s : Fin n → ι, f (fun r => b (s r)) = g (fun r => b (s r))) : f = g := by
  have hfg : f.toMultilinearMap = g.toMultilinearMap :=
    Module.Basis.ext_multilinear (fun _ => b) h
  ext m
  exact congrArg (fun F : MultilinearMap ℝ (fun _ : Fin n => V) ℝ => F m) hfg

/-- The product `m ↦ ∏_r b^*_{s_r}(m_r)` of coordinate functionals. -/
def basisProd {n : ℕ} {ι : Type*} (b : Module.Basis ι ℝ V) (s : Fin n → ι) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
    fun r => LinearMap.toContinuousLinearMap (b.coord (s r))

/-- `basisProd b s` is the dual basis element: `1` on the tuple `b ∘ s`, `0` on other basis
tuples. -/
theorem basisProd_apply_basis {n : ℕ} {ι : Type*} [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (s t : Fin n → ι) : basisProd b s (fun r => b (t r)) = if s = t then 1 else 0 := by
  simp only [basisProd, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs with hst
  · subst hst
    simp
  · obtain ⟨r, hr⟩ : ∃ r, s r ≠ t r := Function.ne_iff.1 hst
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [Ne.symm hr])

/-- A continuous multilinear form is the combination of the coordinate products with its
values on basis tuples as coefficients. -/
theorem cmm_eq_sum_basisProd {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ V) (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℝ) :
    T = ∑ s : Fin n → ι, T (fun r => b (s r)) • basisProd b s := by
  classical
  refine cmm_ext_basis b fun t => ?_
  simp [basisProd_apply_basis]

/-- A family of multilinear forms is smooth at a point if all its values on basis tuples are. -/
theorem contDiffAt_of_basis_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {ι : Type*} [Finite ι] (b : Module.Basis ι ℝ V)
    {T : X → ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℝ} {y : X}
    (h : ∀ s : Fin n → ι, ContDiffAt ℝ ∞ (fun y => T y (fun r => b (s r))) y) :
    ContDiffAt ℝ ∞ T y := by
  classical
  have := Fintype.ofFinite ι
  have hT : T = fun y => ∑ s : Fin n → ι, T y (fun r => b (s r)) • basisProd b s :=
    funext fun y => cmm_eq_sum_basisProd b (T y)
  rw [hT]
  exact ContDiffAt.sum fun s _ => (h s).smul contDiffAt_const

omit [FiniteDimensional ℝ V] in
/-- **Extension from basis vectors.** If `D u v = T₁(u, v) + ∑_r T₀(…, Γ(u, v_r), …)` holds
for basis vectors `u, v_r`, it holds for all vectors, since both sides are multilinear. -/
theorem tower_ext {ι : Type*} [Finite ι] (b : Module.Basis ι ℝ V) {n : ℕ}
    (D : V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℝ)
    (T1 : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => V) ℝ)
    (T0 : ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℝ) (Γ : V →L[ℝ] V →L[ℝ] V)
    (hb : ∀ (i : ι) (s : Fin n → ι), D (b i) (fun r => b (s r)) =
      T1 (Fin.cons (b i) fun r => b (s r)) +
        ∑ r, T0 (Function.update (fun r => b (s r)) r (Γ (b i) (b (s r)))))
    (u : V) (v : Fin n → V) :
    D u v = T1 (Fin.cons u v) + ∑ r, T0 (Function.update v r (Γ u (v r))) := by
  classical
  have h1 : ∀ (s : Fin n → ι) (u : V), D u (fun r => b (s r)) =
      T1 (Fin.cons u fun r => b (s r)) +
        ∑ r, T0 (Function.update (fun r => b (s r)) r (Γ u (b (s r)))) := by
    intro s
    let L1 : V →L[ℝ] ℝ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => V) ℝ (fun r => b (s r))).comp D
    let L2 : V →L[ℝ] ℝ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => V) ℝ (fun r => b (s r))).comp
          T1.curryLeft +
        ∑ r, (T0.toContinuousLinearMap (fun r => b (s r)) r).comp (Γ.flip (b (s r)))
    have hL : L1 = L2 := by
      refine ContinuousLinearMap.coe_injective (b.ext fun i => ?_)
      simp [L1, L2, hb]
    intro u
    have := congrArg (fun L : V →L[ℝ] ℝ => L u) hL
    simpa [L1, L2] using this
  have hupd : ∀ (r : Fin n) (m : Fin n → V),
      (fun i => Function.update (fun _ => ContinuousLinearMap.id ℝ V) r (Γ u) i (m i)) =
        Function.update m r (Γ u (m r)) := by
    intro r m
    funext i
    by_cases hi : i = r
    · subst hi
      simp
    · simp [Function.update_of_ne hi]
  let C : ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℝ :=
    T1.curryLeft u + ∑ r, T0.compContinuousLinearMap
      (Function.update (fun _ => ContinuousLinearMap.id ℝ V) r (Γ u))
  have hC : ∀ m, C m = T1 (Fin.cons u m) + ∑ r, T0 (Function.update m r (Γ u (m r))) := by
    intro m
    simp only [C, _root_.add_apply, _root_.sum_apply,
      ContinuousMultilinearMap.curryLeft_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, hupd]
  have hD : D u = C := cmm_ext_basis b fun s => by rw [hC, h1]
  rw [hD, hC]

end Algebra

/-! ## The Christoffel vector -/

section Christoffel

variable {d : ℕ}

/-- `christoffelVec` is additive in its first vector (it is linear in `G1 u`). -/
theorem christoffelVec_add_left
    (G0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (G1 : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (u u' w : EuclideanSpace ℝ (Fin d)) :
    christoffelVec G0 G1 (u + u') w = christoffelVec G0 G1 u w + christoffelVec G0 G1 u' w := by
  simp only [christoffelVec, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  simp only [map_add, _root_.add_apply]
  ring

/-- `christoffelVec` is additive in its second vector. -/
theorem christoffelVec_add_right
    (G0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (G1 : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (u w w' : EuclideanSpace ℝ (Fin d)) :
    christoffelVec G0 G1 u (w + w') = christoffelVec G0 G1 u w + christoffelVec G0 G1 u w' := by
  simp only [christoffelVec, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  simp only [map_add, _root_.add_apply]
  ring

/-- `christoffelVec` is homogeneous in its first vector. -/
theorem christoffelVec_smul_left
    (G0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (G1 : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (t : ℝ) (u w : EuclideanSpace ℝ (Fin d)) :
    christoffelVec G0 G1 (t • u) w = t • christoffelVec G0 G1 u w := by
  simp only [christoffelVec, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  ring

/-- `christoffelVec` is homogeneous in its second vector. -/
theorem christoffelVec_smul_right
    (G0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (G1 : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (t : ℝ) (u w : EuclideanSpace ℝ (Fin d)) :
    christoffelVec G0 G1 u (t • w) = t • christoffelVec G0 G1 u w := by
  simp only [christoffelVec, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  ring

/-- `christoffelVec` as a continuous bilinear map. -/
def chrL (G0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (G1 : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => LinearMap.toContinuousLinearMap
        { toFun := fun w => christoffelVec G0 G1 u w
          map_add' := christoffelVec_add_right G0 G1 u
          map_smul' := fun t w => christoffelVec_smul_right G0 G1 t u w }
      map_add' := fun u u' => by
        ext w : 1
        simp [christoffelVec_add_left]
      map_smul' := fun t u => by
        ext w : 1
        simp [christoffelVec_smul_left] }

/-- `chrL G0 G1 u w = christoffelVec G0 G1 u w`, by definition. -/
@[simp]
theorem chrL_apply (G0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (G1 : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (u w : EuclideanSpace ℝ (Fin d)) : chrL G0 G1 u w = christoffelVec G0 G1 u w := rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- If `K` is a right inverse of the Gram matrix of a symmetric form `B` in a basis `f`, then
`B(∑_k (∑_l K_{kl} β_l) f_k, f_m) = β_m`. -/
theorem bilin_gramInv_sum_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Module.Basis ι ℝ V) (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    (K : Matrix ι ι ℝ) (hK : (Matrix.of fun a c => B (f a) (f c)) * K = 1) (β : ι → ℝ)
    (m : ι) : B (∑ k, (∑ l, K k l * β l) • f k) (f m) = β m := by
  calc B (∑ k, (∑ l, K k l * β l) • f k) (f m)
      = ∑ k, (∑ l, K k l * β l) * B (f k) (f m) := by
        simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    _ = ∑ k, ∑ l, B (f m) (f k) * K k l * β l := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hB]
        ring
    _ = ∑ l, (∑ k, B (f m) (f k) * K k l) * β l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ l, (1 : Matrix ι ι ℝ) m l * β l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        have := congrFun (congrFun hK m) l
        simpa [Matrix.mul_apply] using this
    _ = β m := by simp [Matrix.one_apply]

omit [FiniteDimensional ℝ V] in
/-- A positive definite form separates points through its values on a basis. -/
theorem eq_of_bilin_basis {ι : Type*} (f : Module.Basis ι ℝ V) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) {a b : V} (h : ∀ m, B a (f m) = B b (f m)) : a = b := by
  by_contra hab
  have hp := hpos (a - b) (sub_ne_zero.2 hab)
  have hz : B (a - b) = 0 :=
    ContinuousLinearMap.coe_injective (f.ext fun m => by simp [map_sub, h m])
  rw [hz] at hp
  simp at hp

/-- **The defining property of `christoffelVec`**: for `G` symmetric with invertible Gram
matrix, `G(Γ(u, w), x) = ½ (∂_u G(w, x) + ∂_w G(u, x) - ∂_x G(u, w))`. -/
theorem christoffelVec_spec
    (G0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (G1 : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (hsym : ∀ x y, G0 x y = G0 y x)
    (hdet : (Matrix.of fun a c => G0 (eb d a) (eb d c)).det ≠ 0)
    (u w x : EuclideanSpace ℝ (Fin d)) :
    G0 (christoffelVec G0 G1 u w) x = 1 / 2 * (G1 u w x + G1 w u x - G1 x u w) := by
  classical
  let f : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := (eb d).toBasis
  have hf : ∀ a, f a = eb d a := fun a => by simp [f]
  have hK : (Matrix.of fun a c => G0 (f a) (f c)) * gramInv G0 = 1 := by
    simp only [hf, gramInv]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
  have hΓ : christoffelVec G0 G1 u w = ∑ a, (∑ c, gramInv G0 a c *
      ((1 / 2 : ℝ) * (G1 u w (eb d c) + G1 w u (eb d c) - G1 (eb d c) u w))) • f a := by
    simp only [christoffelVec, hf, Finset.sum_smul]
  let R : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • (G1 u w + G1 w u - (G1.flip u).flip w)
  have hR : ∀ x, R x = 1 / 2 * (G1 u w x + G1 w u x - G1 x u w) := fun x => by
    simp [R]
  have hL : G0 (christoffelVec G0 G1 u w) = R := by
    refine ContinuousLinearMap.coe_injective (f.ext fun m => ?_)
    change G0 (christoffelVec G0 G1 u w) (f m) = R (f m)
    rw [hR, hΓ, bilin_gramInv_sum_apply f G0 hsym (gramInv G0) hK, hf]
  rw [hL, hR]

end Christoffel

/-! ## Naturality of the curvature tower -/

section Naturality

variable {d : ℕ} {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **Naturality of `∇^l Rm` under local diffeomorphisms**: for `f` a local diffeomorphism and
the pulled back metric `f^* h`, `∇^l Rm_{f^* h}(v) = ∇^l Rm_h(df v)`. By induction on `l`, from
`metricRm04At_localPullMetric` and `iter_cov_localPullMetric` (one covariant step). -/
theorem curvCovDeriv_localPull {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [T2Space N]
    [SigmaCompactSpace N]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : N → M)
    (hf : IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ f) :
    ∀ (l : ℕ) (x : N) (v : Fin (l + 4) → TangentSpace (𝓡 d) x),
      curvCovDeriv (I := 𝓡 d) (localPullMetric h f hf) l x v =
        curvCovDeriv (I := 𝓘(ℝ, E)) h l (f x) (fun i => mfderiv (𝓡 d) 𝓘(ℝ, E) f x (v i)) := by
  intro l
  induction l with
  | zero =>
      intro x v
      rw [show curvCovDeriv (I := 𝓡 d) (localPullMetric h f hf) 0 =
          metricRm04 (I := 𝓡 d) (localPullMetric h f hf) from rfl,
        show curvCovDeriv (I := 𝓘(ℝ, E)) h 0 = metricRm04 (I := 𝓘(ℝ, E)) h from rfl,
        metricRm04_apply, metricRm04_apply]
      exact DifferentialGeometry.Geometry.Tensor.metricRm04At_localPullMetric h f hf x v
  | succ l ih =>
      intro x v
      rw [curvCovDeriv_succ, curvCovDeriv_succ, curvStep_eq_covStep, curvStep_eq_covStep]
      exact DifferentialGeometry.Geometry.Tensor.iter_cov_localPullMetric h f hf
        (curvCovDeriv (I := 𝓡 d) (localPullMetric h f hf) l) (curvCovDeriv h l) ih 1 x v

/-- `∇^{l+1} Rm` realises the total covariant derivative of `∇^l Rm` (as for `iterCov`). -/
theorem curvCovDeriv_realizes {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [T2Space N]
    [SigmaCompactSpace N] (g : SmoothRiemannianMetric (𝓡 d) N) (l : ℕ) :
    TotalNabla0SRealizes (𝕜 := ℝ) (I := 𝓡 d) (M := N) (l + 4) (metricCov (I := 𝓡 d) g)
      (curvCovDeriv (I := 𝓡 d) g l) (curvCovDeriv (I := 𝓡 d) g (l + 1)) := by
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally (I := 𝓡 d)
      (E := EuclideanSpace ℝ (Fin d)) (M := N) (leviCivitaConnectionOfMetric (I := 𝓡 d) g)
      (∞ : WithTop ℕ∞) :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally (I := 𝓡 d) (M := N) g
  intro X x slots
  rw [curvCovDeriv_succ, curvStep_eq_covStep, covStep_apply]
  exact totalNabla0S_realizes (𝕜 := ℝ) (I := 𝓡 d) (M := N) (l + 4)
    (leviCivitaConnectionOfMetric (I := 𝓡 d) g) (curvCovDeriv (I := 𝓡 d) g l)
    (totalNabla0S_regularity (I := 𝓡 d) (M := N) (l + 4)
      (leviCivitaConnectionOfMetric (I := 𝓡 d) g) hcov (curvCovDeriv (I := 𝓡 d) g l))
    X x slots

end Naturality

/-! ## The tower -/

section Tower

/-- The derivative of an entry of a family of bilinear forms. -/
theorem fderiv_bilin_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {G : X → Y →L[ℝ] Y →L[ℝ] ℝ} {y : X}
    (hG : DifferentiableAt ℝ G y) (a b : Y) (u : X) :
    fderiv ℝ (fun y' => G y' a b) y u = fderiv ℝ G y u a b := by
  let L : (Y →L[ℝ] Y →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ b).comp (ContinuousLinearMap.apply ℝ (Y →L[ℝ] ℝ) a)
  have h1 : (fun y' => G y' a b) = L ∘ G := rfl
  rw [h1, (L.hasFDerivAt.comp y hG.hasFDerivAt).fderiv]
  rfl

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The curvature tower in a parametrization** (`ChartCurvTowerStatement E`), proved. -/
theorem chartCurvTower : ChartCurvTowerStatement.{u} E := by
  intro d M _ _ _ _ _ h Φ U hd hU hΦ hinj l
  classical
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  let W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hU⟩
  have : LocallyCompactSpace W := hU.locallyCompactSpace
  let Ψ : W → M := fun x => Φ x
  have hΨ : ContMDiff (𝓡 d) 𝓘(ℝ, E) ∞ Ψ :=
    hΦ.comp_contMDiff contMDiff_subtype_val (fun x => x.2)
  have hdΨ (x : W) (v : EuclideanSpace ℝ (Fin d)) :
      mfderiv (𝓡 d) 𝓘(ℝ, E) Ψ x v = mfderiv (𝓡 d) 𝓘(ℝ, E) Φ x v := by
    have hΦx : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) Φ (x : EuclideanSpace ℝ (Fin d)) :=
      ((hΦ x x.2).contMDiffAt (hU.mem_nhds x.2)).mdifferentiableAt (by simp)
    have hval : MDifferentiableAt (𝓡 d) (𝓡 d)
        (Subtype.val : W → EuclideanSpace ℝ (Fin d)) x :=
      (contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
    have hc := mfderiv_comp x hΦx hval
    change mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ ∘ Subtype.val) x v = _
    rw [hc]
    change mfderiv (𝓡 d) 𝓘(ℝ, E) Φ x (mfderiv (𝓡 d) (𝓡 d) Subtype.val x v) = _
    rw [DifferentialGeometry.mfderiv_subtype_val_apply (I := 𝓡 d) W x v]
  have hloc : IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ Ψ :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv Ψ hΨ
      (fun x v v' hvv => hinj x x.2 ((hdΨ x v).symm.trans (hvv.trans (hdΨ x v')))) hdim
  let h' := DifferentialGeometry.localPullMetric h Ψ hloc
  set f := chartModelBasis (EuclideanSpace ℝ (Fin d)) with hf
  have hnat : ∀ (k : ℕ) (q : W) (m : Fin (k + 4) → EuclideanSpace ℝ (Fin d)),
      curvCovDeriv (I := 𝓡 d) h' k q m = chartCurv h Φ k (q : EuclideanSpace ℝ (Fin d)) m := by
    intro k q m
    rw [curvCovDeriv_localPull h Ψ hloc k q m]
    change _ = curvCovDeriv (I := 𝓘(ℝ, E)) h k (Φ q)
      fun i => mfderiv (𝓡 d) 𝓘(ℝ, E) Φ q (m i)
    simp only [hdΨ]
    rfl
  have hcomp : ∀ (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ U) (k : ℕ)
      (s : Fin (k + 4) → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))),
      (fun y' => chartCurv h Φ k y' (fun r => f (s r))) =ᶠ[𝓝 y]
        fun y' => curvCovDeriv (I := 𝓡 d) h' k ((extChartAt (𝓡 d) (⟨y, hy⟩ : W)).symm y')
          (fun r => f (s r)) := by
    intro y hy k s
    have ht : (extChartAt (𝓡 d) (⟨y, hy⟩ : W)).target ∈ 𝓝 y :=
      extChartAt_target_mem_nhds (I := 𝓡 d) (⟨y, hy⟩ : W)
    filter_upwards [ht] with y' hy'
    rw [hnat, extChartAt_opens_model_symm' W _ hy']
  have hsmooth : ∀ k, ∀ y ∈ U, ContDiffAt ℝ ∞ (chartCurv h Φ k) y := by
    intro k y hy
    refine contDiffAt_of_basis_apply f fun s => ?_
    have ht : (extChartAt (𝓡 d) (⟨y, hy⟩ : W)).target ∈ 𝓝 y :=
      extChartAt_target_mem_nhds (I := 𝓡 d) (⟨y, hy⟩ : W)
    have hc := tensor_field_chart_components_contDiffOn (I := 𝓡 d)
      (curvCovDeriv (I := 𝓡 d) h' k) (⟨y, hy⟩ : W) (subset_refl _) s
    simp only [chartBasisVecFiber_opens_model' W, ← hf] at hc
    exact (hc.contDiffAt ht).congr_of_eventuallyEq (hcomp y hy k s)
  refine ⟨fun y hy => (hsmooth l y hy).contDiffWithinAt, ?_⟩
  intro y hy u v
  set G := pullbackMetricCoefficients h Φ with hGdef
  have hGc : ContDiffOn ℝ ∞ G U := contDiffOn_pullback_metric_coefficients h hU hΦ
  have hGd : DifferentiableAt ℝ G y :=
    (hGc.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hTd : DifferentiableAt ℝ (chartCurv h Φ l) y :=
    (hsmooth l y hy).differentiableAt (by simp)
  have hsym : ∀ a b, G y a b = G y b a := fun a b => h.symm _ _ _
  have hpos : ∀ x, x ≠ 0 → 0 < G y x x := fun x hx =>
    pullbackMetricCoefficients_pos h (hinj y hy) hx
  have hdet : (Matrix.of fun a c => G y (eb d a) (eb d c)).det ≠ 0 := by
    have := det_gram_ne_zero (eb d).toBasis (G y) hpos
    simpa using this
  have hG1sym : ∀ w a b, fderiv ℝ G y w a b = fderiv ℝ G y w b a := by
    intro w a b
    rw [← fderiv_bilin_apply hGd, ← fderiv_bilin_apply hGd,
      show (fun y' => G y' a b) = fun y' => G y' b a from funext fun y' => h.symm _ _ _]
  let p : W := ⟨y, hy⟩
  have hpe : extChartAt (𝓡 d) p p = y := rfl
  have hsy : (extChartAt (𝓡 d) p).symm y = p := extChartAt_to_inv (I := 𝓡 d) p
  have ht : (extChartAt (𝓡 d) p).target ∈ 𝓝 y := extChartAt_target_mem_nhds (I := 𝓡 d) p
  have hgood : p ∈ chartLeviCivitaGoodSet (I := 𝓡 d) p := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := 𝓡 d) p]
    exact mem_extChartAt_source p
  have hgram (z : W) (a c : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
      chartGramMatrix h' p z a c = G (z : EuclideanSpace ℝ (Fin d)) (f a) (f c) := by
    rw [chartGramMatrix_apply, chartBasisVecFiber_opens_model' W p z a,
      chartBasisVecFiber_opens_model' W p z c]
    refine (DifferentialGeometry.localPullMetric_inner h Ψ hloc z _ _).trans ?_
    rw [hdΨ, hdΨ]
    rfl
  have hgramE : ∀ a c, chartGramOnE (I := 𝓡 d) h' p a c =ᶠ[𝓝 y]
      fun y' => G y' (f a) (f c) := by
    intro a c
    filter_upwards [ht] with y' hy'
    rw [chartGramOnE_def, hgram, extChartAt_opens_model_symm' W p hy']
  have hpd : ∀ a b c, partialDeriv a (chartGramOnE (I := 𝓡 d) h' p b c) y =
      fderiv ℝ G y (f a) (f b) (f c) := by
    intro a b c
    unfold partialDeriv
    rw [(hgramE b c).fderiv_eq, fderiv_bilin_apply hGd]
  have hCH : ∀ i j, ∑ k, chartChristoffel (I := 𝓡 d) h' p i j k y • f k =
      christoffelVec (G y) (fderiv ℝ G y) (f i) (f j) := by
    intro i j
    refine eq_of_bilin_basis f (G y) hpos fun m => ?_
    rw [christoffelVec_spec (G y) (fderiv ℝ G y) hsym hdet]
    have hK : (Matrix.of fun a c => G y (f a) (f c)) *
        chartInvGramMatrix (I := 𝓡 d) h' p ((extChartAt (𝓡 d) p).symm y) = 1 := by
      rw [hsy]
      have := chartGramMatrix_mul_chartInvGramMatrix (I := 𝓡 d) h' p (x := p)
        (FiberBundle.mem_baseSet_trivializationAt' p)
      convert this using 2
      ext a c
      rw [Matrix.of_apply, hgram p a c]
    have hrw : ∑ k, chartChristoffel (I := 𝓡 d) h' p i j k y • f k =
        ∑ k, (∑ l, chartInvGramMatrix (I := 𝓡 d) h' p ((extChartAt (𝓡 d) p).symm y) k l *
          ((1 / 2 : ℝ) * (partialDeriv i (chartGramOnE (I := 𝓡 d) h' p l j) y +
            partialDeriv j (chartGramOnE (I := 𝓡 d) h' p l i) y -
            partialDeriv l (chartGramOnE (I := 𝓡 d) h' p i j) y))) • f k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [chartChristoffel_def, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hrw, bilin_gramInv_sum_apply f (G y) hsym _ hK, hpd, hpd, hpd]
    linarith [hG1sym (f i) (f m) (f j), hG1sym (f j) (f m) (f i)]
  have hb : ∀ (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))))
      (s : Fin (l + 4) → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))),
      fderiv ℝ (chartCurv h Φ l) y (f i) (fun r => f (s r)) =
        chartCurv h Φ (l + 1) y (Fin.cons (f i) fun r => f (s r)) +
          ∑ r, chartCurv h Φ l y (Function.update (fun r => f (s r)) r
            (chrL (G y) (fderiv ℝ G y) (f i) (f (s r)))) := by
    intro i s
    have hstep := totalNabla0S_chartComponent h' (curvCovDeriv (I := 𝓡 d) h' l)
      (curvCovDeriv (I := 𝓡 d) h' (l + 1)) (curvCovDeriv_realizes h' l) p hgood i s
    rw [hpe] at hstep
    simp only [chartBasisVecFiber_opens_model' W, ← hf] at hstep
    have hL : fderiv ℝ (chartCurv h Φ l) y (f i) (fun r => f (s r)) =
        fderiv ℝ (fun y' => chartCurv h Φ l y' (fun r => f (s r))) y (f i) := by
      rw [fderiv_continuousMultilinear_apply_const hTd]
      rfl
    have hupd : ∀ r k, (fun s' => f (Function.update s r k s')) =
        Function.update (fun r => f (s r)) r (f k) := by
      intro r k
      funext s'
      by_cases hs' : s' = r
      · subst hs'
        simp
      · simp [Function.update_of_ne hs']
    have hsum : ∀ r, ∑ k, chartChristoffel (I := 𝓡 d) h' p i (s r) k y *
        chartCurv h Φ l y (fun s' => f (Function.update s r k s')) =
          chartCurv h Φ l y (Function.update (fun r => f (s r)) r
            (chrL (G y) (fderiv ℝ G y) (f i) (f (s r)))) := by
      intro r
      rw [chrL_apply, ← hCH i (s r)]
      simp only [hupd]
      calc ∑ k, chartChristoffel (I := 𝓡 d) h' p i (s r) k y *
            chartCurv h Φ l y (Function.update (fun r => f (s r)) r (f k))
          = ∑ k, chartCurv h Φ l y (Function.update (fun r => f (s r)) r
              (chartChristoffel (I := 𝓡 d) h' p i (s r) k y • f k)) :=
            Finset.sum_congr rfl fun k _ => by
              rw [ContinuousMultilinearMap.map_update_smul, smul_eq_mul]
        _ = _ := ((chartCurv h Φ l y).toMultilinearMap.map_update_sum Finset.univ r
            (fun k => chartChristoffel (I := 𝓡 d) h' p i (s r) k y • f k)
            (fun r => f (s r))).symm
    have h2 := (eq_sub_iff_add_eq.1 hstep).symm
    rw [hL, (hcomp y hy l s).fderiv_eq, h2]
    congr 1
    · exact hnat (l + 1) p _
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [← hsum r]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hnat l p]
  have := tower_ext f (fderiv ℝ (chartCurv h Φ l) y) (chartCurv h Φ (l + 1) y)
    (chartCurv h Φ l y) (chrL (G y) (fderiv ℝ G y)) hb u v
  simpa only [chrL_apply] using this

end Tower

end RicciFlow.Analysis.Heat.ChartRicciGrowth
