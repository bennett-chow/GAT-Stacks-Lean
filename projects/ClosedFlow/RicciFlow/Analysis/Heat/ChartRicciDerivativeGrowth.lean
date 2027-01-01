/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.HamiltonChartChildren

/-! # Coordinate derivatives of the Ricci tensor (Hamilton 1995, Lemma 2.4)

## Main results

* `chartRicciDerivativeGrowth_of_children`: `ChartRicciDerivativeGrowthStatement E` over three
  children.
  - `ChartCurvTowerStatement E` (geometric): the pulled back components
    `chartCurv h Φ l y = Φ^* (∇^l Rm_h)` are smooth, and `∂_u T_l = T_{l+1}(u, ·) + Γ(u) * T_l`
    with `Γ` the Christoffel symbols of `G = Φ^* h` (`christoffelVec`).
  - `ChartRicciContractionStatement E` (geometric): `Rc(v, w) = G^{ac} T_0(e_a, v, w, e_c)`;
    proved, `chartRicciContraction`.
  - `TowerRicciGrowthStatement` (Euclidean calculus): these identities on an open set, with the
    pointwise bounds at `z`, give `‖∂^k Rc(z)‖ ≤ C (1 + ‖∂^k G(z)‖)`.
  `chartRicciDerivativeGrowth_of_tower`: the same over the tower and Euclidean children only.
  Proved here: the neighbourhood of `z` on which `Φ` is immersive (from the ellipticity at `z`
  and the continuity of `G`) and the bounds `|T_l(z)(v)| ≤ B ∏ |v_a|_G`
  (from `curv_apply_le`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology Manifold

namespace RicciFlow.Analysis.Heat.ChartRicciGrowth

open _root_.Manifold DifferentialGeometry Bundle DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Analysis.Heat.ChartCurvature
open RicciFlow.Analysis.Heat.HamiltonChart

universe u uE

/-! ## Coordinate objects on `ℝ^d` -/

section Coord

variable {d : ℕ}

/-- The standard basis of `ℝ^d`. -/
abbrev eb (d : ℕ) : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  EuclideanSpace.basisFun (Fin d) ℝ

/-- The inverse Gram matrix `G^{ac}` of a bilinear form in the standard basis. -/
def gramInv (G0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.of fun a c => G0 (eb d a) (eb d c))⁻¹

/-- The Christoffel vector `Γ(u, w)` of a `1`-jet `(G, ∂G)`: the vector with
`G(Γ(u, w), x) = ½ (∂_u G(w, x) + ∂_w G(u, x) - ∂_x G(u, w))` (for `G` nondegenerate). -/
def christoffelVec (G0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (G1 : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (u w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ a, ∑ c, (gramInv G0 a c *
    ((1 / 2 : ℝ) * (G1 u w (eb d c) + G1 w u (eb d c) - G1 (eb d c) u w))) • eb d a

end Coord

/-! ## The pulled back curvature tower -/

section Tower

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {E} in
/-- The components `Φ^* (∇^l Rm_h)` at `y`: the `(l + 4)`-form
`v ↦ ∇^l Rm_h(dΦ_y v_0, …, dΦ_y v_{l+3})` on `ℝ^d`. -/
def chartCurv {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → M) (l : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (l + 4) => EuclideanSpace ℝ (Fin d)) ℝ :=
  (curvCovDeriv (I := 𝓘(ℝ, E)) h l (Φ y) :
      ContinuousMultilinearMap ℝ (fun _ : Fin (l + 4) => E) ℝ).compContinuousLinearMap
    fun _ => mfderiv (𝓡 d) 𝓘(ℝ, E) Φ y

/-- **Child (the curvature tower in a parametrization).** For `Φ : ℝ^d → M` smooth with
injective differential on an open `U` (`d = dim M`) and `G = Φ^* h`, every pulled back
component map `T_l = chartCurv h Φ l` is smooth on `U`, and for `y ∈ U`
`∂_u (T_l(v)) = T_{l+1}(u, v) + ∑_r T_l(v_0, …, Γ(u, v_r), …)`, with `Γ = christoffelVec` of the
`1`-jet of `G` at `y`.

Source: the chart formula `∇_d A(∂_s) = ∂_d (A(∂_s)) - ∑_r Γ_{d s_r}^k A(…, ∂_k, …)` for the
total covariant derivative (`totalNabla0S_chartComponent` in the pinned foundation) applied to
`A = ∇^l Rm` (`curvCovDeriv_succ`, derivative slot first); Hamilton, Amer. J. Math. 117 (1995),
proof of Lemma 2.4. True: near `y` the map `Φ` is a local diffeomorphism (inverse function
theorem, `d = dim M`), so `Φ^* h` is a metric on a neighbourhood of `y` in `ℝ^d` whose
Levi-Civita connection has the Christoffel symbols `Γ` of `G` in the identity chart, and
`∇^l Rm` is natural under local isometries, so `T_l` is `∇^l Rm` of `Φ^* h` in the identity
chart, where the chart formula above is exactly the stated identity. -/
def ChartCurvTowerStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] (h : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (Φ : EuclideanSpace ℝ (Fin d) → M) (U : Set (EuclideanSpace ℝ (Fin d))),
    d = Module.finrank ℝ E → IsOpen U → ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ Φ U →
    (∀ y ∈ U, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ y)) → ∀ l : ℕ,
    ContDiffOn ℝ ∞ (chartCurv h Φ l) U ∧
    ∀ y ∈ U, ∀ (u : EuclideanSpace ℝ (Fin d)) (v : Fin (l + 4) → EuclideanSpace ℝ (Fin d)),
      fderiv ℝ (chartCurv h Φ l) y u v = chartCurv h Φ (l + 1) y (Fin.cons u v) +
        ∑ r, chartCurv h Φ l y (Function.update v r
          (christoffelVec (pullbackMetricCoefficients h Φ y)
            (fderiv ℝ (pullbackMetricCoefficients h Φ) y) u (v r)))

/-- **Child (the coordinate Ricci tensor as a contraction).** In the setting of
`ChartCurvTowerStatement`, for `y ∈ U`,
`ricciJetFormula (j²_y G)(v, w) = ∑_{a,c} G^{ac}(y) T_0(y)(e_a, v, w, e_c)`.

True: `ricciJetFormula (j²_y G)(v, w) = Ric_h(dΦ v, dΦ w)`
(`ricciTensor_pull_eq_ricciJetFormula`), `Ric(Y, Z) = tr (X ↦ R(X, Y) Z)` (`ricciTensor_apply`)
and `Rm(X, Y, Z, W) = h(W, R(X, Y) Z)` (`curvZero_apply`). In the basis `dΦ e_a` of
`T_{Φ y} M`, the `a`-th coordinate of a vector `Z` is `∑_c G^{ac} h(dΦ e_c, Z)`, so the trace
is `∑_{a,c} G^{ac} Rm(dΦ e_a, dΦ v, dΦ w, dΦ e_c)`. -/
def ChartRicciContractionStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] (h : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (Φ : EuclideanSpace ℝ (Fin d) → M) (U : Set (EuclideanSpace ℝ (Fin d))),
    d = Module.finrank ℝ E → IsOpen U → ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ Φ U →
    (∀ y ∈ U, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ y)) → ∀ y ∈ U,
    ∀ v w : EuclideanSpace ℝ (Fin d),
      ricciJetFormula d (jet2 (pullbackMetricCoefficients h Φ) y) v w =
        ∑ a, ∑ c, gramInv (pullbackMetricCoefficients h Φ y) a c *
          chartCurv h Φ 0 y ![eb d a, v, w, eb d c]

end Tower

/-! ## The contraction child -/

section Contraction

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ}

/-- The Gram matrix of a positive definite bilinear form in a basis is invertible. -/
theorem det_gram_ne_zero (f : Module.Basis (Fin d) ℝ F) (B : F →L[ℝ] F →L[ℝ] ℝ)
    (hB : ∀ X, X ≠ 0 → 0 < B X X) : (Matrix.of fun a c => B (f a) (f c)).det ≠ 0 := by
  intro h0
  obtain ⟨x, hx, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  set X : F := ∑ c, x c • f c with hX
  have hrow : ∀ a, B (f a) X = 0 := by
    intro a
    have h1 := congrFun hmul a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    rw [hX, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [← h1]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hXX : B X X = 0 := by
    have hBX : B X = ∑ a, x a • B (f a) := by
      rw [hX, map_sum]
      simp only [map_smul]
    rw [hBX]
    simp [hrow]
  have hX0 : X ≠ 0 := by
    intro hX0
    apply hx
    funext c
    have := congrArg (fun Y => f.repr Y c) hX0
    simpa [hX, Finsupp.single_apply, Finset.sum_ite_eq'] using this
  exact (hB X hX0).ne' hXX

/-- Coordinates in a basis through the inverse Gram matrix:
`f.repr Z a = ∑_c (Gram⁻¹)_{ac} B(f_c, Z)`. -/
theorem repr_eq_gramInv_sum (f : Module.Basis (Fin d) ℝ F) (B : F →L[ℝ] F →L[ℝ] ℝ)
    (hdet : (Matrix.of fun a c => B (f a) (f c)).det ≠ 0) (Z : F) (a : Fin d) :
    f.repr Z a = ∑ c, (Matrix.of fun a c => B (f a) (f c))⁻¹ a c * B (f c) Z := by
  set Gm : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a c => B (f a) (f c) with hGm
  set β : Fin d → ℝ := fun b => f.repr Z b with hβ
  have hrow : ∀ c, B (f c) Z = Gm.mulVec β c := by
    intro c
    conv_lhs => rw [← f.sum_repr Z]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, hGm, hβ,
      Matrix.of_apply]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  simp_rw [hrow]
  have h1 : ∑ c, Gm⁻¹ a c * Gm.mulVec β c = (Gm⁻¹).mulVec (Gm.mulVec β) a := rfl
  rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
    Matrix.one_mulVec]

end Contraction

section ContractionProof

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The contraction child**, proved: `Ric = tr R` in the basis `dΦ_y e_a` of `T_{Φ y} M`,
with coordinates through the inverse Gram matrix (`repr_eq_gramInv_sum`). -/
theorem chartRicciContraction : ChartRicciContractionStatement.{u} E := by
  intro d M _ _ _ _ _ h Φ U hd hU hΦ hinj y hy v w
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  rw [← ricciTensor_pull_eq_ricciJetFormula h hU hΦ hinj hdim hy v w]
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · have hDv : mfderiv (𝓡 0) 𝓘(ℝ, E) Φ y v = 0 := by
      rw [show v = (0 : TangentSpace (𝓡 0) y) from Subsingleton.elim _ _]
      exact map_zero _
    rw [hDv, map_zero, _root_.zero_apply]
    simp
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  set D := mfderiv (𝓡 d) 𝓘(ℝ, E) Φ y with hD
  let D' : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E := D.toLinearMap
  have hD' : Function.Injective D' := hinj y hy
  let L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] E := D'.linearEquivOfInjective hD' hdim
  let f : Module.Basis (Fin d) ℝ (TangentSpace 𝓘(ℝ, E) (Φ y)) := (eb d).toBasis.map L
  have hf : ∀ a, f a = D (eb d a) := fun a => by
    simp only [f]
    rfl
  have hpos : ∀ X : TangentSpace 𝓘(ℝ, E) (Φ y), X ≠ 0 → 0 < h.inner (Φ y) X X :=
    fun X hX => h.pos (Φ y) X hX
  have hgram : (Matrix.of fun a c => pullbackMetricCoefficients h Φ y (eb d a) (eb d c)) =
      Matrix.of fun a c => h.inner (Φ y) (f a) (f c) := by
    ext a c
    simp only [Matrix.of_apply, hf, pullbackMetricCoefficients_apply, hD]
  have hdet := det_gram_ne_zero f (h.inner (Φ y)) hpos
  rw [ricciTensor_apply, LinearMap.trace_eq_matrix_trace ℝ f]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hT : ∀ c, chartCurv h Φ 0 y ![eb d a, v, w, eb d c] =
      h.inner (Φ y) (f c)
        (riemannOp (Geometry.Connection.LeviCivita (I := 𝓘(ℝ, E)) h) (Φ y) (f a) (D v)
          (D w)) := by
    intro c
    have he : chartCurv h Φ 0 y ![eb d a, v, w, eb d c] =
        curvCovDeriv (I := 𝓘(ℝ, E)) h 0 (Φ y) (vec4 (f a) (D v) (D w) (f c)) := by
      change curvCovDeriv (I := 𝓘(ℝ, E)) h 0 (Φ y)
        (fun i => D (![eb d a, v, w, eb d c] i)) = _
      congr 1
      funext i
      fin_cases i <;> simp [vec4, hf]
    rw [he, curvZero_apply]
  simp_rw [hT, gramInv, hgram]
  exact repr_eq_gramInv_sum f (h.inner (Φ y)) hdet _ a

end ContractionProof

/-! ## The Euclidean estimate -/

/-- **Child (the Euclidean growth estimate).** Let `G` (bilinear forms on `ℝ^d`), `T_l`
(`(l + 4)`-forms) and `R` (bilinear forms) be smooth on an open `V ∋ z`, with the tower identity
`∂_u T_l(v) = T_{l+1}(u, v) + ∑_r T_l(…, Γ(u, v_r), …)` and the contraction
`R(v, w) = ∑ G^{ac} T_0(e_a, v, w, e_c)` on `V`. If `G(z)` is symmetric with `G(z) ≥ λ`,
`‖∂^j G(z)‖ ≤ B` for `j < k` and `|T_l(z)(v)| ≤ B ∏_a |v_a|_{G(z)}` for `l ≤ k`, then
`‖∂^k R(z)‖ ≤ C (1 + ‖∂^k G(z)‖)` with `C = C(d, k, λ, B)`.

Source: Hamilton, Amer. J. Math. 117 (1995), proof of Lemma 2.4; Chow et al., The Ricci flow:
techniques and applications I, Lemma 3.11. True. `k = 0`: `R(z)(v, w)` is the `G(z)`-trace of
`Q(x, y) = T_0(z)(x, v, w, y)`, which is basis independent; in a `G(z)`-orthonormal basis
`|R(z)(v, w)| ≤ d B |v|_G |w|_G ≤ d B ‖G(z)‖ ‖v‖ ‖w‖`. `k ≥ 1`: then `‖G(z)‖ ≤ B`, so
`‖T_l(z)‖ ≤ c B^{1 + (l + 4)/2}` for `l ≤ k`, and `‖G(z)^{-1}‖ ≤ c/λ`. Iterating the tower
identity, `∂^m T_l(z)` (`m + l ≤ k`) is a sum of products of `T_{l'}(z)` (`l' ≤ k`) and of
`∂^i Γ(z)`, `i ≤ m - 1`; `∂^i Γ` is `G^{-1} ∂^{i+1} G` plus a polynomial in `G^{-1}` and
`∂^{≤ i} G`, so only `∂^{k-1} Γ(z)` involves `∂^k G(z)`, linearly, and it occurs only times
`T_0(z)` (in `∂^k T_0`). By Leibniz,
`∂^k R = ∑ binom(k, a) ∂^a (G^{-1}) * ∂^{k-a} T_0`; `∂^k (G^{-1})` is linear in `∂^k G` with
bounded coefficients. Every term is `≤ c (1 + ‖∂^k G(z)‖)`. Refutation check: no product of
two factors containing `∂^k G` occurs, so the bound is linear. -/
def TowerRicciGrowthStatement : Prop :=
  ∀ (d k : ℕ) (lam B : ℝ), 0 < lam → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      (T : (l : ℕ) → EuclideanSpace ℝ (Fin d) →
        ContinuousMultilinearMap ℝ (fun _ : Fin (l + 4) => EuclideanSpace ℝ (Fin d)) ℝ)
      (R : EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      (V : Set (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d)),
      IsOpen V → z ∈ V → ContDiffOn ℝ ∞ G V → (∀ l, ContDiffOn ℝ ∞ (T l) V) →
      (∀ l, ∀ y ∈ V, ∀ (u : EuclideanSpace ℝ (Fin d))
          (v : Fin (l + 4) → EuclideanSpace ℝ (Fin d)),
        fderiv ℝ (T l) y u v = T (l + 1) y (Fin.cons u v) +
          ∑ r, T l y (Function.update v r (christoffelVec (G y) (fderiv ℝ G y) u (v r)))) →
      (∀ y ∈ V, ∀ v w, R y v w =
        ∑ a, ∑ c, gramInv (G y) a c * T 0 y ![eb d a, v, w, eb d c]) →
      (∀ v w, G z v w = G z w v) →
      (∀ v, lam * ‖v‖ ^ 2 ≤ G z v v) →
      (∀ j < k, ‖iteratedFDeriv ℝ j G z‖ ≤ B) →
      (∀ l ≤ k, ∀ v : Fin (l + 4) → EuclideanSpace ℝ (Fin d),
        |T l z v| ≤ B * ∏ a, Real.sqrt (G z (v a) (v a))) →
      ‖iteratedFDeriv ℝ k R z‖ ≤ C * (1 + ‖iteratedFDeriv ℝ k G z‖)

/-! ## Assembly -/

section Assembly

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The coordinate Ricci growth estimate** (`ChartRicciDerivativeGrowthStatement E`), over the
tower, contraction and Euclidean children. On `V = U ∩ G⁻¹(B(G(z), λ/2))` the form `G` is
positive definite, so `Φ` is immersive there; the tower and contraction identities hold on `V`;
`|T_l(z)(v)| ≤ |∇^l Rm|(Φ z) ∏ |dΦ v_a|_h` (`curv_apply_le`), and the Euclidean child applies. -/
theorem chartRicciDerivativeGrowth_of_children (htow : ChartCurvTowerStatement.{u} E)
    (hcon : ChartRicciContractionStatement.{u} E) (hgr : TowerRicciGrowthStatement) :
    ChartRicciDerivativeGrowthStatement.{u} E := by
  intro d k lam B hlam
  obtain ⟨C, hC0, hC⟩ := hgr d k lam B hlam
  refine ⟨C, hC0, ?_⟩
  intro M _ _ _ _ _ h Φ U z hd hU hΦ hz hlow hG hcurv
  set G := pullbackMetricCoefficients h Φ with hGdef
  have hGc : ContDiffOn ℝ ∞ G U := contDiffOn_pullback_metric_coefficients h hU hΦ
  set V := U ∩ G ⁻¹' Metric.ball (G z) (lam / 2) with hVdef
  have hV : IsOpen V := hGc.continuousOn.isOpen_inter_preimage hU Metric.isOpen_ball
  have hzV : z ∈ V := ⟨hz, Metric.mem_ball_self (half_pos hlam)⟩
  have hVU : V ⊆ U := inter_subset_left
  have hΦV : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ Φ V := hΦ.mono hVU
  have hinj : ∀ y ∈ V, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ y) := by
    intro y hy
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    let w : EuclideanSpace ℝ (Fin d) := v
    have h0 : G y w w = 0 := by
      have he : G y w w = h.inner (Φ y) (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ y v)
          (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ y v) := rfl
      rw [he, hv]
      simp
    have hdist : ‖G y - G z‖ < lam / 2 := by
      rw [← dist_eq_norm]
      exact hy.2
    have hle : |(G y - G z) w w| ≤ ‖G y - G z‖ * ‖w‖ * ‖w‖ := by
      rw [← Real.norm_eq_abs]
      exact (G y - G z).le_opNorm₂ w w
    have hsub : (G y - G z) w w = G y w w - G z w w := by
      rw [_root_.sub_apply, _root_.sub_apply]
    have hlz := hlow w
    have hnn : 0 ≤ ‖w‖ * ‖w‖ := mul_nonneg (norm_nonneg w) (norm_nonneg w)
    have hab := (abs_le.1 hle).1
    rw [hsub, h0] at hab
    have hm := mul_le_mul_of_nonneg_right hdist.le hnn
    rw [sq] at hlz
    have h2 : lam * (‖w‖ * ‖w‖) ≤ lam / 2 * (‖w‖ * ‖w‖) := by
      have : ‖G y - G z‖ * ‖w‖ * ‖w‖ = ‖G y - G z‖ * (‖w‖ * ‖w‖) := by ring
      linarith
    have h3 : ‖w‖ * ‖w‖ = 0 := by nlinarith
    exact norm_eq_zero.1 (mul_self_eq_zero.1 h3)
  refine hC G (chartCurv h Φ) (fun y => ricciJetFormula d (jet2 G y)) V z hV hzV
    (hGc.mono hVU) (fun l => (htow d M h Φ V hd hV hΦV hinj l).1)
    (fun l => (htow d M h Φ V hd hV hΦV hinj l).2) (hcon d M h Φ V hd hV hΦV hinj)
    (fun v w => h.symm _ _ _) hlow hG ?_
  intro l hl v
  have hT : chartCurv h Φ l z v =
      curvCovDeriv (I := 𝓘(ℝ, E)) h l (Φ z) fun i => mfderiv (𝓡 d) 𝓘(ℝ, E) Φ z (v i) := rfl
  rw [hT]
  refine (curv_apply_le h l (Φ z) _).trans ?_
  exact mul_le_mul_of_nonneg_right (hcurv l hl)
    (Finset.prod_nonneg fun a _ => Real.sqrt_nonneg _)

/-- **The coordinate Ricci growth estimate** (`ChartRicciDerivativeGrowthStatement E`), over the
tower child `ChartCurvTowerStatement E` and the Euclidean child `TowerRicciGrowthStatement`
only; the contraction child is `chartRicciContraction`, proved. -/
theorem chartRicciDerivativeGrowth_of_tower (htow : ChartCurvTowerStatement.{u} E)
    (hgr : TowerRicciGrowthStatement) : ChartRicciDerivativeGrowthStatement.{u} E :=
  chartRicciDerivativeGrowth_of_children E htow (chartRicciContraction E) hgr

end Assembly

end RicciFlow.Analysis.Heat.ChartRicciGrowth
