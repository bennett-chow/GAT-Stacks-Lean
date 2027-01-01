/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowLaplacianParamProof

/-! # The generic children (P3) and (P1) of (Δ-param) (J568)

Generic linear algebra and calculus; no Ricci flow input.

* (P3) `lrlriCoordLapBasis : LrlriCoordLapBasisStatement`. For a basis `b` and a positive
  definite `B`, put `c_i = Σ_j (G⁻¹)_{ij} b_j` (so `B(c_i, ·) = b^*_i`) and `W = Σ_l β(b_l) c_l`
  (so `B(W, ·) = β`, independent of `b`). Then the coordinate expression is
  `Σ_i F_W(b_i, c_i)` with `F_W(x, y) = H(x, y) - ½(DB(x, y, W) + DB(y, x, W) - DB(W, x, y))`,
  and `Σ_i F(b_i, c_i)` does not depend on `b` for any bilinear `F`.
* (P1) `lrlriParamJet_of_children`: `Ψ' = χ⁻¹ ∘ P₂` with `χ` the chart at `Ψ z` and `P₂` a
  smooth map with the 2-jet of `χ ∘ Ψ` at `z`, over two children: (P1-T)
  `LrlriQuadTaylorStatement` (a smooth map with a prescribed 2-jet) and (P1-J)
  `LrlriJetDetermineStatement` (the 2-jet of `χ ∘ Ψ` at `z` determines the pullback
  coefficients, their first derivative and the first two derivatives of `f ∘ Ψ` at `z`).
  (P1-T) is proved (`lrlriQuadTaylor`); (P1-J) splits into the metric half (P1-J-g)
  `LrlriJetMetricStatement` (open) and the function half (P1-J-f), proved
  (`lrlriJetFunction`). Net: (Δ-param) over (P1-J-g) alone,
  `lrlriParamLaplacian_of_jetMetric`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis)
open scoped Manifold ContDiff Topology
namespace RicciFlow.Bamler.Structure

/-! ## (P3) Basis invariance of the coordinate Laplacian -/

section BasisInvariance

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ι' : Type*} [Fintype ι'] [DecidableEq ι']

/-- The Gram matrix `G_{ij} = B(b_i, b_j)`. -/
def lrpcGram (B : V →L[ℝ] V →L[ℝ] ℝ) (b : Module.Basis ι ℝ V) : Matrix ι ι ℝ :=
  Matrix.of fun i j => B (b i) (b j)

/-- The `B`-dual vectors `c_i = Σ_j (G⁻¹)_{ij} b_j`. -/
def lrpcDual (B : V →L[ℝ] V →L[ℝ] ℝ) (b : Module.Basis ι ℝ V) (i : ι) : V :=
  ∑ j, (lrpcGram B b)⁻¹ i j • b j

/-- The bilinear form `F_W(x, y) = H(x, y) - ½(DB(x, y, W) + DB(y, x, W) - DB(W, x, y))`. -/
def lrpcForm (DB : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) (H : V →L[ℝ] V →L[ℝ] ℝ) (W : V) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => H x y - (1 / 2 : ℝ) * (DB x y W + DB y x W - DB W x y))
    (fun x x' y => by simp only [map_add, _root_.add_apply]; ring)
    (fun c x y => by simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by simp only [map_add, _root_.add_apply]; ring)
    (fun c x y => by simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring)

theorem lrpc_isUnit_det {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ v : V, v ≠ 0 → 0 < B v v)
    (b : Module.Basis ι ℝ V) : IsUnit (lrpcGram B b).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hGv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  set x : V := ∑ i, v i • b i with hx
  have hxj : ∀ j, B x (b j) = 0 := by
    intro j
    have := congrFun hGv j
    simp only [Matrix.vecMul, dotProduct, lrpcGram, Matrix.of_apply, Pi.zero_apply] at this
    rw [hx, map_sum, _root_.sum_apply]
    simpa [map_smul] using this
  have hBx : ((B x : V →L[ℝ] ℝ) : V →ₗ[ℝ] ℝ) = 0 := b.ext fun j => by simpa using hxj j
  have hxx : B x x = 0 := by
    have := congrArg (fun φ : V →ₗ[ℝ] ℝ => φ x) hBx
    simpa using this
  have hx0 : x ≠ 0 := by
    intro h
    apply hv
    have h' : b.equivFun.symm v = 0 := by
      rw [Module.Basis.equivFun_symm_apply]
      exact h
    exact b.equivFun.symm.injective (h'.trans (map_zero _).symm)
  exact (hB x hx0).ne' hxx

theorem lrpc_dual_apply {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ v : V, v ≠ 0 → 0 < B v v)
    (b : Module.Basis ι ℝ V) (i : ι) (x : V) : B (lrpcDual B b i) x = b.coord i x := by
  have hK := Matrix.nonsing_inv_mul _ (lrpc_isUnit_det hB b)
  have h : ((B (lrpcDual B b i) : V →L[ℝ] ℝ) : V →ₗ[ℝ] ℝ) = b.coord i := by
    refine b.ext fun k => ?_
    have hik := congrFun (congrFun hK i) k
    simp only [Matrix.mul_apply, lrpcGram, Matrix.of_apply, Matrix.one_apply] at hik
    simp only [ContinuousLinearMap.coe_coe, lrpcDual, lrpcGram, map_sum, map_smul,
      _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    rw [hik]
    by_cases h : i = k
    · simp [h]
    · simp [h, Ne.symm h]
  exact congrArg (fun φ : V →ₗ[ℝ] ℝ => φ x) h

theorem lrpc_eq_of_forall {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ v : V, v ≠ 0 → 0 < B v v)
    {u w : V} (h : ∀ x, B u x = B w x) : u = w := by
  by_contra hne
  have h0 : B (u - w) (u - w) = 0 := by
    simp only [map_sub, _root_.sub_apply, h, sub_self]
  exact (hB (u - w) (sub_ne_zero.2 hne)).ne' h0

theorem lrpc_dual_change {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ v : V, v ≠ 0 → 0 < B v v)
    (b : Module.Basis ι ℝ V) (b' : Module.Basis ι' ℝ V) (i : ι') :
    lrpcDual B b' i = ∑ k, b'.repr (b k) i • lrpcDual B b k := by
  refine lrpc_eq_of_forall hB fun x => ?_
  rw [lrpc_dual_apply hB, map_sum, _root_.sum_apply]
  simp only [map_smul, _root_.smul_apply, lrpc_dual_apply hB, smul_eq_mul,
    Module.Basis.coord_apply]
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem lrpc_sum_change {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ v : V, v ≠ 0 → 0 < B v v)
    (b : Module.Basis ι ℝ V) (b' : Module.Basis ι' ℝ V) (F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ∑ i, F (b' i) (lrpcDual B b' i) = ∑ k, F (b k) (lrpcDual B b k) := by
  simp only [lrpc_dual_change hB b b', map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ∑ i, b'.repr (b k) i • b' i = b k := b'.sum_repr (b k)
  conv_rhs => rw [← h]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- The vector `W = Σ_l β(b_l) c_l`, characterised by `B(W, ·) = β`. -/
theorem lrpc_sharp_apply {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ v : V, v ≠ 0 → 0 < B v v)
    (b : Module.Basis ι ℝ V) (β : V →L[ℝ] ℝ) (x : V) :
    B (∑ l, β (b l) • lrpcDual B b l) x = β x := by
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    lrpc_dual_apply hB, smul_eq_mul, Module.Basis.coord_apply]
  conv_rhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The coordinate expression in the basis `b` is `Σ_i F_W(b_i, c_i)`. -/
theorem lrpc_coordLap_eq (B : V →L[ℝ] V →L[ℝ] ℝ) (DB : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (β : V →L[ℝ] ℝ) (H : V →L[ℝ] V →L[ℝ] ℝ) (b : Module.Basis ι ℝ V) :
    lrlriCoordLap (fun i j => B (b i) (b j)) (fun m i j => DB (b m) (b i) (b j))
        (fun l => β (b l)) (fun i j => H (b i) (b j)) =
      ∑ i, lrpcForm DB H (∑ l, β (b l) • lrpcDual B b l) (b i) (lrpcDual B b i) := by
  have hG : lrpcGram B b = Matrix.of fun i j => B (b i) (b j) := rfl
  have hF : ∀ i j, lrpcForm DB H (∑ l, β (b l) • lrpcDual B b l) (b i) (b j) =
      H (b i) (b j) - ∑ l, ((1 / 2 : ℝ) * ∑ m, (Matrix.of fun i j => B (b i) (b j))⁻¹ l m *
        (DB (b i) (b j) (b m) + DB (b j) (b i) (b m) - DB (b m) (b i) (b j))) * β (b l) := by
    intro i j
    simp only [lrpcForm, LinearMap.mk₂_apply, lrpcDual, hG, map_sum, map_smul,
      _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  set W := ∑ l, β (b l) • lrpcDual B b l with hW
  simp only [lrlriCoordLap]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lrpcDual, map_sum]
  simp only [map_smul, smul_eq_mul, hF, hG]

theorem lrpc_coordLap_basis {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ v : V, v ≠ 0 → 0 < B v v)
    (DB : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) (β : V →L[ℝ] ℝ) (H : V →L[ℝ] V →L[ℝ] ℝ)
    (b : Module.Basis ι ℝ V) (b' : Module.Basis ι' ℝ V) :
    lrlriCoordLap (fun i j => B (b i) (b j)) (fun m i j => DB (b m) (b i) (b j))
        (fun l => β (b l)) (fun i j => H (b i) (b j)) =
      lrlriCoordLap (fun i j => B (b' i) (b' j)) (fun m i j => DB (b' m) (b' i) (b' j))
        (fun l => β (b' l)) (fun i j => H (b' i) (b' j)) := by
  have hW : ∑ l, β (b' l) • lrpcDual B b' l = ∑ l, β (b l) • lrpcDual B b l :=
    lrpc_eq_of_forall hB fun x => by rw [lrpc_sharp_apply hB, lrpc_sharp_apply hB]
  rw [lrpc_coordLap_eq, lrpc_coordLap_eq, hW, lrpc_sum_change hB b b']

end BasisInvariance

theorem lrpc_rsclLap_eq {d : ℕ} (G : Fin d → Fin d → ℝ) (DG : Fin d → Fin d → Fin d → ℝ)
    (β : Fin d → ℝ) (H : Fin d → Fin d → ℝ) : rsclLap G DG β H = lrlriCoordLap G DG β H := by
  unfold rsclLap lrlriCoordLap rsclChristoffel
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ => by ring

/-- **(P3) proved.** -/
theorem lrlriCoordLapBasis : LrlriCoordLapBasisStatement := by
  intro d B DB β H hB
  have he : ∀ a : Fin d, rsclE a = (EuclideanSpace.basisFun (Fin d) ℝ).toBasis a := by
    intro a
    change EuclideanSpace.single a (1 : ℝ) = _
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rw [lrpc_rsclLap_eq]
  simp only [he]
  exact lrpc_coordLap_basis hB DB β H _ _

/-! ## (P1) Jet replacement over two children -/

/-- **Child (P1-T): a smooth map with a prescribed 2-jet.** If `φ : ℝᵈ → E` is `C^∞` at `z`,
some `P : ℝᵈ → E`, `C^∞` everywhere, has the same value and first two derivatives at `z`.

TeX: `P(x) = \varphi(z) + D\varphi(z)(x - z) + \tfrac12 D^2\varphi(z)(x - z, x - z)`.

*Why true (about 50 lines).* `P` is a constant plus a linear plus a quadratic polynomial, so
`C^∞` (`ContDiff.clm_apply`). `DP(x) = Dφ(z) + ½(D²φ(z)(x - z) + D²φ(z)(·, x - z))`
(`HasFDerivAt.clm_apply`), so `DP(z) = Dφ(z)` and `D²P(z) = ½(D²φ(z) + D²φ(z)ᵀ) = D²φ(z)` by
symmetry of the second derivative (`ContDiffAt.isSymmSndFDerivAt`, `φ` is `C²` at `z`). -/
def LrlriQuadTaylorStatement.{w} : Prop :=
  ∀ {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → E) (z : EuclideanSpace ℝ (Fin d)),
    ContDiffAt ℝ ∞ φ z →
    ∃ P : EuclideanSpace ℝ (Fin d) → E, ContDiff ℝ ∞ P ∧ P z = φ z ∧
      fderiv ℝ P z = fderiv ℝ φ z ∧ fderiv ℝ (fderiv ℝ P) z = fderiv ℝ (fderiv ℝ φ) z

/-- **(P1-T) proved**: the quadratic Taylor polynomial. -/
theorem lrlriQuadTaylor.{w} : LrlriQuadTaylorStatement.{w} := by
  intro E _ _ d φ z hφ
  set L := fderiv ℝ φ z with hL
  set Q := fderiv ℝ (fderiv ℝ φ) z with hQ
  have hsymm : ∀ v w, Q v w = Q w v := hφ.isSymmSndFDerivAt (by simp)
  have h1 : ∀ x : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => y - z) (ContinuousLinearMap.id ℝ _) x :=
    fun x => (hasFDerivAt_id x).sub_const z
  have hDP : ∀ x, HasFDerivAt (fun y => φ z + L (y - z) + (1 / 2 : ℝ) • Q (y - z) (y - z))
      (L + (1 / 2 : ℝ) • (Q (x - z) + Q.flip (x - z))) x := by
    intro x
    have h2 : HasFDerivAt (fun y => L (y - z)) L x :=
      (L.hasFDerivAt.comp x (h1 x)).congr_fderiv (by simp)
    have h3 : HasFDerivAt (fun y => Q (y - z)) Q x :=
      (Q.hasFDerivAt.comp x (h1 x)).congr_fderiv (by simp)
    exact (((hasFDerivAt_const (φ z) x).add h2).add
      ((h3.clm_apply (h1 x)).const_smul (1 / 2 : ℝ))).congr_fderiv (by simp)
  have hfP : fderiv ℝ (fun y => φ z + L (y - z) + (1 / 2 : ℝ) • Q (y - z) (y - z)) =
      fun x => L + (1 / 2 : ℝ) • (Q (x - z) + Q.flip (x - z)) :=
    funext fun x => (hDP x).fderiv
  have hD2 : HasFDerivAt (fun x => L + (1 / 2 : ℝ) • (Q (x - z) + Q.flip (x - z)))
      ((1 / 2 : ℝ) • (Q + Q.flip)) z := by
    have hQ1 : HasFDerivAt (fun y => Q (y - z)) Q z :=
      (Q.hasFDerivAt.comp z (h1 z)).congr_fderiv (by simp)
    have hQ2 : HasFDerivAt (fun y => Q.flip (y - z)) Q.flip z :=
      (Q.flip.hasFDerivAt.comp z (h1 z)).congr_fderiv (by simp)
    exact ((hasFDerivAt_const L z).add ((hQ1.add hQ2).const_smul (1 / 2 : ℝ))).congr_fderiv
      (by simp)
  refine ⟨fun y => φ z + L (y - z) + (1 / 2 : ℝ) • Q (y - z) (y - z), ?_, ?_, ?_, ?_⟩
  · have hs : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) => x - z) :=
      contDiff_id.sub contDiff_const
    exact (contDiff_const.add (L.contDiff.comp hs)).add
      (((Q.contDiff.comp hs).clm_apply hs).const_smul _)
  · simp
  · rw [hfP]
    simp
  · rw [hfP, hD2.fderiv]
    ext v w
    simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.flip_apply]
    rw [hsymm w v, ← two_smul ℝ (Q v w), smul_smul]
    norm_num

/-- **Child (P1-J): the 2-jet in the chart at `Ψ₁ z` determines the data.** If `Ψ₁, Ψ₂` are
`C^∞` at `z`, `Ψ₂ z = Ψ₁ z`, and `χ ∘ Ψ₂`, `χ ∘ Ψ₁` (`χ = extChartAt (Ψ₁ z)`) have the same
first and second derivatives at `z`, then the pullback coefficients at `z`, their first
derivative at `z`, and the first two derivatives at `z` of `f ∘ Ψ₂`, `f ∘ Ψ₁` agree.

TeX: with `\varphi_k = \chi\circ\Psi_k` and `\psi = \chi^{-1}`, near `z`,
`\Psi_k^*g(x) = (\psi^*g)(\varphi_k(x))(D\varphi_k(x)\cdot, D\varphi_k(x)\cdot)` and
`D(f\circ\Psi_k)(x) = D(f\circ\psi)(\varphi_k(x))\circ D\varphi_k(x)`.

*Why true (about 100 lines).* `φ_k` is `C^∞` at `z`, so `C²` near `z`, and `Ψ_k =ᶠ ψ ∘ φ_k` near
`z`. `pullbackMetricCoefficients_fderiv_of_eventuallyEq` gives, for `x` near `z`,
`Ψ_k^*g(x) = C(φ_k x, Dφ_k x)` with `C(y, L) = (ψ^*g)(y).bilinearComp L L`, `C¹` near
`(φ_k z, Dφ_k z)` (`contDiffOn_pullback_metric_coefficients` for `ψ` on `χ.target`); likewise
`D(f ∘ Ψ_k) =ᶠ C'(φ_k, Dφ_k)` with `C'(y, L) = D(f ∘ ψ)(y) ∘ L` (`Filter.EventuallyEq.fderiv`,
`fderiv_comp`). By the chain rule the derivative at `z` of `x ↦ C(φ_k x, Dφ_k x)` is
`DC(φ_k z, Dφ_k z) ∘ (Dφ_k z, D²φ_k z)`, which depends only on the 2-jet. Values at `z`:
`mfderiv Ψ_k z = Dφ_k z` (the chart at `Ψ_k z` is `χ`). -/
def LrlriJetDetermineStatement.{v, w} : Prop :=
  ∀ {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {d : ℕ} (Ψ₁ Ψ₂ : EuclideanSpace ℝ (Fin d) → M)
    (z : EuclideanSpace ℝ (Fin d)),
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ Ψ₁ z →
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ Ψ₂ z →
    Ψ₂ z = Ψ₁ z →
    fderiv ℝ (fun x => extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₂ x)) z =
      fderiv ℝ (fun x => extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₁ x)) z →
    fderiv ℝ (fderiv ℝ (fun x => extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₂ x))) z =
      fderiv ℝ (fderiv ℝ (fun x => extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₁ x))) z →
    pullbackMetricCoefficients g Ψ₂ z = pullbackMetricCoefficients g Ψ₁ z ∧
      fderiv ℝ (pullbackMetricCoefficients g Ψ₂) z =
        fderiv ℝ (pullbackMetricCoefficients g Ψ₁) z ∧
      ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
        fderiv ℝ (f ∘ Ψ₂) z = fderiv ℝ (f ∘ Ψ₁) z ∧
        fderiv ℝ (fderiv ℝ (f ∘ Ψ₂)) z = fderiv ℝ (fderiv ℝ (f ∘ Ψ₁)) z

/-- **(P1) over (P1-T) and (P1-J).** `Ψ' = χ⁻¹ ∘ P` on `U = P⁻¹(χ.target)`. -/
theorem lrlriParamJet_of_children.{v, w} (hT : LrlriQuadTaylorStatement.{w})
    (hJ : LrlriJetDetermineStatement.{v, w}) : LrlriParamJetStatement.{v, w} := by
  intro E _ _ _ M _ _ _ g d Ψ z hΨ
  have hφ : ContDiffAt ℝ ∞ (fun x => extChartAt 𝓘(ℝ, E) (Ψ z) (Ψ x)) z :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (n := ∞)).comp z hΨ)
  obtain ⟨P, hP, hP0, hP1, hP2⟩ := hT _ z hφ
  have hzT : P z ∈ (extChartAt 𝓘(ℝ, E) (Ψ z)).target := by
    rw [hP0]
    exact mem_extChartAt_target (Ψ z)
  have hUo : IsOpen (P ⁻¹' (extChartAt 𝓘(ℝ, E) (Ψ z)).target) :=
    (isOpen_extChartAt_target (Ψ z)).preimage hP.continuous
  have hΨ'on : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞
      (fun x => (extChartAt 𝓘(ℝ, E) (Ψ z)).symm (P x))
      (P ⁻¹' (extChartAt 𝓘(ℝ, E) (Ψ z)).target) :=
    (contMDiffOn_extChartAt_symm (Ψ z)).comp hP.contMDiff.contMDiffOn fun _ hx => hx
  have hΨ'z : (extChartAt 𝓘(ℝ, E) (Ψ z)).symm (P z) = Ψ z := by
    rw [hP0]
    exact extChartAt_to_inv (Ψ z)
  have hev : (fun x => extChartAt 𝓘(ℝ, E) (Ψ z) ((extChartAt 𝓘(ℝ, E) (Ψ z)).symm (P x)))
      =ᶠ[𝓝 z] P :=
    Filter.eventually_of_mem (hUo.mem_nhds hzT) fun x hx =>
      (extChartAt 𝓘(ℝ, E) (Ψ z)).right_inv hx
  obtain ⟨h1, h2, h3⟩ := hJ g Ψ (fun x => (extChartAt 𝓘(ℝ, E) (Ψ z)).symm (P x)) z hΨ
    (hΨ'on.contMDiffAt (hUo.mem_nhds hzT)) hΨ'z (hev.fderiv_eq.trans hP1)
    (hev.fderiv.fderiv_eq.trans hP2)
  exact ⟨_, _, hUo, hzT, hΨ'on, hΨ'z, h1, h2, h3⟩

/-- **Generic jet lemma** (for the children of (P1-J)): the derivative at `z` of
`x ↦ C(φ x, Dφ x)` depends only on the 2-jet of `φ` at `z`. -/
theorem lrpc_fderiv_comp_jet {V E' F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ₁ φ₂ : V → E'} {z : V} {C : E' × (V →L[ℝ] E') → F}
    (h1 : DifferentiableAt ℝ φ₁ z) (h2 : DifferentiableAt ℝ φ₂ z)
    (hD1 : DifferentiableAt ℝ (fderiv ℝ φ₁) z) (hD2 : DifferentiableAt ℝ (fderiv ℝ φ₂) z)
    (h0 : φ₂ z = φ₁ z) (hd : fderiv ℝ φ₂ z = fderiv ℝ φ₁ z)
    (hdd : fderiv ℝ (fderiv ℝ φ₂) z = fderiv ℝ (fderiv ℝ φ₁) z)
    (hC : DifferentiableAt ℝ C (φ₁ z, fderiv ℝ φ₁ z)) :
    fderiv ℝ (fun x => C (φ₂ x, fderiv ℝ φ₂ x)) z =
      fderiv ℝ (fun x => C (φ₁ x, fderiv ℝ φ₁ x)) z := by
  have hC2 : DifferentiableAt ℝ C (φ₂ z, fderiv ℝ φ₂ z) := by
    rw [h0, hd]
    exact hC
  have k1 : HasFDerivAt (fun x => C (φ₁ x, fderiv ℝ φ₁ x))
      ((fderiv ℝ C (φ₁ z, fderiv ℝ φ₁ z)).comp
        ((fderiv ℝ φ₁ z).prod (fderiv ℝ (fderiv ℝ φ₁) z))) z :=
    hC.hasFDerivAt.comp z (h1.hasFDerivAt.prodMk hD1.hasFDerivAt)
  have k2 : HasFDerivAt (fun x => C (φ₂ x, fderiv ℝ φ₂ x))
      ((fderiv ℝ C (φ₂ z, fderiv ℝ φ₂ z)).comp
        ((fderiv ℝ φ₂ z).prod (fderiv ℝ (fderiv ℝ φ₂) z))) z :=
    hC2.hasFDerivAt.comp z (h2.hasFDerivAt.prodMk hD2.hasFDerivAt)
  rw [k1.fderiv, k2.fderiv, h0, hd, hdd]

/-- **Child (P1-J-g) of (P1-J): the metric half.** Hypotheses of (P1-J); conclusion: the
pullback coefficients and their first derivative agree at `z`.

TeX: `\Psi_k^*g(x) = (\psi^*g)(\varphi_k(x))(D\varphi_k(x)\cdot, D\varphi_k(x)\cdot)` near `z`.

*Why true (about 70 lines).* As in (P1-J): `Ψ_k =ᶠ ψ ∘ φ_k` near `z` (`Ψ_k` continuous at `z`,
`χ.source` open), `pullbackMetricCoefficients_fderiv_of_eventuallyEq` at every `x` near `z`
gives `Ψ_k^*g =ᶠ (x ↦ C(φ_k x, Dφ_k x))` with `C(y, L) = (ψ^*g)(y).bilinearComp L L`
(differentiable at `(φ₁ z, Dφ₁ z)`: `contDiffOn_pullback_metric_coefficients` for `ψ` on the
open `χ.target`, `bilinearComp = ((G.comp L).flip.comp L).flip`); value at `z` from the same
identity at `x = z`; derivative from `lrpc_fderiv_comp_jet` (`φ_k` is `C²` near `z`). -/
def LrlriJetMetricStatement.{v, w} : Prop :=
  ∀ {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {d : ℕ} (Ψ₁ Ψ₂ : EuclideanSpace ℝ (Fin d) → M)
    (z : EuclideanSpace ℝ (Fin d)),
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ Ψ₁ z →
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ Ψ₂ z →
    Ψ₂ z = Ψ₁ z →
    fderiv ℝ (fun x => extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₂ x)) z =
      fderiv ℝ (fun x => extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₁ x)) z →
    fderiv ℝ (fderiv ℝ (fun x => extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₂ x))) z =
      fderiv ℝ (fderiv ℝ (fun x => extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₁ x))) z →
    pullbackMetricCoefficients g Ψ₂ z = pullbackMetricCoefficients g Ψ₁ z ∧
      fderiv ℝ (pullbackMetricCoefficients g Ψ₂) z =
        fderiv ℝ (pullbackMetricCoefficients g Ψ₁) z

/-- **Child (P1-J-f) of (P1-J): the function half.** Hypotheses of (P1-J) (no metric);
conclusion: for smooth `f`, `f ∘ Ψ₂` and `f ∘ Ψ₁` have the same first two derivatives at `z`.

TeX: `D(f\circ\Psi_k)(x) = D(f\circ\psi)(\varphi_k(x))\circ D\varphi_k(x)` near `z`.

*Why true (about 50 lines).* `h = f ∘ ψ` is `C^∞` on the open `χ.target ∋ φ_k z`;
`f ∘ Ψ_k =ᶠ h ∘ φ_k` near `z`, so (`Filter.EventuallyEq.fderiv`, `fderiv_comp`)
`D(f ∘ Ψ_k) =ᶠ (x ↦ C(φ_k x, Dφ_k x))`, `C(y, L) = (Dh(y)).comp L`, differentiable at
`(φ₁ z, Dφ₁ z)` (`DifferentiableAt.clm_comp`). First derivative: `Dh(φ_k z) ∘ Dφ_k z`;
second: `lrpc_fderiv_comp_jet`. -/
def LrlriJetFunctionStatement.{v, w} : Prop :=
  ∀ {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {d : ℕ} (Ψ₁ Ψ₂ : EuclideanSpace ℝ (Fin d) → M) (z : EuclideanSpace ℝ (Fin d)),
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ Ψ₁ z →
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ Ψ₂ z →
    Ψ₂ z = Ψ₁ z →
    fderiv ℝ (fun x => extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₂ x)) z =
      fderiv ℝ (fun x => extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₁ x)) z →
    fderiv ℝ (fderiv ℝ (fun x => extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₂ x))) z =
      fderiv ℝ (fderiv ℝ (fun x => extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₁ x))) z →
    ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
      fderiv ℝ (f ∘ Ψ₂) z = fderiv ℝ (f ∘ Ψ₁) z ∧
      fderiv ℝ (fderiv ℝ (f ∘ Ψ₂)) z = fderiv ℝ (fderiv ℝ (f ∘ Ψ₁)) z

/-- **(P1-J) over (P1-J-g) and (P1-J-f).** -/
theorem lrlriJetDetermine_of_children.{v, w} (hg : LrlriJetMetricStatement.{v, w})
    (hf : LrlriJetFunctionStatement.{v, w}) : LrlriJetDetermineStatement.{v, w} := by
  intro E _ _ _ M _ _ _ g d Ψ₁ Ψ₂ z h1 h2 h0 hd hdd
  obtain ⟨a, b⟩ := hg g Ψ₁ Ψ₂ z h1 h2 h0 hd hdd
  exact ⟨a, b, hf Ψ₁ Ψ₂ z h1 h2 h0 hd hdd⟩

/-- Helper for (P1-J-f): with `φ = χ ∘ Ψ` and `h = f ∘ χ⁻¹` (`χ` the chart at `p = Ψ z`),
`φ` is `C^∞` at `z`, `h` is `C^∞` at `φ z`, and `D(f ∘ Ψ) =ᶠ Dh(φ) ∘ Dφ` near `z`. -/
theorem lrpc_fun_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {d : ℕ} {Ψ : EuclideanSpace ℝ (Fin d) → M} {z : EuclideanSpace ℝ (Fin d)} (p : M)
    (hΨ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ Ψ z) (hz : Ψ z = p)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) :
    ContDiffAt ℝ ∞ (fun x => extChartAt 𝓘(ℝ, E) p (Ψ x)) z ∧
      ContDiffAt ℝ ∞ (fun y => f ((extChartAt 𝓘(ℝ, E) p).symm y))
        (extChartAt 𝓘(ℝ, E) p (Ψ z)) ∧
      fderiv ℝ (f ∘ Ψ) =ᶠ[𝓝 z] fun x =>
        (fderiv ℝ (fun y => f ((extChartAt 𝓘(ℝ, E) p).symm y))
          (extChartAt 𝓘(ℝ, E) p (Ψ x))).comp
          (fderiv ℝ (fun x => extChartAt 𝓘(ℝ, E) p (Ψ x)) x) := by
  have hmem : Ψ z ∈ (chartAt E p).source := by
    rw [hz]
    exact mem_chart_source E p
  have hφ : ContDiffAt ℝ ∞ (fun x => extChartAt 𝓘(ℝ, E) p (Ψ x)) z :=
    contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hmem).comp z hΨ)
  have hφz : extChartAt 𝓘(ℝ, E) p (Ψ z) ∈ (extChartAt 𝓘(ℝ, E) p).target := by
    rw [hz]
    exact mem_extChartAt_target p
  have hTo : IsOpen (extChartAt 𝓘(ℝ, E) p).target := isOpen_extChartAt_target p
  have hh : ContDiffOn ℝ ∞ (fun y => f ((extChartAt 𝓘(ℝ, E) p).symm y))
      (extChartAt 𝓘(ℝ, E) p).target :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
  have hsrc : ∀ᶠ x in 𝓝 z, Ψ x ∈ (extChartAt 𝓘(ℝ, E) p).source :=
    hΨ.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds' (by rw [hz]; exact mem_extChartAt_source p))
  have htgt : ∀ᶠ x in 𝓝 z, extChartAt 𝓘(ℝ, E) p (Ψ x) ∈ (extChartAt 𝓘(ℝ, E) p).target :=
    hφ.continuousAt.preimage_mem_nhds (hTo.mem_nhds hφz)
  have hφ2 : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ (fun x => extChartAt 𝓘(ℝ, E) p (Ψ x)) x :=
    ((show ContDiffAt ℝ 2 (fun x => extChartAt 𝓘(ℝ, E) p (Ψ x)) z from
      hφ.of_le (by simp)).eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
  have hev : f ∘ Ψ =ᶠ[𝓝 z]
      fun x => f ((extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p (Ψ x))) :=
    hsrc.mono fun x hx => by
      simp only [Function.comp_apply, (extChartAt 𝓘(ℝ, E) p).left_inv hx]
  refine ⟨hφ, hh.contDiffAt (hTo.mem_nhds hφz), ?_⟩
  filter_upwards [hev.fderiv (𝕜 := ℝ), htgt, hφ2] with x hx1 hx2 hx3
  rw [hx1]
  exact (((hh.contDiffAt (hTo.mem_nhds hx2)).differentiableAt (by simp)).hasFDerivAt.comp x
    hx3.hasFDerivAt).fderiv

/-- **(P1-J-f) proved.** -/
theorem lrlriJetFunction.{v, w} : LrlriJetFunctionStatement.{v, w} := by
  intro E _ _ _ M _ _ _ d Ψ₁ Ψ₂ z h1 h2 h0 hd hdd f hf
  obtain ⟨hφ1, hh1, hev1⟩ := lrpc_fun_chart (Ψ₁ z) h1 rfl hf
  obtain ⟨hφ2, -, hev2⟩ := lrpc_fun_chart (Ψ₁ z) h2 h0 hf
  have hz : extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₂ z) = extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₁ z) := by
    rw [h0]
  refine ⟨?_, ?_⟩
  · rw [hev1.eq_of_nhds, hev2.eq_of_nhds]
    simp only [hz, hd]
  · rw [hev1.fderiv_eq, hev2.fderiv_eq]
    have hC : DifferentiableAt ℝ
        (fun q : E × (EuclideanSpace ℝ (Fin d) →L[ℝ] E) =>
          (fderiv ℝ (fun y => f ((extChartAt 𝓘(ℝ, E) (Ψ₁ z)).symm y)) q.1).comp q.2)
        (extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₁ z),
          fderiv ℝ (fun x => extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₁ x)) z) := by
      have hD := (hh1.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
      exact (DifferentiableAt.comp (f := Prod.fst)
        (extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₁ z), fderiv ℝ (fun x => extChartAt 𝓘(ℝ, E) (Ψ₁ z) (Ψ₁ x)) z)
        hD differentiableAt_fst).clm_comp differentiableAt_snd
    exact lrpc_fderiv_comp_jet (hφ1.differentiableAt (by simp)) (hφ2.differentiableAt (by simp))
      ((hφ1.fderiv_right (m := 1) (by simp)).differentiableAt (by simp))
      ((hφ2.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)) hz hd hdd hC

/-- **(P1-J) over (P1-J-g)** ((P1-J-f) proved). -/
theorem lrlriJetDetermine_of_metric.{v, w} (hg : LrlriJetMetricStatement.{v, w}) :
    LrlriJetDetermineStatement.{v, w} :=
  lrlriJetDetermine_of_children hg lrlriJetFunction

/-- **(P1) over (P1-J)** ((P1-T) proved). -/
theorem lrlriParamJet_of_determine.{v, w} (hJ : LrlriJetDetermineStatement.{v, w}) :
    LrlriParamJetStatement.{v, w} :=
  lrlriParamJet_of_children lrlriQuadTaylor hJ

/-- **(Δ-param) over (P1-J)** ((P1-T) and (P3) proved). -/
theorem lrlriParamLaplacian_of_determine.{v, w} (hJ : LrlriJetDetermineStatement.{v, w}) :
    LrlriParamLaplacianStatement.{v, w} :=
  lrlriParamLaplacian_of_children (lrlriParamJet_of_determine hJ) lrlriCoordLapBasis

/-- **(Δ-param) over the single leaf (P1-J-g)** ((P1-J-f), (P1-T), (P3) proved). -/
theorem lrlriParamLaplacian_of_jetMetric.{v, w} (hg : LrlriJetMetricStatement.{v, w}) :
    LrlriParamLaplacianStatement.{v, w} :=
  lrlriParamLaplacian_of_determine (lrlriJetDetermine_of_metric hg)

/-- **(Δ-param) over the leaves (P1-J-g) and (P1-J-f)**. -/
theorem lrlriParamLaplacian_of_jetLeaves.{v, w} (hg : LrlriJetMetricStatement.{v, w})
    (hf : LrlriJetFunctionStatement.{v, w}) : LrlriParamLaplacianStatement.{v, w} :=
  lrlriParamLaplacian_of_determine (lrlriJetDetermine_of_children hg hf)

end RicciFlow.Bamler.Structure
