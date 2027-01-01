/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingSecondChart

/-! # The Hessian and the Laplacian through a local diffeomorphism

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem
`Thm_limit_from_strong_splitting` (line 5331): the row Hessians and Laplacians are read
through the slice charts. We prove the two coordinate formulas
`SliceChartHessianFormulaStatement` and `SliceChartLaplacianFormulaStatement` of
`RicciFlow.Bamler.Structure.LimitFromStrongSplittingSecondChart`.

Let `Ψ : ℝ^d → M` be smooth at `w` with invertible pulled back metric matrix `G` and
`d = dim M`; put `x₀ = Ψ w`, `φ` the extended chart of `M` at `x₀`, `τ = φ ∘ Ψ`,
`g = (φ⁻¹)^* h` and `F = f ∘ φ⁻¹`. The library defines the Hessian at `x₀` through the
chart `φ`: on the chart basis `ε` it is `∂_i∂_j F - Γ^k_ij ∂_k F`. We write this as a
bilinear form `chartForm` on the model space (`hessFun_eq_chartForm`). The coordinate
Hessian of `Y = f ∘ Ψ` for `G = τ^* g` is then computed by the chain rule
(`jetHess_eq_chartForm`): the second derivative `D²τ` enters `∂_a∂_b Y` and the Christoffel
symbols of `G` in the same way and cancels, and the index contractions with `G⁻¹` and with
the chart inverse Gram matrix agree because both raise an index for the same inner product
(`sum_gram_inv_eq`). Contracting with `G⁻¹` in the basis `dΨ e_a` gives the two formulas.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure
namespace ChartFormula

/-! ## Raising an index with a Gram matrix -/

section Gram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The Gram matrix `g₀(b_i, b_j)` of a family. -/
def gram (g₀ : E →L[ℝ] E →L[ℝ] ℝ) (b : Fin n → E) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => g₀ (b i) (b j)

/-- The vector `Σ_{kl} (G⁻¹)_{kl} μ(b_l) b_k`, the `g₀`-dual of `μ` when `b` is a basis. -/
def raise (g₀ : E →L[ℝ] E →L[ℝ] ℝ) (b : Fin n → E) (μ : E →L[ℝ] ℝ) : E :=
  ∑ k, ∑ l, ((gram g₀ b)⁻¹ k l * μ (b l)) • b k

theorem raise_spec (g₀ : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : ∀ u v, g₀ u v = g₀ v u)
    (b : Module.Basis (Fin n) ℝ E) (hdet : (gram g₀ b).det ≠ 0) (μ : E →L[ℝ] ℝ) (z : E) :
    g₀ (raise g₀ b μ) z = μ z := by
  have hmul : gram g₀ b * (gram g₀ b)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hb : ∀ m, g₀ (raise g₀ b μ) (b m) = μ (b m) := by
    intro m
    have hm : ∀ l, ∑ k, gram g₀ b m k * (gram g₀ b)⁻¹ k l = (1 : Matrix (Fin n) (Fin n) ℝ) m l :=
      fun l => by rw [← hmul, Matrix.mul_apply]
    simp only [raise, map_sum, map_smul, sum_apply,
      smul_apply, smul_eq_mul]
    calc ∑ k, ∑ l, (gram g₀ b)⁻¹ k l * μ (b l) * g₀ (b k) (b m)
        = ∑ l, μ (b l) * ∑ k, gram g₀ b m k * (gram g₀ b)⁻¹ k l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [gram, Matrix.of_apply]
          rw [hsymm (b k) (b m)]
          ring
      _ = μ (b m) := by simp [hm, Matrix.one_apply]
  have h := b.ext (f₁ := ((g₀ (raise g₀ b μ) : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ))
    (f₂ := ((μ : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)) hb
  exact LinearMap.congr_fun h z

theorem eq_of_inner_eq (g₀ : E →L[ℝ] E →L[ℝ] ℝ) (hpos : ∀ v, v ≠ 0 → 0 < g₀ v v)
    {P P' : E} (h : ∀ z, g₀ P z = g₀ P' z) : P = P' := by
  by_contra hne
  have h1 := hpos (P - P') (sub_ne_zero.mpr hne)
  have h0 : g₀ (P - P') (P - P') = 0 := by
    simp only [map_sub, sub_apply, h]
    ring
  linarith

theorem sum_gram_inv (g₀ : E →L[ℝ] E →L[ℝ] ℝ) (b : Fin n → E) (lam μ : E →L[ℝ] ℝ) :
    ∑ k, ∑ l, lam (b k) * (gram g₀ b)⁻¹ k l * μ (b l) = lam (raise g₀ b μ) := by
  simp only [raise, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The contraction `Σ λ(b_k) (G⁻¹)_{kl} μ(b_l)` does not depend on the basis. -/
theorem sum_gram_inv_eq (g₀ : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : ∀ u v, g₀ u v = g₀ v u)
    (hpos : ∀ v, v ≠ 0 → 0 < g₀ v v) {m : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (b' : Module.Basis (Fin m) ℝ E) (hdet : (gram g₀ b).det ≠ 0)
    (hdet' : (gram g₀ b').det ≠ 0) (lam μ : E →L[ℝ] ℝ) :
    ∑ k, ∑ l, lam (b k) * (gram g₀ b)⁻¹ k l * μ (b l) =
      ∑ k, ∑ l, lam (b' k) * (gram g₀ b')⁻¹ k l * μ (b' l) := by
  rw [sum_gram_inv, sum_gram_inv,
    eq_of_inner_eq g₀ hpos (P := raise g₀ b μ) (P' := raise g₀ b' μ)
      (fun z => by rw [raise_spec g₀ hsymm b hdet, raise_spec g₀ hsymm b' hdet'])]

theorem sum_gram_inv_self (g₀ : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : ∀ u v, g₀ u v = g₀ v u)
    (hpos : ∀ v, v ≠ 0 → 0 < g₀ v v) (b : Module.Basis (Fin n) ℝ E)
    (hdet : (gram g₀ b).det ≠ 0) (lam : E →L[ℝ] ℝ) (P : E) :
    ∑ k, ∑ l, lam (b k) * (gram g₀ b)⁻¹ k l * g₀ P (b l) = lam P := by
  rw [sum_gram_inv, eq_of_inner_eq g₀ hpos (P := raise g₀ b (g₀ P)) (P' := P)
    (fun z => raise_spec g₀ hsymm b hdet (g₀ P) z)]

end Gram

/-! ## The chart Hessian as a bilinear form -/

section ChartForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The Hessian `H₂(u, v) - Γ(u, v)^k λ_k` built from a metric value `g₀`, its derivative
`Dg`, the first and second derivatives `λ`, `H₂` of a function, and a basis `ε`. -/
def chartForm (ε : Fin n → E) (g₀ : E →L[ℝ] E →L[ℝ] ℝ)
    (Dg : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (lam : E →L[ℝ] ℝ) (H₂ : E →L[ℝ] E →L[ℝ] ℝ) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  H₂ - ∑ k, ∑ l, (lam (ε k) * (gram g₀ ε)⁻¹ k l / 2) •
    (Dg.flip (ε l) + (Dg.flip (ε l)).flip - Dg (ε l))

theorem chartForm_apply (ε : Fin n → E) (g₀ : E →L[ℝ] E →L[ℝ] ℝ)
    (Dg : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (lam : E →L[ℝ] ℝ) (H₂ : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) :
    chartForm ε g₀ Dg lam H₂ u v = H₂ u v - ∑ k, ∑ l, lam (ε k) * (gram g₀ ε)⁻¹ k l *
      ((Dg u (ε l) v + Dg v (ε l) u - Dg (ε l) u v) / 2) := by
  simp only [chartForm, sub_apply, sum_apply,
    smul_apply, add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

end ChartForm

/-! ## Calculus helpers -/

section Calculus

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

theorem fderiv_apply₂ {B : V → W →L[ℝ] W →L[ℝ] ℝ} {w : V} (hB : DifferentiableAt ℝ B w)
    (l : V) (p q : W) : fderiv ℝ B w l p q = fderiv ℝ (fun z => B z p q) w l := by
  have h := (hB.hasFDerivAt.clm_apply (hasFDerivAt_const p w)).clm_apply (hasFDerivAt_const q w)
  rw [h.fderiv]
  simp

end Calculus

/-! ## The coordinate Hessian through a change of coordinates -/

section Jet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d n : ℕ}

/-- **The coordinate Hessian of a pulled back jet.** If `G = τ^* g` and `Y = F ∘ τ` near `w`,
then the coordinate Hessian of `Y` for `G` in the basis `e_a` is the chart form of `F` for
`g` evaluated on `dτ e_a, dτ e_b`. -/
theorem jetHess_eq_chartForm (ε : Module.Basis (Fin n) ℝ E) (bA : Module.Basis (Fin d) ℝ E)
    {τ : EuclideanSpace ℝ (Fin d) → E} {w : EuclideanSpace ℝ (Fin d)}
    {gE : E → E →L[ℝ] E →L[ℝ] ℝ} {F : E → ℝ}
    {G : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {Y : EuclideanSpace ℝ (Fin d) → ℝ}
    (hτ : ContDiffAt ℝ 2 τ w) (hgE : ContDiffAt ℝ 1 gE (τ w)) (hF : ContDiffAt ℝ 2 F (τ w))
    (hsym : ∀ y u v, gE y u v = gE y v u) (hpos : ∀ v, v ≠ 0 → 0 < gE (τ w) v v)
    (hdetε : (gram (gE (τ w)) ε).det ≠ 0)
    (hG : G =ᶠ[𝓝 w] fun z => (gE (τ z)).bilinearComp (fderiv ℝ τ z) (fderiv ℝ τ z))
    (hY : Y =ᶠ[𝓝 w] F ∘ τ) (hbA : ∀ i, bA i = fderiv ℝ τ w (basisVec i))
    (hdet : (coordJet G Y w).1.det ≠ 0) (a b : Fin d) :
    jetHess (coordJet G Y w) a b = chartForm ε (gE (τ w)) (fderiv ℝ gE (τ w))
      (fderiv ℝ F (τ w)) (fderiv ℝ (fderiv ℝ F) (τ w)) (fderiv ℝ τ w (basisVec a))
      (fderiv ℝ τ w (basisVec b)) := by
  set A := fderiv ℝ τ w with hA
  set B := fderiv ℝ (fderiv ℝ τ) w with hB
  set g₀ := gE (τ w) with hg₀
  set Dg := fderiv ℝ gE (τ w) with hDg
  set lam := fderiv ℝ F (τ w) with hlam
  set H₂ := fderiv ℝ (fderiv ℝ F) (τ w) with hH₂
  have hτd : DifferentiableAt ℝ τ w := hτ.differentiableAt (by norm_num)
  have hDτ : ContDiffAt ℝ 1 (fderiv ℝ τ) w := hτ.fderiv_right (by norm_num)
  have hDτd : DifferentiableAt ℝ (fderiv ℝ τ) w := hDτ.differentiableAt (by norm_num)
  have hgEd : DifferentiableAt ℝ gE (τ w) := hgE.differentiableAt (by norm_num)
  have hFd : DifferentiableAt ℝ F (τ w) := hF.differentiableAt (by norm_num)
  -- symmetries
  have hg₀s : ∀ u v, g₀ u v = g₀ v u := fun u v => hsym _ u v
  have hBs : ∀ u v, B u v = B v u := fun u v => (hτ.isSymmSndFDerivAt (by simp)) u v
  have hDgs : ∀ u p q, Dg u p q = Dg u q p := by
    intro u p q
    rw [fderiv_apply₂ hgEd, fderiv_apply₂ hgEd]
    have : (fun y => gE y p q) = fun y => gE y q p := funext fun y => hsym y p q
    rw [this]
  -- the components of the jet
  have hj1 : (Matrix.of fun i j => G w (basisVec i) (basisVec j)) = gram g₀ bA := by
    ext i j
    simp only [Matrix.of_apply, gram, hG.eq_of_nhds, hbA]
    rfl
  have hdetb : (gram g₀ bA).det ≠ 0 := by rw [← hj1]; exact hdet
  have hj2 : ∀ l p q : Fin d, fderiv ℝ G w (basisVec l) (basisVec p) (basisVec q) =
      Dg (A (basisVec l)) (A (basisVec p)) (A (basisVec q)) +
        g₀ (B (basisVec l) (basisVec p)) (A (basisVec q)) +
        g₀ (A (basisVec p)) (B (basisVec l) (basisVec q)) := by
    intro l p q
    set G' := fun z => (gE (τ z)).bilinearComp (fderiv ℝ τ z) (fderiv ℝ τ z) with hG'
    have hG'd : DifferentiableAt ℝ G' w := by
      have hc : ContDiffAt ℝ 1 (fun z => gE (τ z)) w := hgE.comp w (hτ.of_le (by norm_num))
      have h1 := hc.clm_comp hDτ
      have h2 := (ContinuousLinearMap.flipₗᵢ ℝ (EuclideanSpace ℝ (Fin d)) E
        ℝ).contDiff.comp_contDiffAt w h1
      have h3 := h2.clm_comp hDτ
      have h4 := (ContinuousLinearMap.flipₗᵢ ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)) ℝ).contDiff.comp_contDiffAt w h3
      refine (h4.differentiableAt (by norm_num)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => ?_)
      ext u v
      rfl
    rw [hG.fderiv_eq, fderiv_apply₂ hG'd]
    have hcomp : HasFDerivAt (fun z => gE (τ z)) (Dg.comp A) w :=
      hgEd.hasFDerivAt.comp w hτd.hasFDerivAt
    have hs := (hcomp.clm_apply
      (hDτd.hasFDerivAt.clm_apply (hasFDerivAt_const (basisVec p) w))).clm_apply
      (hDτd.hasFDerivAt.clm_apply (hasFDerivAt_const (basisVec q) w))
    have he : (fun z => G' z (basisVec p) (basisVec q)) =
        fun z => gE (τ z) (fderiv ℝ τ z (basisVec p)) (fderiv ℝ τ z (basisVec q)) := rfl
    rw [he, hs.fderiv]
    simp
    ring
  have hj3 : ∀ p : Fin d, fderiv ℝ Y w (basisVec p) = lam (A (basisVec p)) := by
    intro p
    rw [hY.fderiv_eq, fderiv_comp w hFd hτd]
    rfl
  have hj4 : ∀ p q : Fin d, iteratedFDeriv ℝ 2 Y w ![basisVec p, basisVec q] =
      H₂ (A (basisVec p)) (A (basisVec q)) + lam (B (basisVec p) (basisVec q)) := by
    intro p q
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hev : fderiv ℝ Y =ᶠ[𝓝 w] fun z => (fderiv ℝ F (τ z)).comp (fderiv ℝ τ z) := by
      have h1 := hY.fderiv (𝕜 := ℝ)
      have h2 : ∀ᶠ z in 𝓝 w, DifferentiableAt ℝ F (τ z) :=
        hτd.continuousAt.eventually ((hF.eventually (by simp)).mono fun y hy =>
          hy.differentiableAt (by norm_num))
      have h3 : ∀ᶠ z in 𝓝 w, DifferentiableAt ℝ τ z :=
        (hτ.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
      filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
      rw [hz1, fderiv_comp z hz2 hz3]
    rw [hev.fderiv_eq]
    have hFτ : HasFDerivAt (fun z => fderiv ℝ F (τ z)) (H₂.comp A) w :=
      ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp
        w hτd.hasFDerivAt
    rw [(hFτ.clm_comp hDτd.hasFDerivAt).fderiv]
    simp
    ring
  -- the index contraction
  set μ : E →L[ℝ] ℝ := (1 / 2 : ℝ) • (Dg (A (basisVec a)) (A (basisVec b)) +
      Dg (A (basisVec b)) (A (basisVec a)) - (Dg.flip (A (basisVec a))).flip (A (basisVec b))) +
      g₀ (B (basisVec a) (basisVec b)) with hμ
  have hsum1 : ∑ k, lam (A (basisVec k)) * ∑ l, (gram g₀ bA)⁻¹ k l *
      ((fderiv ℝ G w (basisVec a) (basisVec b) (basisVec l) +
        fderiv ℝ G w (basisVec b) (basisVec a) (basisVec l) -
        fderiv ℝ G w (basisVec l) (basisVec a) (basisVec b)) / 2) =
      ∑ k, ∑ l, lam (bA k) * (gram g₀ bA)⁻¹ k l * μ (bA l) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hbA k, hbA l, hj2, hj2, hj2]
    simp only [hμ, add_apply, smul_apply, sub_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    rw [hBs (basisVec b) (basisVec a), hBs (basisVec a) (basisVec l),
      hg₀s (A (basisVec b)) (B (basisVec l) (basisVec a)),
      hBs (basisVec b) (basisVec l)]
    ring
  have hsum2 := sum_gram_inv_eq g₀ hg₀s hpos bA ε hdetb hdetε lam μ
  have hsum3 : ∑ k, ∑ l, lam (ε k) * (gram g₀ ε)⁻¹ k l * μ (ε l) =
      ∑ k, ∑ l, lam (ε k) * (gram g₀ ε)⁻¹ k l *
        ((Dg (A (basisVec a)) (ε l) (A (basisVec b)) + Dg (A (basisVec b)) (ε l) (A (basisVec a))
          - Dg (ε l) (A (basisVec a)) (A (basisVec b))) / 2) +
        lam (B (basisVec a) (basisVec b)) := by
    rw [← sum_gram_inv_self g₀ hg₀s hpos ε hdetε lam (B (basisVec a) (basisVec b)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hμ, add_apply, smul_apply, sub_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    rw [hDgs (A (basisVec a)) (ε l), hDgs (A (basisVec b)) (ε l)]
    ring
  unfold jetHess jetChristoffel
  simp only [coordJet]
  rw [hj1, hj4]
  simp only [hj3]
  rw [chartForm_apply]
  linarith [hsum1, hsum2, hsum3]

end Jet

/-! ## The library Hessian at a point, in the chart at that point -/

section Chart

open DifferentialGeometry.Tensor.Coordinates (chartModelBasis chartGramMatrix chartBasisVecFiber
  partialDeriv centeredChartTangentBasis_repr centeredChartTangentEquiv_apply chartGramMatrix_posDef
  scalarOnE scalarOnE_def)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The derivative of the inverse chart is the inverse trivialization of the tangent bundle. -/
theorem mfderiv_extChartAt_symm_eq (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y v =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ
        ((extChartAt 𝓘(ℝ, E) x₀).symm y) v := by
  have hx : (extChartAt 𝓘(ℝ, E) x₀).symm y ∈ (chartAt E x₀).source := by
    rw [← extChartAt_source 𝓘(ℝ, E)]
    exact (extChartAt 𝓘(ℝ, E) x₀).map_target hy
  rw [TangentBundle.symmL_trivializationAt hx, (extChartAt 𝓘(ℝ, E) x₀).right_inv hy]
  simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  rfl

omit [FiniteDimensional ℝ E] in
/-- At the centre of the chart the inverse chart has identity derivative. -/
theorem mfderiv_extChartAt_symm_self (x₀ : M) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ x₀) =
      ContinuousLinearMap.id ℝ _ := by
  have h := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ, E)) (x := x₀)
  simpa [mfderivWithin_univ] using h

theorem chartGramOnE_eq (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (l j : Fin (Module.finrank ℝ E)) :
    chartGramOnE h x₀ l j y = pullbackMetricCoefficients h (extChartAt 𝓘(ℝ, E) x₀).symm y
      (chartModelBasis E l) (chartModelBasis E j) := by
  simp only [chartGramOnE_def, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply,
    chartBasisVecFiber, pullbackMetricCoefficients_apply, mfderiv_extChartAt_symm_eq x₀ hy]

theorem chartGramMatrix_self_eq_gram (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x₀ : M) :
    chartGramMatrix h x₀ x₀ = gram (pullbackMetricCoefficients h (extChartAt 𝓘(ℝ, E) x₀).symm
      (extChartAt 𝓘(ℝ, E) x₀ x₀)) (chartModelBasis E) := by
  ext i j
  have hy := chartGramOnE_eq h x₀ (mem_extChartAt_target x₀) i j
  rw [chartGramOnE_def, extChartAt_to_inv] at hy
  exact hy

/-- **The library Hessian at `x₀` is the chart form in the chart at `x₀`.** -/
theorem hessFun_eq_chartForm (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x₀ : M) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (u v : E) :
    hessFun h f x₀ u v = chartForm (chartModelBasis E)
      (pullbackMetricCoefficients h (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ x₀))
      (fderiv ℝ (pullbackMetricCoefficients h (extChartAt 𝓘(ℝ, E) x₀).symm)
        (extChartAt 𝓘(ℝ, E) x₀ x₀))
      (fderiv ℝ (fun y => f ((extChartAt 𝓘(ℝ, E) x₀).symm y)) (extChartAt 𝓘(ℝ, E) x₀ x₀))
      (fderiv ℝ (fderiv ℝ (fun y => f ((extChartAt 𝓘(ℝ, E) x₀).symm y)))
        (extChartAt 𝓘(ℝ, E) x₀ x₀)) u v := by
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  set y₀ := φ x₀ with hy₀
  set ε := chartModelBasis E with hε
  set gE := pullbackMetricCoefficients h φ.symm with hgE
  set F : E → ℝ := fun y => f (φ.symm y) with hF
  have hT : φ.target ∈ 𝓝 y₀ := extChartAt_target_mem_nhds x₀
  have hgEs : ContDiffAt ℝ ∞ gE y₀ :=
    (contDiffOn_pullback_metric_coefficients h (isOpen_extChartAt_target x₀)
      (contMDiffOn_extChartAt_symm x₀)).contDiffAt hT
  have hFs : ContDiffAt ℝ ∞ F y₀ :=
    (contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
      ).contDiffAt hT
  have hgEd : DifferentiableAt ℝ gE y₀ := hgEs.differentiableAt (by simp)
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) y₀ :=
    (hFs.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hsymm0 : φ.symm y₀ = x₀ := extChartAt_to_inv x₀
  have hinv : chartInvGramMatrix h x₀ x₀ = (gram (gE y₀) ε)⁻¹ := by
    rw [chartInvGramMatrix, chartGramMatrix_self_eq_gram]
  have hpd : ∀ i l j, partialDeriv i (chartGramOnE h x₀ l j) y₀ =
      fderiv ℝ gE y₀ (ε i) (ε l) (ε j) := by
    intro i l j
    have hev : chartGramOnE h x₀ l j =ᶠ[𝓝 y₀] fun y => gE y (ε l) (ε j) := by
      filter_upwards [hT] with y hy using chartGramOnE_eq h x₀ hy l j
    rw [partialDeriv, hev.fderiv_eq, fderiv_apply₂ hgEd]
  have hH : ∀ i j, chartIteratedPartialDeriv (I := 𝓘(ℝ, E)) x₀ f i j y₀ =
      fderiv ℝ (fderiv ℝ F) y₀ (ε i) (ε j) := by
    intro i j
    have hs := hDF.hasFDerivAt.clm_apply (hasFDerivAt_const (ε j) y₀)
    have he : partialDeriv j (scalarOnE (I := 𝓘(ℝ, E)) x₀ f) = fun y => fderiv ℝ F y (ε j) := rfl
    rw [chartIteratedPartialDeriv_def, he, partialDeriv, hs.fderiv]
    simp [-DifferentialGeometry.Tensor.Coordinates.chartModelBasis_apply]
    try rfl
  have h6 : ∀ i j, chartHessianTensor h x₀ f i j x₀ = chartForm ε (gE y₀) (fderiv ℝ gE y₀)
      (fderiv ℝ F y₀) (fderiv ℝ (fderiv ℝ F) y₀) (ε i) (ε j) := by
    intro i j
    rw [chartHessianTensor_def, chartForm_apply]
    simp only [chartChristoffel_def]
    have hsc : scalarOnE (I := 𝓘(ℝ, E)) x₀ f = F := rfl
    rw [← hy₀, hH, hsymm0, hinv, hsc]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hpd]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hpk : partialDeriv k F y₀ = fderiv ℝ F y₀ (ε k) := rfl
    rw [hpk]
    ring
  have hexp : ∀ (Q : E →L[ℝ] E →L[ℝ] ℝ) (u v : E),
      Q u v = ∑ i, ∑ j, ε.repr u i * ε.repr v j * Q (ε i) (ε j) := by
    intro Q u v
    conv_lhs => rw [← ε.sum_repr u, ← ε.sum_repr v]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine (hessFun_apply h f x₀ u v).trans ?_
  rw [hexp]
  have hrep : ∀ z : E, (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis
      (I := 𝓘(ℝ, E)) x₀).repr z = ε.repr z := fun z =>
    (centeredChartTangentBasis_repr x₀ z).trans (congrArg (chartModelBasis E).repr
      ((centeredChartTangentEquiv_apply (I := 𝓘(ℝ, E)) x₀ z).trans
        (tangentSpaceModelContinuousLinearEquiv_apply (I := 𝓘(ℝ, E)) x₀ z)))
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hrep u, hrep v, h6]

end Chart

/-! ## Assembly -/

section Assembly

open DifferentialGeometry.Tensor.Coordinates (chartModelBasis chartGramMatrix_posDef)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A family `L e_a` with invertible Gram matrix and `d = dim E` is a basis. -/
theorem exists_basis_of_det {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] E)
    (g : E →L[ℝ] E →L[ℝ] ℝ) (hd : d = Module.finrank ℝ E)
    (hdet : (Matrix.of fun i j => g (L (basisVec i)) (L (basisVec j))).det ≠ 0) :
    ∃ b : Module.Basis (Fin d) ℝ E, ∀ i, b i = L (basisVec i) := by
  set b₀ := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis with hb₀
  have hb₀i : ∀ i, b₀ i = basisVec i := fun i => by simp [b₀]
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun v hv => ?_
    by_contra hv0
    apply hdet
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨b₀.repr v, fun h0 => hv0 ?_, ?_⟩
    · exact b₀.repr.map_eq_zero_iff.mp (Finsupp.ext fun j => congrFun h0 j)
    · funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      have h0 : g (L (basisVec i)) (L v) = 0 := by rw [hv, map_zero]
      rw [← h0]
      conv_rhs => rw [← b₀.sum_repr v]
      simp only [map_sum, map_smul, smul_eq_mul, hb₀i]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E)) (by simp [hd])).mp hinj
  refine ⟨b₀.map (LinearEquiv.ofBijective (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E)
    ⟨hinj, hsurj⟩), fun i => ?_⟩
  rw [Module.Basis.map_apply, hb₀i]
  rfl

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **The Hessian through `Ψ`.** On the basis `dΨ_w e_a`, the library Hessian of `f` at `Ψ w`
is the coordinate Hessian of `f ∘ Ψ` for the pulled back metric. -/
theorem hessFun_basis_eq_jetHess (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) {d : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin d) → M} {f : M → ℝ} {w : EuclideanSpace ℝ (Fin d)}
    (hΨ : ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ Ψ w) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hdet : (coordJet (pullbackMetricCoefficients h Ψ) (fun v => f (Ψ v)) w).1.det ≠ 0)
    (b : Module.Basis (Fin d) ℝ E)
    (hb : ∀ i, b i = (mfderiv (𝓡 d) 𝓘(ℝ, E) Ψ w : EuclideanSpace ℝ (Fin d) →L[ℝ] E)
      (basisVec i)) (a c : Fin d) :
    hessFun h f (Ψ w) (b a) (b c) =
      jetHess (coordJet (pullbackMetricCoefficients h Ψ) (fun v => f (Ψ v)) w) a c := by
  set x₀ := Ψ w with hx₀
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  set τ : EuclideanSpace ℝ (Fin d) → E := fun v => φ (Ψ v) with hτdef
  set gE := pullbackMetricCoefficients h φ.symm with hgE
  set F : E → ℝ := fun y => f (φ.symm y) with hF
  have hT : φ.target ∈ 𝓝 (φ x₀) := extChartAt_target_mem_nhds x₀
  have hsrc : ∀ᶠ z in 𝓝 w, Ψ z ∈ φ.source :=
    hΨ.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds x₀)
  have hτ : ContDiffAt ℝ ∞ τ w :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt (x := x₀)).comp w hΨ)
  have hgEs : ContDiffAt ℝ ∞ gE (τ w) :=
    (contDiffOn_pullback_metric_coefficients h (isOpen_extChartAt_target x₀)
      (contMDiffOn_extChartAt_symm x₀)).contDiffAt hT
  have hFs : ContDiffAt ℝ ∞ F (τ w) :=
    (contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
      ).contDiffAt hT
  have hsym : ∀ y u v, gE y u v = gE y v u := fun y u v => h.symm _ _ _
  have hpos : ∀ v, v ≠ 0 → 0 < gE (τ w) v v := fun v hv =>
    pullbackMetricCoefficients_pos h (f := (extChartAt 𝓘(ℝ, E) x₀).symm)
      (x := extChartAt 𝓘(ℝ, E) x₀ x₀)
      (by rw [mfderiv_extChartAt_symm_self]; exact fun p q hpq => hpq) hv
  have hmd : ∀ᶠ z in 𝓝 w, MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) Ψ z :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hΨ.of_le (by simp))).mono
      fun z hz => hz.mdifferentiableAt (by simp)
  have hG : pullbackMetricCoefficients h Ψ =ᶠ[𝓝 w]
      fun z => (gE (τ z)).bilinearComp (fderiv ℝ τ z) (fderiv ℝ τ z) := by
    filter_upwards [hmd, hsrc] with z hz1 hz2
    ext u v
    exact (pullbackMetricCoefficients_fderiv_symm h
      (DifferentialGeometry.PartialDiffeomorph.extChartAt 𝓘(ℝ, E) ∞ x₀).symm hz1 hz2 u v).symm
  have hY : (fun v => f (Ψ v)) =ᶠ[𝓝 w] F ∘ τ := by
    filter_upwards [hsrc] with z hz
    simp [F, τ, φ.left_inv hz]
  have hA : ∀ v, mfderiv (𝓡 d) 𝓘(ℝ, E) Ψ w v = fderiv ℝ τ w v := by
    intro v
    have hc := mfderiv_comp (I := 𝓡 d) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) w
      (mdifferentiableAt_extChartAt (mem_chart_source E x₀)) (hΨ.mdifferentiableAt (by simp))
    rw [mfderiv_extChartAt_self, mfderiv_eq_fderiv] at hc
    exact (congrArg (fun T => T v) hc).symm
  have hbA : ∀ i, b i = fderiv ℝ τ w (basisVec i) := fun i => (hb i).trans (hA (basisVec i))
  have hε : (gram (gE (τ w)) (chartModelBasis E)).det ≠ 0 := by
    have h1 := (chartGramMatrix_posDef h x₀ (FiberBundle.mem_baseSet_trivializationAt' x₀)
      ).det_pos.ne'
    rw [chartGramMatrix_self_eq_gram h x₀] at h1
    exact h1
  have hjet := jetHess_eq_chartForm (chartModelBasis E) b (hτ.of_le (by simp))
    (hgEs.of_le (by simp)) (hFs.of_le (by simp)) hsym hpos hε hG hY hbA hdet a c
  have hchart := hessFun_eq_chartForm h x₀ hf (fderiv ℝ τ w (basisVec a))
    (fderiv ℝ τ w (basisVec c))
  rw [hjet, hbA a, hbA c]
  exact hchart

omit [FiniteDimensional ℝ E] in
/-- The inverse of the pulled back metric matrix is the inverse metric in the basis `dΨ e_a`. -/
theorem metricInverseInBasis_coordJet (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) {d : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin d) → M} {Y : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : EuclideanSpace ℝ (Fin d)}
    (hdet : (coordJet (pullbackMetricCoefficients h Ψ) Y w).1.det ≠ 0)
    (b : Module.Basis (Fin d) ℝ E)
    (hb : ∀ i, b i = (mfderiv (𝓡 d) 𝓘(ℝ, E) Ψ w : EuclideanSpace ℝ (Fin d) →L[ℝ] E)
      (basisVec i)) :
    MetricInverseInBasis h (Ψ w) b
      (fun i j => (coordJet (pullbackMetricCoefficients h Ψ) Y w).1⁻¹ i j) := by
  set D := coordJet (pullbackMetricCoefficients h Ψ) Y w with hD
  have hGb : ∀ k l, h.inner (Ψ w) (b k) (b l) = D.1 k l := fun k l => by
    rw [hb, hb]
    rfl
  intro i j
  have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul D.1 (isUnit_iff_ne_zero.mpr hdet)) i) j
  have h2 := congrFun (congrFun (Matrix.mul_nonsing_inv D.1 (isUnit_iff_ne_zero.mpr hdet)) i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h1 h2
  exact ⟨(Finset.sum_congr rfl fun k _ => congrArg (D.1⁻¹ i k * ·) (hGb k j)).trans h1,
    (Finset.sum_congr rfl fun k _ => congrArg (· * D.1⁻¹ k j) (hGb i k)).trans h2⟩

end Assembly

end ChartFormula

/-! ## The two coordinate formulas -/

open ChartFormula

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The Hessian norm through a local diffeomorphism** (`SliceChartHessianFormulaStatement`). -/
theorem sliceChartHessianFormula [NeZero (Module.finrank ℝ E)] :
    SliceChartHessianFormulaStatement.{u} E := by
  intro M _ _ _ _ _ h d Ψ f w hd hΨ hf hdet
  set D := coordJet (pullbackMetricCoefficients h Ψ) (fun v => f (Ψ v)) w with hD
  obtain ⟨b, hb⟩ := exists_basis_of_det (E := E)
    (mfderiv (𝓡 d) 𝓘(ℝ, E) Ψ w : EuclideanSpace ℝ (Fin d) →L[ℝ] E)
    (h.inner (Ψ w) : E →L[ℝ] E →L[ℝ] ℝ) hd hdet
  have hinv := metricInverseInBasis_coordJet h hdet b hb
  have key : ∀ i j, hessTensorAt h f (Ψ w) (fun a : Fin 2 => if a = 0 then b i else b j) =
      jetHess D i j := fun i j =>
    (hessTensorAt_apply h f (Ψ w) (b i) (b j)).trans
      (hessFun_basis_eq_jetHess h hΨ hf hdet b hb i j)
  rw [normSq0S_two_eq_coord h (Ψ w) b _ hinv]
  unfold jetHessNormSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  exact congrArg₂ (fun x y => D.1⁻¹ i k * D.1⁻¹ j l * x * y) (key i j) (key k l)

/-- **The Laplacian through a local diffeomorphism** (`SliceChartLaplacianFormulaStatement`). -/
theorem sliceChartLaplacianFormula : SliceChartLaplacianFormulaStatement.{u} E := by
  intro M _ _ _ _ _ h d Ψ f w hd hΨ hf hdet
  set D := coordJet (pullbackMetricCoefficients h Ψ) (fun v => f (Ψ v)) w with hD
  obtain ⟨b, hb⟩ := exists_basis_of_det (E := E)
    (mfderiv (𝓡 d) 𝓘(ℝ, E) Ψ w : EuclideanSpace ℝ (Fin d) →L[ℝ] E)
    (h.inner (Ψ w) : E →L[ℝ] E →L[ℝ] ℝ) hd hdet
  have hinv := metricInverseInBasis_coordJet h hdet b hb
  rw [lap_eq_hess_on h isOpen_univ hf.contMDiffOn (mem_univ _),
    metricTracePair0SAt_eq_sum_basis h b _ hinv]
  unfold jetLaplacian
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (D.1⁻¹ i j * ·) ((hessTensorAt_apply h f (Ψ w) (b i) (b j)).trans
    (hessFun_basis_eq_jetHess h hΨ hf hdet b hb i j))

/-- **`∇²y∞ = 0`** over the single-time Hessian smallness of the rows alone. -/
theorem strongSplittingSliceHessian_of_sliceRowHessianSmall [NeZero (Module.finrank ℝ E)]
    {k : ℕ} (hS : SliceRowHessianSmallStatement.{u} E k) :
    StrongSplittingSliceHessianStatement.{u} E k :=
  strongSplittingSliceHessian_of_rowSmall sliceChartHessianFormula
    (fun _ _ => sliceChartHessianFormula) hS

/-- **`∂_t yⁱ → 0` on chart images of compacta** over the single-time Hessian smallness of
the rows alone. -/
theorem strongSplittingSliceTime_of_sliceRowHessianSmall [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (hS : SliceRowHessianSmallStatement.{u} E k) :
    StrongSplittingSliceTimeStatement.{u} E k :=
  strongSplittingSliceTime_of_rowSmall sliceChartHessianFormula
    (fun _ _ => sliceChartHessianFormula) sliceChartLaplacianFormula
    (fun _ => sliceChartLaplacianFormula) hS
end RicciFlow.Bamler.Structure
