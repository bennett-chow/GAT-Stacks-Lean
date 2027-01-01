/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FrameDefectChartC2Tendsto
import RicciFlow.Analysis.Heat.ChartCurvatureFormulas
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartFormula

/-! # (T-c1) Naturality of the frame defect in a local parametrization, split (J746)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof second paragraph (l.5612–5613).

`FrameDefectJetNaturalityStatement` (`FrameDefectChartC2Tendsto.lean:137`, frozen, generic
Riemannian geometry) is closed here (`frameDefectJetNaturality_of_hess`) over ONE named child:

* (T-c1a) `FrameDefectHessJetStatement`: for `φ : ℝ^d → M` smooth with injective differential
  on an open `U ∋ y₀`, `dim M = d`, and `f` smooth at `φ y₀`,
  `∇²f(dφ bᵢ, dφ bⱼ) = ∂ᵢ∂ⱼ(f ∘ φ) - Γᵏᵢⱼ ∂ₖ(f ∘ φ)` at `y₀`, `b = chartModelBasis ℝ^d`,
  `Γ = jetChristoffel` of the `2`-jet of the pulled back coefficients. OPEN.

Proved here:

* (T-c1b) `frameGram_sum_sq`: for a `g₀`-orthonormal frame `e` of `dim T` vectors, a basis `c`
  with Gram matrix `G` and a bilinear form `A`, `∑ A(e_a, e_b)² = G^{ia} G^{jc} A_{ij} A_{ac}`
  (two applications of the basis independence `ChartFormula.sum_gram_inv_eq`).
* (T-c1r) `ricciTensor_pull_basis_eq_jetRicci`: `Ric(dφ bᵢ, dφ bⱼ) = jetRicci` of the coefficient
  `2`-jet, for a model space `E` that is only normed (the proof of
  `ricciTensor_pull_eq_ricciJetFormula`, which assumes an inner product on `E`).
* the glue: every orthonormal frame gives the same value, and frames exist.

Consumer: `thm1569_four_coneALE_noCSR_frameHess` (Theorem 15.69 at `Δ = 4`, hDevWA-free, over
(T-c1a), `hK`, `hP`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry Bundle
open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.ChartCurvature
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## (T-c1b) The orthonormal-frame Gram identity -/

/-- **(T-c1b) Gram identity.** For a positive definite symmetric `g₀`, a `g₀`-orthonormal family
`e` of `dim T` vectors, a basis `c` with invertible Gram matrix `G` and a bilinear form `A`:
`∑_{a,b} A(e_a, e_b)² = ∑ G^{ia} G^{jc} A(cᵢ, cⱼ) A(c_a, c_c)`. -/
theorem frameGram_sum_sq {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] {n m : ℕ} (g₀ : T →L[ℝ] T →L[ℝ] ℝ)
    (hsymm : ∀ u v, g₀ u v = g₀ v u) (hpos : ∀ v, v ≠ 0 → 0 < g₀ v v)
    (e : Fin n → T) (he : ∀ j k, g₀ (e j) (e k) = if j = k then 1 else 0)
    (hn : n = Module.finrank ℝ T) (c : Module.Basis (Fin m) ℝ T)
    (hc : (ChartFormula.gram g₀ c).det ≠ 0) (A : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) :
    ∑ j, ∑ k, A (e j) (e k) ^ 2 =
      ∑ i, ∑ j, ∑ a, ∑ b, (ChartFormula.gram g₀ c)⁻¹ i a *
        (ChartFormula.gram g₀ c)⁻¹ j b * A (c i) (c j) * A (c a) (c b) := by
  have hli : LinearIndependent ℝ e := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
    have h := congrArg (fun v => g₀ v (e i)) ha
    simpa [map_sum, he] using h
  let eB : Module.Basis (Fin n) ℝ T := Module.Basis.mk hli
    (hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hn])).ge
  have heB : ∀ i, eB i = e i := fun i => by simp [eB]
  have hge : ChartFormula.gram g₀ eB = 1 := by
    ext j k
    simp [ChartFormula.gram, heB, he, Matrix.one_apply]
  have hde : (ChartFormula.gram g₀ eB).det ≠ 0 := by rw [hge]; simp
  set Gi := (ChartFormula.gram g₀ c)⁻¹ with hGi
  have hcontr : ∀ lam μ : T →L[ℝ] ℝ,
      ∑ k, ∑ l, lam (c k) * Gi k l * μ (c l) = ∑ k, lam (e k) * μ (e k) := by
    intro lam μ
    rw [hGi, ChartFormula.sum_gram_inv_eq g₀ hsymm hpos c eB hc hde lam μ, hge, inv_one]
    simp [Matrix.one_apply, heB]
  have h1 : ∀ i a, ∑ j, ∑ b, Gi i a * Gi j b * A (c i) (c j) * A (c a) (c b) =
      Gi i a * ∑ k, A (c i) (e k) * A (c a) (e k) := by
    intro i a
    have h := hcontr (LinearMap.toContinuousLinearMap (A (c i)))
      (LinearMap.toContinuousLinearMap (A (c a)))
    simp only [LinearMap.coe_toContinuousLinearMap'] at h
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have h2 : ∀ k, ∑ j, A (e j) (e k) ^ 2 =
      ∑ i, ∑ a, A (c i) (e k) * Gi i a * A (c a) (e k) := by
    intro k
    have h := hcontr (LinearMap.toContinuousLinearMap (A.flip (e k)))
      (LinearMap.toContinuousLinearMap (A.flip (e k)))
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.flip_apply] at h
    rw [h]
    exact Finset.sum_congr rfl fun j _ => by ring
  calc ∑ j, ∑ k, A (e j) (e k) ^ 2 = ∑ k, ∑ j, A (e j) (e k) ^ 2 := Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ a, A (c i) (e k) * Gi i a * A (c a) (e k) :=
        Finset.sum_congr rfl fun k _ => h2 k
    _ = ∑ i, ∑ a, ∑ k, A (c i) (e k) * Gi i a * A (c a) (e k) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, Gi i a * Gi j b * A (c i) (c j) * A (c a) (c b) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
        rw [h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-! ## (T-c1r) The Ricci tensor on the parametrization basis -/

open DifferentialGeometry.Geometry.Connection (chartLeviCivitaGoodSet
  chartLeviCivitaGoodSet_eq_extChartAt_source ricciTensor_chartBasisVec_alpha_eq) in
/-- **(T-c1r) The Ricci tensor in a local parametrization, on the basis vectors.** If
`ψ : ℝ^d → M` is smooth with injective differential on an open `U ∋ y₀` and `d = dim M`, then
`Ric_g(dψ bᵢ, dψ bₖ) = jetRicci b (j²_{y₀} coefficientGram (ψ^* g)) i k`, `b = chartModelBasis`.
The model space `E` is only normed (the proof of `ricciTensor_pull_eq_ricciJetFormula`). -/
theorem ricciTensor_pull_basis_eq_jetRicci {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → M}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hψ : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ ψ U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ y))
    (hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E)
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ U)
    (i k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
    ricciTensor g (ψ y₀)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ y₀ (chartModelBasis (EuclideanSpace ℝ (Fin d)) i))
        (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ y₀ (chartModelBasis (EuclideanSpace ℝ (Fin d)) k)) =
      DifferentialGeometry.Analysis.jetRicci (chartModelBasis (EuclideanSpace ℝ (Fin d)))
        (jet2 (coefficientGram (pullbackMetricCoefficients g ψ)) y₀) i k := by
  let W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hU⟩
  let Ψ : W → M := fun x => ψ x
  have hΨ : ContMDiff (𝓡 d) 𝓘(ℝ, E) ∞ Ψ :=
    hψ.comp_contMDiff contMDiff_subtype_val (fun x => x.2)
  have hdΨ (x : W) (u : EuclideanSpace ℝ (Fin d)) :
      mfderiv (𝓡 d) 𝓘(ℝ, E) Ψ x u = mfderiv (𝓡 d) 𝓘(ℝ, E) ψ x u := by
    have hψx : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) ψ (x : EuclideanSpace ℝ (Fin d)) :=
      ((hψ x x.2).contMDiffAt (hU.mem_nhds x.2)).mdifferentiableAt (by simp)
    have hval : MDifferentiableAt (𝓡 d) (𝓡 d) (Subtype.val : W → EuclideanSpace ℝ (Fin d)) x :=
      (contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
    have h := mfderiv_comp x hψx hval
    change mfderiv (𝓡 d) 𝓘(ℝ, E) (ψ ∘ Subtype.val) x u = _
    rw [h]
    change mfderiv (𝓡 d) 𝓘(ℝ, E) ψ x (mfderiv (𝓡 d) (𝓡 d) Subtype.val x u) = _
    rw [DifferentialGeometry.mfderiv_subtype_val_apply (I := 𝓡 d) W x u]
  have hloc : IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ Ψ :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv Ψ hΨ
      (fun x u u' huu => hinj x x.2 ((hdΨ x u).symm.trans (huu.trans (hdΨ x u')))) hdim
  let h := DifferentialGeometry.localPullMetric g Ψ hloc
  let p : W := ⟨y₀, hy₀⟩
  have h1 : ricciTensor h p (chartModelBasis (EuclideanSpace ℝ (Fin d)) i)
        (chartModelBasis (EuclideanSpace ℝ (Fin d)) k) =
      ricciTensor g (ψ y₀)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ y₀ (chartModelBasis (EuclideanSpace ℝ (Fin d)) i))
        (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ y₀ (chartModelBasis (EuclideanSpace ℝ (Fin d)) k)) := by
    refine (ricciTensor_localPull g Ψ hloc p _ _).trans ?_
    rw [hdΨ, hdΨ]
  have hpe : extChartAt (𝓡 d) p p = y₀ := rfl
  have hgram (z : W) (l m : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) :
      chartGramMatrix h p z l m = pullbackMetricCoefficients g ψ (z : EuclideanSpace ℝ (Fin d))
        (chartModelBasis _ l) (chartModelBasis _ m) := by
    rw [chartGramMatrix_apply, ChartScalar.chartBasisVecFiber_opens_model' W p z l,
      ChartScalar.chartBasisVecFiber_opens_model' W p z m]
    refine (DifferentialGeometry.localPullMetric_inner g Ψ hloc z _ _).trans ?_
    rw [hdΨ, hdΨ]
    rfl
  have hev : chartGramPi h p =ᶠ[𝓝 y₀] coefficientGram (pullbackMetricCoefficients g ψ) := by
    have ht := extChartAt_target_mem_nhds (I := 𝓡 d) p
    rw [hpe] at ht
    filter_upwards [ht] with y hy
    funext l m
    rw [chartGramPi_apply, DifferentialGeometry.Geometry.Operator.chartGramOnE_def, hgram,
      ChartScalar.extChartAt_opens_model_symm' W p hy, coefficientGram_apply]
  have hgood : p ∈ chartLeviCivitaGoodSet (I := 𝓡 d) p := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := 𝓡 d) p]
    exact mem_extChartAt_source p
  have h2 := ricciTensor_chartBasisVec_alpha_eq h p i k hgood
  rw [ChartScalar.chartBasisVecFiber_opens_model' W p p i,
    ChartScalar.chartBasisVecFiber_opens_model' W p p k,
    ChartScalar.ricci_eq_jet' h p (mem_extChartAt_target p) i k, hpe,
    jet2_congr_of_eventuallyEq hev] at h2
  exact h1.symm.trans h2

/-! ## (T-c1a) The child: the Hessian on the parametrization basis -/

/-- **(T-c1a) The Hessian in a local parametrization, on the basis vectors** (generic).
With `φ : ℝ^d → M` smooth with injective differential on an open `U ∋ y₀`, `d = dim M`, and `f`
`C^∞` at `φ y₀`: for `b = chartModelBasis ℝ^d`, `G` the `2`-jet at `y₀` of the coefficients
`z ↦ (g(dφ bₗ, dφ bₘ))ₗₘ` and `F = f ∘ φ`,
`∇²f(dφ bᵢ, dφ bⱼ) = ∂ᵢ∂ⱼF(y₀) - ∑ₖ Γᵏᵢⱼ ∂ₖF(y₀)`, `Γ = jetChristoffel b G`
(`Γᵏᵢⱼ = ½ G^{kl}(∂ᵢG_{lj} + ∂ⱼG_{li} - ∂ₗG_{ij})`); `∇² = hessFun`.

*Why true.* `hessFun g f x` is, by definition, the chart Hessian `∂²F̃ - Γ̃ ∂F̃` in the preferred
chart `κ` at `x = φ y₀` (`F̃ = f ∘ κ⁻¹`); with `τ = κ ∘ φ`, `F = F̃ ∘ τ` and `φ^* g = τ^* g̃` near
`y₀`, so the chain rule (`ChartFormula.jetHess_eq_chartForm`: the `D²τ` terms of `∂²F` and of
`Γ` cancel) gives the coordinate Hessian of `F` for `φ^* g` on `(eₐ, e_c)`
(`ChartFormula.hessFun_basis_eq_jetHess`); both sides are bilinear, and the basis independence
of `chartForm` (`ChartFormula.sum_gram_inv_eq`) moves it to `b`.
*Implementation gaps.* `hessFun_basis_eq_jetHess` / `hessFun_eq_chartForm` assume `f` globally
smooth and `E` an inner product space; both only use `F̃` `C²` at the chart centre (as in
`chartCentreLaplacianJet`), so the proofs copy with `ContMDiffAt` and a normed `E`.
*Model:* `φ = id`, `M = ℝ^d` Euclidean: `Γ = 0`, both sides `∂ᵢ∂ⱼ f`.
*Size:* 120–180 lines; split: (a1) `hessFun_eq_chartForm` for `f` `C^∞` at the point, normed `E`
(copy, 70); (a2) `hessFun_basis_eq_jetHess` likewise (copy, 50); (a3) standard basis to `b`
through `jetHess_eq_chartForm` with `τ = id` and bilinearity (40). -/
def FrameDefectHessJetStatement.{v, w} : Prop :=
  ∀ {d : ℕ} {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : M → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → M) (U : Set (EuclideanSpace ℝ (Fin d)))
    (y₀ : EuclideanSpace ℝ (Fin d)),
    d = Module.finrank ℝ E → IsOpen U → y₀ ∈ U → ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ φ U →
    (∀ y ∈ U, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) φ y)) →
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f (φ y₀) →
    ∀ i j, hessFun g f (φ y₀)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) φ y₀ (chartModelBasis (EuclideanSpace ℝ (Fin d)) i))
        (mfderiv (𝓡 d) 𝓘(ℝ, E) φ y₀ (chartModelBasis (EuclideanSpace ℝ (Fin d)) j)) =
      (jet2 (f ∘ φ) y₀).2.2 (chartModelBasis (EuclideanSpace ℝ (Fin d)) i)
          (chartModelBasis (EuclideanSpace ℝ (Fin d)) j) -
        ∑ k, DifferentialGeometry.Analysis.jetChristoffel
            (chartModelBasis (EuclideanSpace ℝ (Fin d)))
            (jet2 (coefficientGram (Geometry.pullbackMetricCoefficients g φ)) y₀) i j k *
          (jet2 (f ∘ φ) y₀).2.1 (chartModelBasis (EuclideanSpace ℝ (Fin d)) k)

/-! ## The glue -/

/-- **(T-c1) `FrameDefectJetNaturalityStatement` over (T-c1a)**: on the basis `cᵢ = dφ bᵢ` the
defect tensor `Ric + ∇²f - κ g` has the entries `frameDefectJetTensor` (Ricci (T-c1r), Hessian
(T-c1a), metric by definition), and every orthonormal frame gives the contraction
`frameDefectJet` (T-c1b); frames exist, so the supremum is that value. -/
theorem frameDefectJetNaturality_of_hess.{v, w} (hH : FrameDefectHessJetStatement.{v, w}) :
    FrameDefectJetNaturalityStatement.{v, w} := by
  intro d E _ _ _ M _ _ _ _ _ g f κ φ U y₀ hd hU hy₀ hφ hinj hf
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] E := mfderiv (𝓡 d) 𝓘(ℝ, E) φ y₀
  have hLinj : Function.Injective L := hinj y₀ hy₀
  have hLsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E)) hdim).mp hLinj
  let c : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))) ℝ E :=
    (chartModelBasis (EuclideanSpace ℝ (Fin d))).map
      (LinearEquiv.ofBijective (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E) ⟨hLinj, hLsurj⟩)
  have hc : ∀ i, c i =
      mfderiv (𝓡 d) 𝓘(ℝ, E) φ y₀ (chartModelBasis (EuclideanSpace ℝ (Fin d)) i) := fun i => by
    simp only [c, Module.Basis.map_apply]
    rfl
  let R : E →L[ℝ] E →L[ℝ] ℝ := ricciTensor g (φ y₀)
  let G : E →L[ℝ] E →L[ℝ] ℝ := g.inner (φ y₀)
  let H : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := hessFun g f (φ y₀)
  have hgram : ChartFormula.gram G c = Matrix.of
      (jet2 (coefficientGram (Geometry.pullbackMetricCoefficients g φ)) y₀).1 := by
    ext i j
    simp only [ChartFormula.gram, Matrix.of_apply, hc]
    rfl
  have hdet : (ChartFormula.gram G c).det ≠ 0 := by
    rw [hgram]
    exact ChartScalar.det_coefficientGram_ne_zero' fun v hv =>
      Geometry.pullbackMetricCoefficients_pos g (hinj y₀ hy₀) hv
  let A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => R u v + H u v - κ * G u v)
      (fun u₁ u₂ v => by simp only [map_add, add_apply, LinearMap.add_apply]; ring)
      (fun a u v => by simp only [map_smul, smul_apply, LinearMap.smul_apply, smul_eq_mul]; ring)
      (fun u v₁ v₂ => by simp only [map_add]; ring)
      (fun a u v => by simp only [map_smul, smul_eq_mul]; ring)
  have hA : ∀ i j, A (c i) (c j) = frameDefectJetTensor (EuclideanSpace ℝ (Fin d)) κ
      (jet2 (coefficientGram (Geometry.pullbackMetricCoefficients g φ)) y₀)
      (jet2 (f ∘ φ) y₀) i j := by
    intro i j
    have hR : R (c i) (c j) = DifferentialGeometry.Analysis.jetRicci
        (chartModelBasis (EuclideanSpace ℝ (Fin d)))
        (jet2 (coefficientGram (Geometry.pullbackMetricCoefficients g φ)) y₀) i j := by
      rw [hc, hc]
      exact ricciTensor_pull_basis_eq_jetRicci g hU hφ hinj hdim hy₀ i j
    have hHij := hH g f φ U y₀ hd hU hy₀ hφ hinj hf i j
    have hH' : H (c i) (c j) = hessFun g f (φ y₀)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) φ y₀ (chartModelBasis (EuclideanSpace ℝ (Fin d)) i))
        (mfderiv (𝓡 d) 𝓘(ℝ, E) φ y₀ (chartModelBasis (EuclideanSpace ℝ (Fin d)) j)) := by
      rw [hc, hc]
      rfl
    have hG : G (c i) (c j) =
        (jet2 (coefficientGram (Geometry.pullbackMetricCoefficients g φ)) y₀).1 i j := by
      rw [hc, hc]
      rfl
    change R (c i) (c j) + H (c i) (c j) - κ * G (c i) (c j) = _
    rw [hR, hH', hHij, hG]
    rfl
  have hS : ∀ e : Fin (Module.finrank ℝ E) → TangentSpace 𝓘(ℝ, E) (φ y₀),
      (∀ j k, g.inner (φ y₀) (e j) (e k) = if j = k then 1 else 0) →
      ∑ j, ∑ k, (metricRicciAt g (φ y₀) (vec2 (e j) (e k)) + hessFun g f (φ y₀) (e j) (e k) -
        κ * g.inner (φ y₀) (e j) (e k)) ^ 2 =
        frameDefectJet (EuclideanSpace ℝ (Fin d)) κ
          (jet2 (coefficientGram (Geometry.pullbackMetricCoefficients g φ)) y₀)
          (jet2 (f ∘ φ) y₀) := by
    intro e he
    have h1 := frameGram_sum_sq (T := E) G (fun u v => g.symm (φ y₀) u v)
      (fun v hv => g.pos (φ y₀) v hv) e he rfl c hdet A
    have h0 : ∑ j, ∑ k, (metricRicciAt g (φ y₀) (vec2 (e j) (e k)) +
        hessFun g f (φ y₀) (e j) (e k) - κ * g.inner (φ y₀) (e j) (e k)) ^ 2 =
        ∑ j, ∑ k, A (e j) (e k) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [metricRicciAt_apply_eq_ricciTensor]
      rfl
    rw [h0, h1, hgram]
    unfold frameDefectJet
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hA i j, hA a l]
  unfold thm1569FrameDefect
  obtain ⟨e₀, he₀⟩ := thm1569_exists_orthonormalFrame g (φ y₀)
  refine le_antisymm (iSup₂_le fun e he => by rw [hS e he]) ?_
  exact le_iSup₂_of_le (f := fun (e : Fin (Module.finrank ℝ E) → TangentSpace 𝓘(ℝ, E) (φ y₀))
    (_ : ∀ j k, g.inner (φ y₀) (e j) (e k) = if j = k then 1 else 0) =>
      ENNReal.ofReal (∑ j, ∑ k, (metricRicciAt g (φ y₀) (vec2 (e j) (e k)) +
        hessFun g f (φ y₀) (e j) (e k) - κ * g.inner (φ y₀) (e j) (e k)) ^ 2)) e₀ he₀
    (by rw [hS e₀ he₀])

/-! ## Consumer -/

/-- **Theorem 15.69 at `Δ = 4` in every dimension over (T-c1a), `hK`, `hP`** (hDevWA-free):
J738's `thm1569_four_coneALE_noCSR_frameC1` with (T-c1) from `frameDefectJetNaturality_of_hess`. -/
theorem thm1569_four_coneALE_noCSR_frameHess
    (hH : FrameDefectHessJetStatement.{0, 0})
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4) :
    ∀ (n : ℕ) [NeZero n], Thm1569Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  thm1569_four_coneALE_noCSR_frameC1 (frameDefectJetNaturality_of_hess hH) hK hP

end RicciFlow.Bamler.Structure
