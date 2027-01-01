/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartCoordHeatDriftChildren
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartFormula
import RicciFlow.Analysis.Calculus.ProductSliceDerivatives

/-! # Child (a2-iii-1), the chart heat equation with the time-vector drift, proved

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10` (line 7129).

We prove the three generic children of `CentredChartCoordHeatDriftChildren.lean`:

* `chartHeatTimeChain` (`ChartHeatTimeChainStatement`): the chain rule through
  `x ↦ (t₀ + x_s, Φ x)` and `mfderiv_prod_eq_add_apply`;
* `gramTimeVector` (`GramTimeVectorStatement`): `L` is injective because its Gram matrix is
  invertible, hence onto (`d = dim E`); `v = L β` and `G⁻¹ τ = G⁻¹ Gᵀ β = β`;
* `movingSliceLaplacian` (`MovingSliceLaplacianStatement`): `sliceChartLaplacianFormula`, with
  the jets of the slice rewritten as joint jets (`fderiv_left_slice_eq_comp_inl`,
  `hessian_left_slice_apply`);

and conclude `centredChartCoordHeatDrift : CentredChartCoordHeatDriftStatement E`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **The time chain rule**, proved. -/
theorem chartHeatTimeChain : ChartHeatTimeChainStatement.{u} E := by
  intro M _ _ _ d u Φ t₀ D x hΦ hu hD w
  have hτh : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin d) × ℝ => t₀ + x'.2)
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ) x :=
    hasFDerivAt_snd.const_add t₀
  have hτ := hτh.hasMFDerivAt.mdifferentiableAt
  have hγ := hτ.prodMk hΦ
  have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × ℝ) 𝓘(ℝ, ℝ)
      (Function.uncurry u ∘ fun x' : EuclideanSpace ℝ (Fin d) × ℝ => (t₀ + x'.2, Φ x')) x w =
      fderiv ℝ (fun x' : EuclideanSpace ℝ (Fin d) × ℝ => u (t₀ + x'.2) (Φ x')) x w := by
    rw [mfderiv_eq_fderiv]
    rfl
  have e2 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × ℝ) 𝓘(ℝ, ℝ)
      (Function.uncurry u ∘ fun x' : EuclideanSpace ℝ (Fin d) × ℝ => (t₀ + x'.2, Φ x')) x w =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) (Function.uncurry u) (t₀ + x.2, Φ x)
        (((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).prod
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × ℝ) 𝓘(ℝ, E) Φ x)) w) := by
    have H := DFunLike.congr_fun (HasMFDerivAt.comp
      (f := fun x' : EuclideanSpace ℝ (Fin d) × ℝ => (t₀ + x'.2, Φ x')) x
      hu.hasMFDerivAt hγ.hasMFDerivAt).mfderiv w
    rw [mfderiv_prodMk hτ hΦ, hτh.hasMFDerivAt.mfderiv] at H
    exact H
  have e3 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) (Function.uncurry u) (t₀ + x.2, Φ x)
      (((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).prod
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × ℝ) 𝓘(ℝ, E) Φ x)) w) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => u t (Φ x)) (t₀ + x.2) w.2 +
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (u (t₀ + x.2)) (Φ x)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × ℝ) 𝓘(ℝ, E) Φ x w) :=
    mfderiv_prod_eq_add_apply hu
  have e4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => u t (Φ x)) (t₀ + x.2) w.2 = w.2 * D :=
    (DFunLike.congr_fun hD.hasFDerivAt.hasMFDerivAt.mfderiv w.2).trans (by
      change (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) D) w.2 = w.2 * D
      simp)
  have hsum := hmf.symm.trans (e2.trans e3)
  rw [hsum, e4]
  exact add_sub_cancel_left _ _

/-- **Solving for the time vector**, proved. -/
theorem gramTimeVector : GramTimeVectorStatement E := by
  intro d B L v ℓ G τ Df hd hB hG hτ hDf hdet
  have hexp : ∀ ξ : EuclideanSpace ℝ (Fin d),
      L ξ = ∑ k, ξ k • L (EuclideanSpace.single k 1) := by
    intro ξ
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr ξ]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  have hBG : ∀ (ξ : EuclideanSpace ℝ (Fin d)) (m : Fin d),
      B (L ξ) (L (EuclideanSpace.single m 1)) = ∑ k, ξ k * G k m := by
    intro ξ m
    rw [hexp ξ]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, ← hG]
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun ξ hξ => ?_
    have hv : Matrix.vecMul (fun k => ξ k) G = 0 := by
      funext m
      have h1 := hBG ξ m
      rw [hξ, map_zero, _root_.zero_apply] at h1
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      exact h1.symm
    have h0 := Matrix.eq_zero_of_vecMul_eq_zero hdet hv
    ext k
    simpa using congrFun h0 k
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  obtain ⟨β, hβ⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr
    (f := (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E))).1 hinj v
  have hβ' : L β = v := hβ
  have hsymG : ∀ a b, G a b = G b a := fun a b => by rw [hG, hG, hB]
  have hα : ∀ k, ∑ m, G⁻¹ k m * τ m = β k := by
    intro k
    have hu : IsUnit G.det := isUnit_iff_ne_zero.2 hdet
    have h1 : Matrix.mulVec G⁻¹ (Matrix.mulVec G (fun k => β k)) = fun k => β k := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hu, Matrix.one_mulVec]
    have h2 := congrFun h1 k
    simp only [Matrix.mulVec, dotProduct] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hτ m, ← hβ', hBG β m]
    congr 1
    exact Finset.sum_congr rfl fun k' _ => by rw [hsymG k' m]; ring
  calc ℓ v = ℓ (L β) := by rw [hβ']
    _ = ∑ k, β k * ℓ (L (EuclideanSpace.single k 1)) := by
        rw [hexp β, map_sum]
        simp only [map_smul, smul_eq_mul]
    _ = ∑ k, (∑ m, G⁻¹ k m * τ m) * Df k :=
        Finset.sum_congr rfl fun k _ => by rw [hα k, hDf k]

/-- **The Laplacian in a moving slice**, proved. -/
theorem movingSliceLaplacian : MovingSliceLaplacianStatement.{u} E := by
  intro M _ _ _ _ _ g d Ψ f U F G x hd hU hxU hΨ hf hFs hGs hF2 hGd hdet
  have hΨx : ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ Ψ x.1 := (hΨ x.1 hxU).contMDiffAt (hU.mem_nhds hxU)
  have hP : DifferentiableAt ℝ (pullbackMetricCoefficients g Ψ) x.1 :=
    ((contDiffOn_pullback_metric_coefficients g hU hΨ).contDiffAt
      (hU.mem_nhds hxU)).differentiableAt (by simp)
  have hFd : DifferentiableAt ℝ F x := hF2.differentiableAt (by norm_num)
  have hslice : (fun v => f (Ψ v)) = fun z => F (z, x.2) := funext fun z => (hFs z).symm
  have hJ1 : (coordJet (pullbackMetricCoefficients g Ψ) (fun v => f (Ψ v)) x.1).1 = G x := by
    ext a b
    exact (hGs x.1 a b).symm
  have hJ2 : ∀ l a b : Fin d,
      (coordJet (pullbackMetricCoefficients g Ψ) (fun v => f (Ψ v)) x.1).2.1 l a b =
        fderiv ℝ (fun x' => G x' a b) x (EuclideanSpace.single l 1, 0) := by
    intro l a b
    have e1 : fderiv ℝ (fun x' => G x' a b) x (EuclideanSpace.single l 1, 0) =
        fderiv ℝ (fun z => G (z, x.2) a b) x.1 (EuclideanSpace.single l 1) := by
      rw [fderiv_left_slice_eq_comp_inl (f := fun x' => G x' a b) (x := x.1) (y := x.2)
        (hGd a b)]
      rfl
    have e2 : (fun z => G (z, x.2) a b) = fun z => pullbackMetricCoefficients g Ψ z
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) :=
      funext fun z => hGs z a b
    have e3 : fderiv ℝ (pullbackMetricCoefficients g Ψ) x.1 (EuclideanSpace.single l 1)
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
        fderiv ℝ (fun z => pullbackMetricCoefficients g Ψ z (EuclideanSpace.single a 1)
          (EuclideanSpace.single b 1)) x.1 (EuclideanSpace.single l 1) := by
      have h := (hP.hasFDerivAt.clm_apply
        (hasFDerivAt_const (EuclideanSpace.single a (1 : ℝ)) x.1)).clm_apply
          (hasFDerivAt_const (EuclideanSpace.single b (1 : ℝ)) x.1)
      rw [h.fderiv]
      simp
    change fderiv ℝ (pullbackMetricCoefficients g Ψ) x.1 (EuclideanSpace.single l 1)
      (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) = _
    rw [e3, e1, e2]
  have hJ3 : ∀ k : Fin d,
      (coordJet (pullbackMetricCoefficients g Ψ) (fun v => f (Ψ v)) x.1).2.2.1 k =
        fderiv ℝ F x (EuclideanSpace.single k (1 : ℝ), 0) := by
    intro k
    change fderiv ℝ (fun v => f (Ψ v)) x.1 (EuclideanSpace.single k 1) = _
    rw [hslice, fderiv_left_slice_eq_comp_inl (x := x.1) (y := x.2) hFd]
    rfl
  have hJ4 : ∀ a b : Fin d,
      (coordJet (pullbackMetricCoefficients g Ψ) (fun v => f (Ψ v)) x.1).2.2.2 a b =
        iteratedFDeriv ℝ 2 F x
          ![(EuclideanSpace.single a (1 : ℝ), 0), (EuclideanSpace.single b (1 : ℝ), 0)] := by
    intro a b
    change iteratedFDeriv ℝ 2 (fun v => f (Ψ v)) x.1
      ![EuclideanSpace.single a 1, EuclideanSpace.single b 1] = _
    rw [hslice, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hessian_left_slice_apply (x := x.1) (y := x.2) hF2 _ _
  have hdet' : (coordJet (pullbackMetricCoefficients g Ψ) (fun v => f (Ψ v)) x.1).1.det ≠ 0 := by
    rw [hJ1]
    exact hdet
  rw [sliceChartLaplacianFormula (E := E) M g d Ψ f x.1 hd hΨx hf hdet']
  unfold jetLaplacian jetHess jetChristoffel
  rw [hJ1]
  simp only [hJ2, hJ3, hJ4]

/-- **Child (a2-iii-1), proved.** -/
theorem centredChartCoordHeatDrift : CentredChartCoordHeatDriftStatement.{u} E :=
  centredChartCoordHeatDrift_of_children chartHeatTimeChain gramTimeVector movingSliceLaplacian

end RicciFlow.Bamler.Structure
