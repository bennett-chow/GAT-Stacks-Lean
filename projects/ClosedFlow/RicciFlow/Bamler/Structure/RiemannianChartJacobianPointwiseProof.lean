/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RiemannianChartJacobianImageLocalChildren
import RicciFlow.Bamler.Structure.RiemannianChartJacobianContinuous

/-! # (L3a), (L3b): the pointwise Riemannian Jacobian in charts, and (w3b-loc), (w3) closed

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69 (`Thm_limit_from_selfsimilar`,
l.5581), proof second paragraph (l.5612–5613). Generic children of
`RiemannianChartJacobianImageLocalChildren.lean`; the content is Bamler-free.

* (L3a) `riemannianChartPullbackGramMatrix`: with `x = extChartAt a`, `y = extChartAt b`,
  `Φ̃ = y ∘ ψ ∘ x⁻¹` and `A` the model-basis matrix of `DΦ̃(x p)`: `eⱼ = D(x⁻¹)(bⱼ)`, the chain
  rule and `D(y⁻¹) ∘ Dy = id` give `Dψ(eⱼ) = Σₖ Aₖⱼ e'ₖ(ψ p)`; expanding `h` bilinearly gives
  `Aᵀ H' A = P` (the `homothetyChartGram` computation with target model `𝓘(ℝ, E)`).
* (L3b) `riemannianChartJacobianChartIndependence`: `J(p)` is read in `chartAt a`
  (`chartGramRatio_chart_eq`); there the chart frame is `D(c⁻¹)(c p)` applied to the chart model
  basis, i.e. to `T eᵢ` for the linear map `T eᵢ = b_{σ i}`, so both Gram matrices (reindexed by
  `σ : Fin d ≃ Fin (finrank ℝ^d)`) are `Qᵀ (·) Q` of the standard-basis ones (`gram_comp_eq`),
  and `det Q ≠ 0` because `det G > 0`.
* `riemannianChartJacobianImageLocal` (w3b-loc) and `thm1569ChartSliceJacobianMap` (w3), closed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff ENNReal Topology Matrix
universe u uE uN uM

namespace RicciFlow.Bamler.Structure

/-! ## Chart frames for the model `𝓘(ℝ, E)` -/

section Frames

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The chart frame of `b` at a point `q` of its chart source is `D(y⁻¹)(bₖ)` at `y q`
(`y = extChartAt b`), for the model `𝓘(ℝ, E)`. -/
theorem chartBasisVecFiber_eq_mfderiv_extChartAt_symm_model (b : M) {q : M}
    (hq : q ∈ (extChartAt 𝓘(ℝ, E) b).source) (k : Fin (Module.finrank ℝ E)) :
    @Eq E (chartBasisVecFiber (I := 𝓘(ℝ, E)) b k q)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) b).symm (extChartAt 𝓘(ℝ, E) b q)
        (chartModelBasis E k)) := by
  have h1 : @Eq E (chartBasisVecFiber (I := 𝓘(ℝ, E)) b k q)
      (chartBasisVecFiber (I := 𝓘(ℝ, E)) b k
        ((extChartAt 𝓘(ℝ, E) b).symm (extChartAt 𝓘(ℝ, E) b q))) := by
    rw [(extChartAt 𝓘(ℝ, E) b).left_inv hq]
  exact h1.trans (RicciFlow.Analysis.Manifold.chartBasisVecFiber_eq_mfderiv_extChartAt_symm b
    ((extChartAt 𝓘(ℝ, E) b).map_source hq) k)

omit [FiniteDimensional ℝ E] in
/-- `D(y⁻¹)(y q) ∘ Dy(q) = id` on the chart source, for the model `𝓘(ℝ, E)`. -/
theorem mfderiv_extChartAt_symm_apply_mfderiv_extChartAt_model (b : M) {q : M}
    (hq : q ∈ (extChartAt 𝓘(ℝ, E) b).source) (v : TangentSpace 𝓘(ℝ, E) q) :
    @Eq E (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) b).symm (extChartAt 𝓘(ℝ, E) b q)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) b) q v)) v := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E)) (x := b) hq
  simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
  exact DFunLike.congr_fun h v

end Frames

/-! ## (L3a) -/

section Pointwise

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(L3a) PROVED.** The Gram matrix of `ψ^* h` in the chart frame of `a` is `Aᵀ H' A`. -/
theorem riemannianChartPullbackGramMatrix :
    RiemannianChartPullbackGramMatrixStatement.{uE, uN, uM} E := by
  intro d N _ _ _ M _ _ _ h ψ hd a p b hp hψp hψd
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ (extChartAt (𝓡 d) a).target, (extChartAt (𝓡 d) a).symm z = p :=
    ⟨_, (extChartAt (𝓡 d) a).map_source hp, (extChartAt (𝓡 d) a).left_inv hp⟩
  have hxz : extChartAt (𝓡 d) a ((extChartAt (𝓡 d) a).symm z) = z :=
    (extChartAt (𝓡 d) a).right_inv hz
  have hXd : MDifferentiableAt (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) a).symm z :=
    (mdifferentiableWithinAt_extChartAt_symm hz).mdifferentiableAt (by simp)
  have hYd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) b)
      (ψ ((extChartAt (𝓡 d) a).symm z)) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source 𝓘(ℝ, E)])
  have hΦX : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) (ψ ∘ (extChartAt (𝓡 d) a).symm) z :=
    hψd.comp z hXd
  have hFd : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E)
      (extChartAt 𝓘(ℝ, E) b ∘ ψ ∘ (extChartAt (𝓡 d) a).symm) z := hYd.comp z hΦX
  have hdiff : DifferentiableAt ℝ (extChartAt 𝓘(ℝ, E) b ∘ ψ ∘ (extChartAt (𝓡 d) a).symm) z :=
    mdifferentiableAt_iff_differentiableAt.1 hFd
  rw [hxz]
  refine ⟨hdiff, ?_⟩
  set A := LinearMap.toMatrix (chartModelBasis (EuclideanSpace ℝ (Fin d)))
    ((chartModelBasis E).reindex (finCongr hd.symm))
    (fderiv ℝ (extChartAt 𝓘(ℝ, E) b ∘ ψ ∘ (extChartAt (𝓡 d) a).symm) z :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E) with hAdef
  -- the chain rule for `Φ̃ = y ∘ ψ ∘ x⁻¹`
  have hchain : ∀ v : EuclideanSpace ℝ (Fin d), @Eq E
      (fderiv ℝ (extChartAt 𝓘(ℝ, E) b ∘ ψ ∘ (extChartAt (𝓡 d) a).symm) z v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) b) (ψ ((extChartAt (𝓡 d) a).symm z))
        (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ ((extChartAt (𝓡 d) a).symm z)
          (mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) a).symm z v))) := by
    intro v
    have h1 : @Eq E
        (fderiv ℝ (extChartAt 𝓘(ℝ, E) b ∘ ψ ∘ (extChartAt (𝓡 d) a).symm) z v)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) b ∘ ψ ∘ (extChartAt (𝓡 d) a).symm) z v) := by
      rw [mfderiv_eq_fderiv]
      rfl
    refine h1.trans ?_
    rw [mfderiv_comp (x := z) hYd hΦX, mfderiv_comp (x := z) hψd hXd]
    rfl
  -- the columns of `A`
  have hrepr : ∀ j, @Eq E
      (fderiv ℝ (extChartAt 𝓘(ℝ, E) b ∘ ψ ∘ (extChartAt (𝓡 d) a).symm) z
        (chartModelBasis (EuclideanSpace ℝ (Fin d)) j))
      (∑ k, A k j • (chartModelBasis E).reindex (finCongr hd.symm) k) := by
    intro j
    have hA : ∀ k, A k j = ((chartModelBasis E).reindex (finCongr hd.symm)).repr
        (fderiv ℝ (extChartAt 𝓘(ℝ, E) b ∘ ψ ∘ (extChartAt (𝓡 d) a).symm) z
          (chartModelBasis (EuclideanSpace ℝ (Fin d)) j)) k := by
      intro k
      rw [hAdef, LinearMap.toMatrix_apply]
      rfl
    simp_rw [hA]
    exact (((chartModelBasis E).reindex (finCongr hd.symm)).sum_repr _).symm
  -- `Dψ(eⱼ) = Σₖ Aₖⱼ e'_{σ⁻¹ k}(ψ p)`
  have hΦe : ∀ j, mfderiv (𝓡 d) 𝓘(ℝ, E) ψ ((extChartAt (𝓡 d) a).symm z)
      (chartBasisVecFiber (I := 𝓡 d) a j ((extChartAt (𝓡 d) a).symm z)) =
      (∑ k, A k j • chartBasisVecFiber (I := 𝓘(ℝ, E)) b ((finCongr hd.symm).symm k)
        (ψ ((extChartAt (𝓡 d) a).symm z)) :
        TangentSpace 𝓘(ℝ, E) (ψ ((extChartAt (𝓡 d) a).symm z))) := by
    intro j
    have he : @Eq (EuclideanSpace ℝ (Fin d))
        (chartBasisVecFiber (I := 𝓡 d) a j ((extChartAt (𝓡 d) a).symm z))
        (mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) a).symm z
          (chartModelBasis (EuclideanSpace ℝ (Fin d)) j)) :=
      RicciFlow.Analysis.Manifold.chartBasisVecFiber_eq_mfderiv_extChartAt_symm a hz j
    have hq : ψ ((extChartAt (𝓡 d) a).symm z) ∈ (extChartAt 𝓘(ℝ, E) b).source := hψp
    have hk : ∀ k, @Eq E
        (chartBasisVecFiber (I := 𝓘(ℝ, E)) b k (ψ ((extChartAt (𝓡 d) a).symm z)))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) b).symm
          (extChartAt 𝓘(ℝ, E) b (ψ ((extChartAt (𝓡 d) a).symm z)))
          (chartModelBasis E k)) := fun k =>
      chartBasisVecFiber_eq_mfderiv_extChartAt_symm_model b hq k
    have hYs := mfderiv_extChartAt_symm_apply_mfderiv_extChartAt_model b hq
      (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ ((extChartAt (𝓡 d) a).symm z)
        (mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) a).symm z
          (chartModelBasis (EuclideanSpace ℝ (Fin d)) j)))
    have hlin : ∀ (T : E →L[ℝ] E)
        (c : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) → ℝ),
        T (∑ k, c k • (chartModelBasis E).reindex (finCongr hd.symm) k) =
          ∑ k, c k • T ((chartModelBasis E).reindex (finCongr hd.symm) k) := fun T c => by
      simp only [map_sum, map_smul]
    have s1 : @Eq E
        (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ ((extChartAt (𝓡 d) a).symm z)
          (chartBasisVecFiber (I := 𝓡 d) a j ((extChartAt (𝓡 d) a).symm z)))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) b).symm
          (extChartAt 𝓘(ℝ, E) b (ψ ((extChartAt (𝓡 d) a).symm z)))
          (fderiv ℝ (extChartAt 𝓘(ℝ, E) b ∘ ψ ∘ (extChartAt (𝓡 d) a).symm) z
            (chartModelBasis (EuclideanSpace ℝ (Fin d)) j))) := by
      rw [he, hchain]
      exact hYs.symm
    have s2 : @Eq E
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) b).symm
          (extChartAt 𝓘(ℝ, E) b (ψ ((extChartAt (𝓡 d) a).symm z)))
          (fderiv ℝ (extChartAt 𝓘(ℝ, E) b ∘ ψ ∘ (extChartAt (𝓡 d) a).symm) z
            (chartModelBasis (EuclideanSpace ℝ (Fin d)) j)))
        (∑ k, A k j • (chartBasisVecFiber (I := 𝓘(ℝ, E)) b ((finCongr hd.symm).symm k)
          (ψ ((extChartAt (𝓡 d) a).symm z)) : E)) := by
      rw [hrepr j]
      refine (hlin (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) b).symm
          (extChartAt 𝓘(ℝ, E) b (ψ ((extChartAt (𝓡 d) a).symm z)))) fun k => A k j).trans ?_
      exact Finset.sum_congr rfl fun k _ => by rw [Module.Basis.reindex_apply, hk]; rfl
    exact s1.trans s2
  ext i j
  rw [chartPullbackGramMatrix, Matrix.of_apply, hΦe i, hΦe j]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    chartGramMatrix_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ## (L3b) -/

section Independence

variable {d : ℕ} {N : Type uN} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [IsManifold (𝓡 d) ∞ N] {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- **The Gram ratio in the atlas chart at `a` is the chart-frame determinant ratio.** For
`c = chartAt a`, `p` in its source and `ψ` differentiable at `p`:
`chartGramRatio g h ψ c (c p) = det P / det G`, `P = chartPullbackGramMatrix h ψ a p`,
`G = chartGramMatrix g a p`. -/
theorem chartGramRatio_chartAt_eq (g : SmoothRiemannianMetric (𝓡 d) N)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ψ : N → M) {a p : N}
    (hp : p ∈ (extChartAt (𝓡 d) a).source) (hψd : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) ψ p) :
    chartGramRatio g h ψ (chartAt (EuclideanSpace ℝ (Fin d)) a)
        (chartAt (EuclideanSpace ℝ (Fin d)) a p) =
      (chartPullbackGramMatrix (d := d) h ψ a p).det / (chartGramMatrix g a p).det := by
  set c := chartAt (EuclideanSpace ℝ (Fin d)) a with hcdef
  have hpc : p ∈ c.source := by rwa [extChartAt_source] at hp
  have hcA : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N := chart_mem_atlas _ a
  have hm := IsManifold.subset_maximalAtlas (I := 𝓡 d) (n := ∞) hcA
  have hz : c p ∈ c.target := c.map_source hpc
  have hcz : c.symm (c p) = p := c.left_inv hpc
  have hcs : MDifferentiableAt (𝓡 d) (𝓡 d) c.symm (c p) :=
    (contMDiffAt_symm_of_mem_maximalAtlas hm hz).mdifferentiableAt (by simp)
  have hψ' : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) ψ (c.symm (c p)) := by rwa [hcz]
  have hxs : (⇑(extChartAt (𝓡 d) a).symm : EuclideanSpace ℝ (Fin d) → N) = c.symm := by
    rw [extChartAt_coe_symm]
    rfl
  have hxp : extChartAt (𝓡 d) a p = c p := by
    rw [extChartAt_coe]
    rfl
  -- the chart frame of `a` at `p` is `D(c⁻¹)(c p)` applied to the chart model basis
  have hframe : ∀ k, @Eq (EuclideanSpace ℝ (Fin d)) (chartBasisVecFiber (I := 𝓡 d) a k p)
      (mfderiv (𝓡 d) (𝓡 d) c.symm (c p) (chartModelBasis (EuclideanSpace ℝ (Fin d)) k)) := by
    intro k
    have h1 := chartBasisVecFiber_eq_mfderiv_extChartAt_symm_model
      (E := EuclideanSpace ℝ (Fin d)) a hp k
    rw [hxs, hxp] at h1
    exact h1
  have hchain : ∀ v, mfderiv (𝓡 d) 𝓘(ℝ, E) (ψ ∘ c.symm) (c p) v =
      mfderiv (𝓡 d) 𝓘(ℝ, E) ψ (c.symm (c p)) (mfderiv (𝓡 d) (𝓡 d) c.symm (c p) v) := by
    intro v
    rw [mfderiv_comp (c p) hψ' hcs]
    rfl
  have hentry : ∀ v w : TangentSpace (𝓡 d) (c p),
      h.inner (ψ (c.symm (c p))) (mfderiv (𝓡 d) 𝓘(ℝ, E) (ψ ∘ c.symm) (c p) v)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (ψ ∘ c.symm) (c p) w) =
      h.inner (ψ p) (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ p (mfderiv (𝓡 d) (𝓡 d) c.symm (c p) v))
        (mfderiv (𝓡 d) 𝓘(ℝ, E) ψ p (mfderiv (𝓡 d) (𝓡 d) c.symm (c p) w)) := by
    intro v w
    rw [hchain, hchain, hcz]
  -- the change of basis from the standard basis to the chart model basis
  set σ : Fin d ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
    finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).symm with hσ
  set T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.constr ℝ
      fun i => chartModelBasis (EuclideanSpace ℝ (Fin d)) (σ i)) with hTdef
  have hT : ∀ i,
      T (EuclideanSpace.single i 1) = chartModelBasis (EuclideanSpace ℝ (Fin d)) (σ i) := by
    intro i
    have hb : (EuclideanSpace.basisFun (Fin d) ℝ).toBasis i = EuclideanSpace.single i 1 := by
      simp
    rw [hTdef, LinearMap.coe_toContinuousLinearMap', ← hb, Module.Basis.constr_basis]
  set Q : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun k i => T (EuclideanSpace.single i 1) k
    with hQ
  have hnum : (chartPullbackGramMatrix (d := d) h ψ a p).submatrix σ σ =
      Qᵀ * (Matrix.of fun k l : Fin d => rowSliceMetricCoord h ψ c
        (c p, EuclideanSpace.single k 1, EuclideanSpace.single l 1)) * Q := by
    refine Eq.trans ?_ (gram_comp_eq (F := E) (h.inner (ψ (c.symm (c p))))
      (mfderiv (𝓡 d) 𝓘(ℝ, E) (ψ ∘ c.symm) (c p)) T)
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, chartPullbackGramMatrix]
    rw [hT, hT, hframe, hframe]
    exact (hentry _ _).symm
  have hden : (chartGramMatrix g a p).submatrix σ σ =
      Qᵀ * (Matrix.of fun k l : Fin d => sliceMetricCoord g c
        (c p, EuclideanSpace.single k 1, EuclideanSpace.single l 1)) * Q := by
    refine Eq.trans ?_ (gram_comp_eq (F := EuclideanSpace ℝ (Fin d)) (g.inner (c.symm (c p)))
      (mfderiv (𝓡 d) (𝓡 d) c.symm (c p)) T)
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, chartGramMatrix_apply]
    rw [hT, hT, hframe, hframe, hcz]
    rfl
  have hdetP : (chartPullbackGramMatrix (d := d) h ψ a p).det = Q.det * Q.det *
      (Matrix.of fun k l : Fin d => rowSliceMetricCoord h ψ c
        (c p, EuclideanSpace.single k 1, EuclideanSpace.single l 1)).det := by
    rw [← Matrix.det_submatrix_equiv_self σ, hnum, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose]
    ring
  have hdetG : (chartGramMatrix g a p).det = Q.det * Q.det *
      (Matrix.of fun k l : Fin d => sliceMetricCoord g c
        (c p, EuclideanSpace.single k 1, EuclideanSpace.single l 1)).det := by
    rw [← Matrix.det_submatrix_equiv_self σ, hden, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose]
    ring
  have hbase :
      p ∈ (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) a).baseSet := by
    have h' := extChartAt_symm_mem_trivializationAt_baseSet (I := 𝓡 d) a
      ((extChartAt (𝓡 d) a).map_source hp)
    rwa [(extChartAt (𝓡 d) a).left_inv hp] at h'
  have hG : 0 < (chartGramMatrix g a p).det := chartGramMatrix_det_pos g a hbase
  have hQ0 : Q.det ≠ 0 := by
    intro h0
    rw [hdetG, h0] at hG
    simp at hG
  unfold chartGramRatio
  rw [hdetP, hdetG]
  exact (mul_div_mul_left _ _ (mul_ne_zero hQ0 hQ0)).symm

end Independence

omit [FiniteDimensional ℝ E] in
variable (E) in
/-- **(L3b) PROVED.** `J(p) = √(det P / det G)` in the chart frame of any atlas chart `a`. -/
theorem riemannianChartJacobianChartIndependence :
    RiemannianChartJacobianChartIndependenceStatement.{uE, uN, uM} E := by
  intro d N _ _ _ M _ _ _ g h ψ a p hp hψd
  have hpc : p ∈ (chartAt (EuclideanSpace ℝ (Fin d)) a).source := by
    rwa [extChartAt_source] at hp
  rw [riemannianChartJacobian_eq_chartGramRatio, chartGramRatio_chart_eq g h ψ
    (chart_mem_atlas _ p) (chart_mem_atlas _ a) (mem_chart_source _ p) hpc hψd,
    chartGramRatio_chartAt_eq g h ψ hp hψd]

/-! ## (w3b-loc) and (w3), closed -/

variable (E) in
/-- **(w3b-loc) PROVED**: the local Riemannian area formula, over (L1), (L2) (J676) and (L3a),
(L3b) (above). -/
theorem riemannianChartJacobianImageLocal :
    RiemannianChartJacobianImageLocalStatement.{uE, uN, uM} E :=
  riemannianChartJacobianImageLocal_of_L3a_L3b (riemannianChartPullbackGramMatrix E)
    (riemannianChartJacobianChartIndependence E)

variable (E) in
/-- **(w3) PROVED**: `Thm1569ChartSliceJacobianMapStatement`, from (w3a)
(`riemannianChartJacobianContinuousOn`, J669) and (w3b-loc). -/
theorem thm1569ChartSliceJacobianMap : Thm1569ChartSliceJacobianMapStatement.{u} E :=
  thm1569ChartSliceJacobianMap_of_local E (riemannianChartJacobianContinuousOn E)
    (riemannianChartJacobianImageLocal E)

end Pointwise

end RicciFlow.Bamler.Structure
