/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartLocalChildren
import RicciFlow.Bamler.Structure.LimitRowGlueChartGramSymmPos

/-! # Theorem 15.50 (iv): the limit chart jets are regular, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof, TeX lines 5352–5383.

`rsclChartJetRegular` proves the generic child `RsclChartJetRegularStatement`
(`Thm1550RowSliceChartLocalChildren.lean`). The chart Gram matrix is the pulled-back metric
`pullbackMetricCoefficients g c'⁻¹` on the basis vectors, smooth on the open target
(`contDiffOn_pullback_metric_coefficients`, `c'⁻¹` smooth there); `f ∘ c'⁻¹` is smooth on the
target, so its first and second derivatives are continuous there
(`ContDiffOn.continuousOn_fderiv_of_isOpen`). `det G ≠ 0`: `dc'⁻¹` is injective and `g`
positive definite (as in `ccb_chartGram_det_ne_zero`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- **Generic child (limit chart jets are regular), proved.** -/
theorem rsclChartJetRegular : RsclChartJetRegularStatement.{u} := by
  intro d N _ _ _ g c' hc' f hf
  classical
  have hcs : ContMDiffOn (𝓡 d) (𝓡 d) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hto : IsOpen c'.target := c'.open_target
  have hB := contDiffOn_pullback_metric_coefficients g hto hcs
  have hGab : ∀ a b : Fin d, ContDiffOn ℝ ∞ (fun z => rsclChartG g c' z a b) c'.target :=
    fun a b => ((hB.clm_apply (contDiffOn_const (c := rsclE a))).clm_apply
      (contDiffOn_const (c := rsclE b))).congr fun _ _ => rfl
  have hG : ContinuousOn (rsclChartG g c') c'.target :=
    continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => (hGab a b).continuousOn
  have hDG : ContinuousOn (rsclDG (rsclChartG g c')) c'.target :=
    continuousOn_pi.2 fun m => continuousOn_pi.2 fun a => continuousOn_pi.2 fun b =>
      ((hGab a b).continuousOn_fderiv_of_isOpen hto (by simp)).clm_apply continuousOn_const
  have hfc : ContDiffOn ℝ ∞ (f ∘ c'.symm) c'.target :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hcs)
  have hD1 : ContinuousOn (rsclD1 (f ∘ c'.symm)) c'.target :=
    continuousOn_pi.2 fun a =>
      (hfc.continuousOn_fderiv_of_isOpen hto (by simp)).clm_apply continuousOn_const
  have hf1 : ∀ b : Fin d, ContDiffOn ℝ ∞
      (fun z' => fderiv ℝ (f ∘ c'.symm) z' (rsclE b)) c'.target :=
    fun b => (hfc.fderiv_of_isOpen hto (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hD2 : ContinuousOn (rsclD2 (f ∘ c'.symm)) c'.target :=
    continuousOn_pi.2 fun a => continuousOn_pi.2 fun b =>
      ((hf1 b).continuousOn_fderiv_of_isOpen hto (by simp)).clm_apply continuousOn_const
  refine ⟨hG.prodMk (hDG.prodMk (hD1.prodMk hD2)), fun z hz => ?_⟩
  -- the Gram matrix of an injective differential is invertible
  set G : Matrix (Fin d) (Fin d) ℝ := Matrix.of (rsclChartG g c' z) with hGdef
  intro h0
  obtain ⟨v, hv, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hquad : ∑ a', ∑ b', v a' * G a' b' * v b' = ∑ a', v a' * G.mulVec v a' := by
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b' _ => by ring
  have hq0 : ∑ a', ∑ b', v a' * G a' b' * v b' = 0 := by
    rw [hquad, hGv]
    simp
  have hinj : Function.Injective (mfderiv (𝓡 d) (𝓡 d) c'.symm z) :=
    (mdifferentiable_of_mem_atlas (I := 𝓡 d) hc').symm.mfderiv_injective (by simpa using hz)
  have hq := lrgcsp_gram_quad (g.inner (c'.symm z)) (mfderiv (𝓡 d) (𝓡 d) c'.symm z)
    (fun k => rsclE k) v
  have hw : (∑ k, v k • rsclE k) ≠ 0 := by
    intro hzero
    have hz' : ∀ k, v k = 0 := Fintype.linearIndependent_iff.1
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent v
      (by simpa [EuclideanSpace.basisFun_apply, rsclE] using hzero)
    exact hv (funext hz')
  have hLw : mfderiv (𝓡 d) (𝓡 d) c'.symm z (∑ k, v k • rsclE k) ≠ 0 := fun hzero =>
    hw (hinj (hzero.trans (map_zero _).symm))
  have hpos := g.pos (c'.symm z) _ hLw
  have hpos' : 0 < ∑ a', ∑ b', v a' * G a' b' * v b' := by
    simp only [hGdef, Matrix.of_apply, rsclChartG, sliceMetricCoord]
    rw [hq]
    exact hpos
  rw [hq0] at hpos'
  exact lt_irrefl _ hpos'

end RicciFlow.Bamler.Structure
