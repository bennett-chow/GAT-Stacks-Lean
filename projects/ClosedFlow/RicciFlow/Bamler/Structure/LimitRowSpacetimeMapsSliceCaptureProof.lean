/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoWindowCapturePrime
import RicciFlow.Geometry.ChartBallCaptureProof
import DifferentialGeometry.Geometry.Metric.Pullback.FiniteCoefficients
import DifferentialGeometry.Analysis.FunctionalAnalysis.BilinearCoercivity

/-! # The slice maps of glued maps capture nearby row points

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(c),
direction "row distance → preimages"); used in Bamler III, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, l.5815–5816.

`limitRowSpacetimeMapsSliceCapture` proves `LimitRowSpacetimeMapsSliceCaptureStatement`
(`CodimTwoWindowCapturePrime.lean`).

*Proof.* Write `z = ι_c(a)` for a regular chart `c` with `t` interior to its times and
`dim c = dim E` (`SliceManifold.exists_eq_toSliceManifold`), and let `c'` be the chart of the
chart manifold at `a`. Fix `k₀` with `c(a, t) ∈ U_{k₀}` (`D.exhausts`). A coordinate ball
`B(c' a, ε)` is mapped by `c'⁻¹` into `U_{k₀}` and into the preimage of an open `V' ⊆ V`; on
`K' = B̄(c' a, ε/2)` the limit coordinate metric is `≥ λ |v|²` (compactness and positivity), so
by the `C⁰` part of `D.slice_metric` the coordinate metrics of `F_j = D.map_j ∘ c(c'⁻¹ ·, t)`
are `≥ (λ/2) |v|²` on `K'` for large `j`. The generic ball capture `chartBallCapture'`
(inverse function theorem and path lifting, Hausdorff target) then gives, for
`d_j(F_j(c' a), x_k) < √(λ/2) ε/2`, a preimage `y ∈ K'` with `F_j y = x_k`; the slice point
`ι_c(c'⁻¹ y)` lies in `V` and in `U_j`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A metric read through an inverse chart is positive definite.** -/
theorem pullbackMetricCoefficients_chartAt_symm_pos {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 d) N) (x : N) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin d)) x).target) {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ≠ 0) :
    0 < pullbackMetricCoefficients g (chartAt (EuclideanSpace ℝ (Fin d)) x).symm z v v := by
  have hm := IsManifold.subset_maximalAtlas (I := 𝓡 d) (n := ∞)
    (chart_mem_atlas (EuclideanSpace ℝ (Fin d)) x)
  have hs : MDifferentiableAt (𝓡 d) (𝓡 d) (chartAt (EuclideanSpace ℝ (Fin d)) x).symm z :=
    (contMDiffAt_symm_of_mem_maximalAtlas hm hz).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 d) (𝓡 d) (chartAt (EuclideanSpace ℝ (Fin d)) x)
      ((chartAt (EuclideanSpace ℝ (Fin d)) x).symm z) :=
    (contMDiffAt_of_mem_maximalAtlas hm
      ((chartAt (EuclideanSpace ℝ (Fin d)) x).map_target hz)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp z hc hs
  have hid : mfderiv (𝓡 d) (𝓡 d)
      ((chartAt (EuclideanSpace ℝ (Fin d)) x) ∘ (chartAt (EuclideanSpace ℝ (Fin d)) x).symm) z =
        mfderiv (𝓡 d) (𝓡 d) id z :=
    Filter.EventuallyEq.mfderiv_eq
      (((chartAt (EuclideanSpace ℝ (Fin d)) x).eventually_right_inverse hz).mono fun y hy => hy)
  have key : ∀ w : EuclideanSpace ℝ (Fin d),
      mfderiv (𝓡 d) (𝓡 d) (chartAt (EuclideanSpace ℝ (Fin d)) x)
        ((chartAt (EuclideanSpace ℝ (Fin d)) x).symm z)
        (mfderiv (𝓡 d) (𝓡 d) (chartAt (EuclideanSpace ℝ (Fin d)) x).symm z w) = w := by
    intro w
    have h := congrArg (fun T => T w) hcomp
    rw [hid, mfderiv_id] at h
    exact h.symm
  refine pullbackMetricCoefficients_pos g ?_ hv
  intro v₁ v₂ h12
  rw [← key v₁, ← key v₂]
  exact congrArg _ h12

/-- **The slice maps of glued maps capture nearby row points**
(`LimitRowSpacetimeMapsSliceCaptureStatement`; see the module docstring). -/
theorem limitRowSpacetimeMapsSliceCapture : LimitRowSpacetimeMapsSliceCaptureStatement.{u} E := by
  intro _ Y Z φ R C M w hI hIn hcompat κ D t z hzs κ' hκ' x hx V hV
  obtain ⟨c, ⟨ht, hn⟩, a, rfl⟩ := MetricFlow.SliceManifold.exists_eq_toSliceManifold z
  have hPc : Continuous fun y : c.Carrier => c.toSpaceTime (y, ⟨t, ht.1⟩) :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  have hPa : c.toSpaceTime (a, ⟨t, ht.1⟩) ∈ limitRowStar Z φ R C M w hI hIn hcompat := hzs
  obtain ⟨k0, hk0⟩ := (D.exhausts {c.toSpaceTime (a, ⟨t, ht.1⟩)} isCompact_singleton
    (singleton_subset_iff.mpr hPa)).exists
  have hk0' : c.toSpaceTime (a, ⟨t, ht.1⟩) ∈ D.domain k0 := hk0 rfl
  obtain ⟨V', hV'V, hV'o, hzV'⟩ := mem_nhds_iff.mp hV
  have hc' : chartAt (EuclideanSpace ℝ (Fin c.dim)) a ∈
      atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ a
  have hSo : IsOpen ((fun y : c.Carrier => c.toSpaceTime (y, ⟨t, ht.1⟩)) ⁻¹' D.domain k0 ∩
      c.toSliceManifold ht hn ⁻¹' V') :=
    ((D.domain_open k0).preimage hPc).inter (hV'o.preimage (c.continuous_toSliceManifold ht hn))
  have hOo := (chartAt (EuclideanSpace ℝ (Fin c.dim)) a).isOpen_inter_preimage_symm hSo
  have hsrc : a ∈ (chartAt (EuclideanSpace ℝ (Fin c.dim)) a).source := mem_chart_source _ a
  have hu0 : chartAt (EuclideanSpace ℝ (Fin c.dim)) a a ∈
      (chartAt (EuclideanSpace ℝ (Fin c.dim)) a).target ∩
        (chartAt (EuclideanSpace ℝ (Fin c.dim)) a).symm ⁻¹'
          ((fun y : c.Carrier => c.toSpaceTime (y, ⟨t, ht.1⟩)) ⁻¹' D.domain k0 ∩
            c.toSliceManifold ht hn ⁻¹' V') := by
    refine ⟨(chartAt (EuclideanSpace ℝ (Fin c.dim)) a).map_source hsrc, ?_⟩
    rw [mem_preimage, (chartAt (EuclideanSpace ℝ (Fin c.dim)) a).left_inv hsrc]
    exact ⟨hk0', hzV'⟩
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hOo _ hu0
  have hr0 : 0 < ε / 2 := half_pos hε
  have hKO : closedBall (chartAt (EuclideanSpace ℝ (Fin c.dim)) a a) (ε / 2) ⊆
      ball (chartAt (EuclideanSpace ℝ (Fin c.dim)) a a) ε :=
    closedBall_subset_ball (half_lt_self hε)
  have hK'c : IsCompact (closedBall (chartAt (EuclideanSpace ℝ (Fin c.dim)) a a) (ε / 2)) :=
    isCompact_closedBall _ _
  have hK't : closedBall (chartAt (EuclideanSpace ℝ (Fin c.dim)) a a) (ε / 2) ⊆
      (chartAt (EuclideanSpace ℝ (Fin c.dim)) a).target := fun u hu => (hεO (hKO hu)).1
  have hKd : ∀ u ∈ closedBall (chartAt (EuclideanSpace ℝ (Fin c.dim)) a a) (ε / 2),
      c.toSpaceTime ((chartAt (EuclideanSpace ℝ (Fin c.dim)) a).symm u, ⟨t, ht.1⟩) ∈
        limitRowStar Z φ R C M w hI hIn hcompat :=
    fun u hu => D.domain_subset k0 (hεO (hKO hu)).2.1
  -- the limit coordinate metric is uniformly positive on the compact coordinate ball
  have hcont : ContinuousOn
      (pullbackMetricCoefficients (c.metric t) (chartAt (EuclideanSpace ℝ (Fin c.dim)) a).symm)
      (closedBall (chartAt (EuclideanSpace ℝ (Fin c.dim)) a a) (ε / 2)) :=
    ((c.metric t).contDiffOn_pullback_inner (r := ∞) (s := ∞) le_rfl (by simp)
      (chartAt (EuclideanSpace ℝ (Fin c.dim)) a).open_target
      contMDiffOn_chart_symm).continuousOn.mono hK't
  obtain ⟨lam, hlam, hlamK⟩ := exists_pos_mul_norm_sq_le_bilinear_of_isCompact hK'c _ hcont
    fun u hu v hv => pullbackMetricCoefficients_chartAt_symm_pos (c.metric t) a (hK't hu) hv
  -- the `C⁰` convergence of the coordinate metrics
  obtain ⟨k1, hk1⟩ := D.slice_metric c t ht.1 _ hc' _ hK't hK'c hKd 0 (lam / 2) (half_pos hlam)
  have hlow : ∀ j, k1 ≤ j →
      ∀ u ∈ closedBall (chartAt (EuclideanSpace ℝ (Fin c.dim)) a a) (ε / 2),
      ∀ v : EuclideanSpace ℝ (Fin c.dim),
        lam / 2 * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients
          ((Z (φ (κ j))).S.base.metric ((Z (φ (κ j))).T + t))
          ((fun y => D.map j (c.toSpaceTime (y, ⟨t, ht.1⟩))) ∘
            (chartAt (EuclideanSpace ℝ (Fin c.dim)) a).symm) u v v := by
    intro j hj u hu v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hs : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set v₁ := ‖v‖⁻¹ • v with hv₁def
    have hv₁ : ‖v₁‖ = 1 := by
      rw [hv₁def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs.ne']
    have hvv : v = ‖v‖ • v₁ := by
      rw [hv₁def, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    have hmem : (u, v₁, v₁) ∈ closedBall (chartAt (EuclideanSpace ℝ (Fin c.dim)) a a) (ε / 2) ×ˢ
        (closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 ×ˢ
          closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1) :=
      ⟨hu, mem_closedBall_zero_iff.mpr hv₁.le, mem_closedBall_zero_iff.mpr hv₁.le⟩
    have h1 := hk1 j hj 0 le_rfl _ hmem
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    have h1' : |pullbackMetricCoefficients
          ((Z (φ (κ j))).S.base.metric ((Z (φ (κ j))).T + t))
          ((fun y => D.map j (c.toSpaceTime (y, ⟨t, ht.1⟩))) ∘
            (chartAt (EuclideanSpace ℝ (Fin c.dim)) a).symm) u v₁ v₁ -
        pullbackMetricCoefficients (c.metric t) (chartAt (EuclideanSpace ℝ (Fin c.dim)) a).symm
          u v₁ v₁| ≤ lam / 2 := h1
    have h2 := hlamK u hu v₁
    rw [hv₁, one_pow, mul_one] at h2
    have h3 := (abs_le.mp h1').1
    have hB : lam / 2 ≤ pullbackMetricCoefficients
          ((Z (φ (κ j))).S.base.metric ((Z (φ (κ j))).T + t))
          ((fun y => D.map j (c.toSpaceTime (y, ⟨t, ht.1⟩))) ∘
            (chartAt (EuclideanSpace ℝ (Fin c.dim)) a).symm) u v₁ v₁ := by linarith
    conv_rhs => rw [hvv]
    simp only [map_smul, smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hB (mul_self_nonneg ‖v‖)]
  -- the coordinate reads are smooth on the coordinate ball once `U_j ⊇ U_{k₀}`
  have hsm : ∀ j, k0 ≤ j → ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞
      ((fun y => D.map j (c.toSpaceTime (y, ⟨t, ht.1⟩))) ∘
        (chartAt (EuclideanSpace ℝ (Fin c.dim)) a).symm)
      (ball (chartAt (EuclideanSpace ℝ (Fin c.dim)) a a) ε) := fun j hj =>
    (D.slice_smooth c j t ht.1).comp (contMDiffOn_chart_symm.mono fun u hu => (hεO hu).1)
      fun u hu => D.domain_mono hj (hεO hu).2.1
  have hrad : 0 < Real.sqrt (lam / 2) * (ε / 2) :=
    mul_pos (Real.sqrt_pos.mpr (half_pos hlam)) hr0
  filter_upwards [hx _ hrad, eventually_ge_atTop (max k0 k1)] with k hxk hk
  have hj : max k0 k1 ≤ κ' k := hk.trans (hκ'.id_le k)
  have hj0 : k0 ≤ κ' k := (le_max_left _ _).trans hj
  have hj1 : k1 ≤ κ' k := (le_max_right _ _).trans hj
  have hcen : ((fun y => D.map (κ' k) (c.toSpaceTime (y, ⟨t, ht.1⟩))) ∘
      (chartAt (EuclideanSpace ℝ (Fin c.dim)) a).symm)
        (chartAt (EuclideanSpace ℝ (Fin c.dim)) a a) =
      D.map (κ' k) (sliceManifoldInclusion' R.flow t (Module.finrank ℝ E)
        (c.toSliceManifold ht hn a)) := by
    rw [Function.comp_apply, (chartAt (EuclideanSpace ℝ (Fin c.dim)) a).left_inv hsrc]
    rfl
  obtain ⟨y, hy, hyx⟩ := RicciFlow.Geometry.chartBallCapture'.{u} E c.dim
    (Z (φ (κ (κ' k)))).M ((Z (φ (κ (κ' k)))).S.base.metric ((Z (φ (κ (κ' k)))).T + t))
    ((fun y => D.map (κ' k) (c.toSpaceTime (y, ⟨t, ht.1⟩))) ∘
      (chartAt (EuclideanSpace ℝ (Fin c.dim)) a).symm)
    (ball (chartAt (EuclideanSpace ℝ (Fin c.dim)) a a) ε)
    (chartAt (EuclideanSpace ℝ (Fin c.dim)) a a) (ε / 2) (lam / 2) hn isOpen_ball
    (hsm _ hj0) (half_pos hlam) hKO (hlow _ hj1) (x k) (by rw [hcen]; exact hxk)
  exact ⟨c.toSliceManifold ht hn ((chartAt (EuclideanSpace ℝ (Fin c.dim)) a).symm y),
    hV'V (hεO (hKO hy)).2.2, D.domain_mono hj0 (hεO (hKO hy)).2.1, hyx.symm⟩

end RicciFlow.Bamler.Structure
