/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevChartsDevelopChildrenProofE
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients

/-! # Child (E1) of the derivative bounds, proved: coordinate metrics are regular

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7295. The statement is `WeakBckwdsDevLimitCoordRegularStatement`
(`WeakBckwdsDevChartsDevelopChildrenProofE.lean`): in an atlas chart `c`, the coordinate
expression of a smooth Riemannian metric is smooth over `c.target` and bounded below by
`λ |v|²` over a compact `K ⊆ c.target`.

Smoothness is `contDiffOn_pullback_metric_coefficients` for `c⁻¹`. Positivity at a point holds
because `dc⁻¹` is injective (`dc ∘ dc⁻¹ = id`); the uniform constant is the minimum of the
continuous positive function `(z, v) ↦ g_c(z)(v, v)` on the compact `K × S^{n-1}`, and
homogeneity gives the bound for all `v`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- **An atlas chart inverse reads a metric positively.** -/
theorem weakBckwdsDev_pullbackMetricCoefficients_symm_pos {n : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 n) N) {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) N) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ c.target) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    0 < pullbackMetricCoefficients g c.symm z v v := by
  have hm := IsManifold.subset_maximalAtlas (I := 𝓡 n) (n := ∞) hc
  have hs : MDifferentiableAt (𝓡 n) (𝓡 n) c.symm z :=
    (contMDiffAt_symm_of_mem_maximalAtlas hm hz).mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt (𝓡 n) (𝓡 n) c (c.symm z) :=
    (contMDiffAt_of_mem_maximalAtlas hm (c.map_target hz)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp z hcd hs
  have hid : mfderiv (𝓡 n) (𝓡 n) (c ∘ c.symm) z = mfderiv (𝓡 n) (𝓡 n) id z :=
    Filter.EventuallyEq.mfderiv_eq ((c.eventually_right_inverse hz).mono fun y hy => hy)
  have key : ∀ w : EuclideanSpace ℝ (Fin n),
      mfderiv (𝓡 n) (𝓡 n) c (c.symm z) (mfderiv (𝓡 n) (𝓡 n) c.symm z w) = w := by
    intro w
    have h := congrArg (fun T => T w) hcomp
    rw [hid, mfderiv_id] at h
    exact h.symm
  refine pullbackMetricCoefficients_pos g ?_ hv
  intro v₁ v₂ h12
  rw [← key v₁, ← key v₂]
  exact congrArg _ h12

/-- **`WeakBckwdsDevLimitCoordRegularStatement` holds.** -/
theorem weakBckwdsDevLimitCoordRegular : WeakBckwdsDevLimitCoordRegularStatement.{u} := by
  intro n M _ _ _ g c hc K hKt hK
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hB₀ : ContDiffOn ℝ ∞ (pullbackMetricCoefficients g c.symm) c.target :=
    contDiffOn_pullback_metric_coefficients _ c.open_target hcs
  have hreg : ∀ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n), q.1 ∈ c.target →
      ContDiffAt ℝ ∞ (fun q => limitMetricCoord g c (0, q)) q := by
    intro q hq
    have hB : ContDiffAt ℝ ∞ (pullbackMetricCoefficients g c.symm) q.1 :=
      hB₀.contDiffAt (c.open_target.mem_nhds hq)
    have hR := ((hB.comp q contDiff_fst.contDiffAt).clm_apply
      (contDiff_fst.comp contDiff_snd).contDiffAt).clm_apply
      (contDiff_snd.comp contDiff_snd).contDiffAt
    exact hR.congr_of_eventuallyEq (Eventually.of_forall fun q => rfl)
  refine ⟨hreg, ?_⟩
  -- the quadratic form on the unit sphere bundle over `K`
  set f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p => pullbackMetricCoefficients g c.symm p.1 p.2 p.2 with hf
  have hfq : ∀ z v, limitMetricCoord g c (0, z, v, v) = f (z, v) := fun _ _ => rfl
  have hhom : ∀ z v (a : ℝ), f (z, a • v) = a ^ 2 * f (z, v) := by
    intro z v a
    simp only [hf, map_smul, _root_.smul_apply, smul_eq_mul]
    ring
  set S := K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hSc : IsCompact S := hK.prod (isCompact_sphere _ _)
  have hcont : ContinuousOn f S := by
    intro p hp
    have h := (hreg (p.1, p.2, p.2) (hKt hp.1)).continuousAt
    have hmap : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        (p.1, p.2, p.2) := by fun_prop
    exact (ContinuousAt.comp (f := fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      (p.1, p.2, p.2)) h hmap.continuousAt).continuousWithinAt
  have hpos : ∀ p ∈ S, 0 < f p := by
    intro p hp
    have hp2 : p.2 ≠ 0 := by
      intro h0
      have := hp.2
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at this
      exact zero_ne_one this
    exact weakBckwdsDev_pullbackMetricCoefficients_symm_pos g hc (hKt hp.1) hp2
  -- the bound from a lower bound on the sphere bundle
  have hbound : ∀ lam : ℝ, (∀ p ∈ S, lam ≤ f p) → ∀ z ∈ K, ∀ v : EuclideanSpace ℝ (Fin n),
      lam * ‖v‖ ^ 2 ≤ limitMetricCoord g c (0, z, v, v) := by
    intro lam hlam z hz v
    rw [hfq]
    rcases eq_or_ne v 0 with rfl | hv
    · have h0 := hhom z 0 0
      rw [zero_smul] at h0
      rw [h0, norm_zero]
      simp
    · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hu : (z, ‖v‖⁻¹ • v) ∈ S := by
        refine ⟨hz, ?_⟩
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have hv' : v = ‖v‖ • (‖v‖⁻¹ • v) := by
        rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      have h1 : f (z, v) = ‖v‖ ^ 2 * f (z, ‖v‖⁻¹ • v) := by
        rw [← hhom, ← hv']
      rw [h1, mul_comm lam]
      exact mul_le_mul_of_nonneg_left (hlam _ hu) (sq_nonneg _)
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · exact ⟨1, one_pos, hbound 1 (by simp [hS0])⟩
  · obtain ⟨p₀, hp₀, hmin⟩ := hSc.exists_isMinOn hSne hcont
    exact ⟨f p₀, hpos p₀ hp₀, hbound (f p₀) fun p hp => hmin hp⟩

end RicciFlow.Bamler.Structure
