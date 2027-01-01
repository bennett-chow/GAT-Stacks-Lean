/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the chart estimate in the Chow–Lu restart proof.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

/-! # Continuous inverse charts and smooth potentials on the entire model

Shrink to a ball with closure inside the original coordinate domain.
Multiply the coordinates by a smooth cutoff with values in [0,1]. Its
image stays in that domain. Precomposition extends the inverse chart,
the potential, the metric coefficients and the background together.
-/

open Function Filter Metric Set
open scoped ContDiff Topology

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inner ball is used for the strip. The doubled ball is still
unchanged, so the same volume density applies on the larger patch. -/
theorem metric_patch_cutoff [FiniteDimensional ℝ E] {O : Set E} (ho : O ∈ 𝓝 (0 : E)) :
    ∃ (r : ℝ) (Q : E → E), 0 < r ∧
      closure (ball 0 r) ⊆ ball (0 : E) (2 * r) ∧
      IsCompact (closure (ball (0 : E) (2 * r))) ∧
      closure (ball (0 : E) (2 * r)) ⊆ O ∧
      ContDiff ℝ ∞ Q ∧ (∀ u, Q u ∈ O) ∧ EqOn Q id (closure (ball 0 (2 * r))) := by
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp ho
  let r := R / 4
  have hr : 0 < r := by unfold r; positivity
  have hsmall : closure (ball (0 : E) (2 * r)) ⊆ ball 0 R :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by unfold r; linarith))
  obtain ⟨φ, hφ, hh, hs, he⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_ball isClosed_closure hsmall
  refine ⟨r, fun u => φ u • u, hr,
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith)),
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
    hsmall.trans hsub, hφ.smul contDiff_id, ?_, ?_⟩
  · intro u
    apply hsub
    by_cases hu : u ∈ support φ
    · rw [hs] at hu
      exact (convex_ball (0 : E) R).smul_mem_of_zero_mem (mem_ball_self hR) hu
        (hh (mem_range_self u))
    · have hz : φ u = 0 := notMem_support.mp hu
      change φ u • u ∈ ball (0 : E) R
      rw [hz, zero_smul]
      exact mem_ball_self hR
  · intro u hu
    exact ((congrArg (fun t : ℝ => t • u) ((he u).mp hu)).trans (one_smul ℝ u))

omit [NormedSpace ℝ E] in
/-- Use a continuous total inverse in the strip family. The label domain
shrinks to those points with coordinate in the inner ball. The continuous
extension agrees on the whole closed outer ball used for the measure test. -/
theorem metric_patch_inverse {M : Type*} [TopologicalSpace M]
    {W : Set M} {O : Set E} {p : M} {c : M → E} {ι : E → M}
    (hw : IsOpen W) (hp : p ∈ W) (hc : ContinuousOn c W) (hz : c p = 0)
    (hl : LeftInvOn ι c W) (hι : ContinuousOn ι O)
    {r : ℝ} (hr : 0 < r) {Q : E → E} (hq : Continuous Q) (hm : ∀ u, Q u ∈ O)
    (he : EqOn Q id (closure (ball 0 (2 * r)))) :
    Continuous (ι ∘ Q) ∧ EqOn (ι ∘ Q) ι (closure (ball 0 (2 * r))) ∧
      ∃ W' : Set M, W' ⊆ W ∧ IsOpen W' ∧ p ∈ W' ∧
        MapsTo c W' (ball 0 r) ∧ LeftInvOn (ι ∘ Q) c W' := by
  have ha : EqOn (ι ∘ Q) ι (closure (ball 0 (2 * r))) :=
    fun _ hu => congrArg ι (he hu)
  refine ⟨hι.comp_continuous hq hm, ha, W ∩ c ⁻¹' ball 0 r, inter_subset_left,
    hc.isOpen_inter_preimage hw isOpen_ball, ⟨hp, ?_⟩, fun _ hy => hy.2, ?_⟩
  · rw [mem_preimage, hz]
    exact mem_ball_self hr
  · intro y hy
    have hcy : c y ∈ ball (0 : E) r := hy.2
    have hcy' : c y ∈ ball (0 : E) (2 * r) := ball_subset_ball (by linarith) hcy
    exact (ha (subset_closure hcy')).trans (hl hy.1)

/-- Precomposing the local potential by the same cutoff preserves the
entire real Hessian, including the two directions of the Levi form. -/
theorem metric_patch_potential {O U : Set E} {F : E → ℝ} (hf : ContDiffOn ℝ ∞ F O)
    {Q : E → E} (hq : ContDiff ℝ ∞ Q) (hm : ∀ u, Q u ∈ O)
    (hu : IsOpen U) (he : EqOn Q id U) :
    ContDiff ℝ ∞ (F ∘ Q) ∧ EqOn (F ∘ Q) F U ∧
      EqOn (fderiv ℝ (fderiv ℝ (F ∘ Q))) (fderiv ℝ (fderiv ℝ F)) U := by
  have ha : EqOn (F ∘ Q) F U := fun _ hy => congrArg F (he hy)
  refine ⟨hf.comp_contDiff hq hm, ha, ?_⟩
  intro y hy
  have hg : F ∘ Q =ᶠ[𝓝 y] F := by
    filter_upwards [hu.mem_nhds hy] with z hz using ha hz
  exact (hg.fderiv (𝕜 := ℝ)).fderiv_eq

end MMPCheck.Projective
