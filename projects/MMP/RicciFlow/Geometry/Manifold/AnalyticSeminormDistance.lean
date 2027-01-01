/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Analytic.SeminormDetour
import DifferentialGeometry.Geometry.Metric.ConvexChartDistance

/-!
# Intrinsic distance controlled by a real seminorm

Integrate the actual derivative along each avoiding affine segment, then use
the native Riemannian triangle inequality and let the excess tend to zero.
The given continuous real seminorm is retained; no alternative complex norm
or comparison Riemannian metric is introduced.
-/

open Set Filter Manifold MeasureTheory
open scoped Topology ENNReal ContDiff

namespace Manifold

variable {E F V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, ENorm (TangentSpace I x)]
  [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
private theorem distance_le_seminorm_segment
    (p : Seminorm ℝ E) {O : Set E} (hO : IsOpen O) {φ : E → M}
    (hφ : ContMDiffOn 𝓘(ℝ, E) I 1 φ O)
    (hbound : ∀ x ∈ O, ∀ v : E,
      ‖mfderiv 𝓘(ℝ, E) I φ x v‖ₑ ≤ ENNReal.ofReal (p v))
    {a b : E} (hseg : segment ℝ a b ⊆ O) :
    riemannianEDist I (φ a) (φ b) ≤ ENNReal.ofReal (p (b - a)) := by
  let η := ContinuousAffineMap.lineMap (R := ℝ) a b
  have hη : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η := η.contDiff.contMDiff
  have hηO : MapsTo η (Icc (0 : ℝ) 1) O := fun t ht ↦ hseg
    ((convex_segment a b).mapsTo_lineMap
      (left_mem_segment ℝ a b) (right_mem_segment ℝ a b) ht)
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (φ ∘ η) (Icc 0 1) :=
    hφ.comp hη.contMDiffOn hηO
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖mfderiv 𝓘(ℝ, ℝ) I (φ ∘ η) t 1‖ₑ ≤ ENNReal.ofReal (p (b - a)) := by
    intro t ht
    have hdφ := ((hφ _ (hηO ht)).contMDiffAt
      (hO.mem_nhds (hηO ht))).mdifferentiableAt one_ne_zero
    have hder : HasDerivAt η (b - a) t := AffineMap.hasDerivAt_lineMap
    have hDη : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η t (1 : ℝ) = b - a := by
      rw [mfderiv_eq_fderiv]
      exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := η) (x := t)).trans hder.deriv
    rw [mfderiv_comp t hdφ hder.differentiableAt.mdifferentiableAt]
    change ‖mfderiv 𝓘(ℝ, E) I φ (η t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η t 1)‖ₑ ≤ _
    rw [hDη]
    exact hbound _ (hηO ht) _
  have hlen : pathELength I (φ ∘ η) 0 1 ≤ ENNReal.ofReal (p (b - a)) := by
    rw [pathELength_eq_lintegral_mfderiv_Icc]
    calc
      _ ≤ ∫⁻ _t in Icc (0 : ℝ) 1, ENNReal.ofReal (p (b - a)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact hspeed t ht
      _ = _ := by simp
  apply le_trans (riemannianEDist_le_pathELength hγ ?_ ?_ zero_le_one) hlen
  · simp only [Function.comp_apply, η, ContinuousAffineMap.coe_lineMap_eq,
      AffineMap.lineMap_apply_zero]
  · simp only [Function.comp_apply, η, ContinuousAffineMap.coe_lineMap_eq,
      AffineMap.lineMap_apply_one]

/-- The actual derivative bound by a continuous real seminorm passes without loss to
intrinsic distance across the complement of common analytic zeros. -/
theorem riemannianEDist_le_seminorm_avoiding_analytic_zeros
    {ι : Type*} {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    (f : ι → E → F) (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (p : Seminorm ℝ E) (hp : Continuous p) {φ : E → M}
    (hφ : ContMDiffOn 𝓘(ℝ, E) I 1 φ (U \ {w | ∀ i, f i w = 0}))
    (hbound : ∀ x ∈ U \ {w | ∀ i, f i w = 0}, ∀ v : E,
      ‖mfderiv 𝓘(ℝ, E) I φ x v‖ₑ ≤ ENNReal.ofReal (p v))
    {a b : E} (ha : a ∈ U) (hb : b ∈ U)
    (hna : ∃ i, f i a ≠ 0) (hnb : ∃ i, f i b ≠ 0) :
    riemannianEDist I (φ a) (φ b) ≤ ENNReal.ofReal (p (b - a)) := by
  classical
  have hO : IsOpen (U \ {w | ∀ i, f i w = 0}) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨i, hi⟩ := not_forall.mp hx.2
    have hc := ((hf i).continuousOn x hx.1).continuousAt (hU.mem_nhds hx.1)
    filter_upwards [hU.mem_nhds hx.1, hc.eventually (isOpen_ne.mem_nhds hi)] with y hy hy'
    exact ⟨hy, fun h ↦ hy' (h i)⟩
  have heps (ε : ℝ) (hε : 0 < ε) :
      riemannianEDist I (φ a) (φ b) ≤ ENNReal.ofReal (p (b - a) + ε) := by
    obtain ⟨z, _, hl, hr, hlen⟩ :=
      Complex.exists_seminorm_detour_avoiding_analytic_zeros hU hconv f hf p hp
        ha hb hna hnb hε
    calc
      riemannianEDist I (φ a) (φ b) ≤
          riemannianEDist I (φ a) (φ z) + riemannianEDist I (φ z) (φ b) :=
        riemannianEDist_triangle
      _ ≤ ENNReal.ofReal (p (z - a)) + ENNReal.ofReal (p (b - z)) :=
        add_le_add (distance_le_seminorm_segment p hO hφ hbound hl)
          (distance_le_seminorm_segment p hO hφ hbound hr)
      _ = ENNReal.ofReal (p (z - a) + p (b - z)) :=
        (ENNReal.ofReal_add (apply_nonneg p _) (apply_nonneg p _)).symm
      _ ≤ ENNReal.ofReal (p (b - a) + ε) := ENNReal.ofReal_le_ofReal hlen.le
  have hlim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (p (b - a) + ε))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (p (b - a)))) := by
    have hc : Continuous (fun ε : ℝ ↦ ENNReal.ofReal (p (b - a) + ε)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)
    simpa only [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall heps)

end Manifold
