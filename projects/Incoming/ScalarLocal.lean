/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import ScalarWeakTests
import ScalarWeyl
import ScalarPlane

/-! # Local identification of the incoming right trace

On coordinate balls the weak initial-current tests give a smooth representative
of the trace difference whose Hessian has vanishing trace on every complex
line. The global constant requires a separate argument on the resolution.
-/

open Set Metric Filter MeasureTheory MeasureTheory.Measure
open scoped ContDiff Topology Laplacian ENNReal

namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [μ.IsAddHaarMeasure] {K : Set E} {φ : ℝ → E → ℝ} {u : E → ℝ}

/-- Supply J as multiplication by i in complex Euclidean coordinates.
The two test families come from the same current difference with
the flat trace and the individual complex line traces respectively. -/
theorem scalar_trace_local (hK : IsCompact K) {x₀ : E} {R : ℝ}
    (hR : 0 < R) (hball : ball x₀ (2 * R) ⊆ K)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hμ : μ.restrict K ≤ C • ν.restrict K)
    (hφ : ∀ᶠ t in 𝓝[>] 0, IntegrableOn (φ t) K ν)
    (hf : IntegrableOn (scalarTrace φ) K ν) (hu : IntegrableOn u K ν)
    (hl : Tendsto (fun t => eLpNorm (φ t - scalarTrace φ) 1 (ν.restrict K))
      (𝓝[>] 0) (𝓝 0))
    (htest : ∀ η : E → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ interior K →
      ∃ d : ℝ, Tendsto (fun t => (∫ y in K, (φ t y - u y) * Δ η y ∂μ) + t * d)
        (𝓝[>] 0) (𝓝 0))
    (J : E → E)
    (hplane : ∀ (v : E) (η : E → ℝ), ContDiff ℝ ∞ η → tsupport η ⊆ interior K →
      ∃ d : ℝ, Tendsto (fun t =>
        (∫ y in K, (φ t y - u y) * scalarPlane v (J v) η y ∂μ) + t * d) (𝓝[>] 0) (𝓝 0)) :
    ∃ q : E → ℝ, ContDiff ℝ ∞ q ∧
      q =ᵐ[μ.restrict (ball x₀ R)] (scalarTrace φ - u) ∧
      ∀ (v : E) (x : E), x ∈ ball x₀ R →
        fderiv ℝ (fderiv ℝ q) x v v + fderiv ℝ (fderiv ℝ q) x (J v) (J v) = 0 := by
  obtain ⟨hw, hweak⟩ := scalarWeakLaplace_of_initial_tests hK hC hμ hφ hf hu hl htest
  obtain ⟨q, hq, he⟩ := hweak.smooth_representative hK hw hR hball
  refine ⟨q, hq, he, ?_⟩
  intro v x hx
  rw [← scalarPlane_hessian hq]
  refine scalarPlane_vanishes isOpen_ball hq he v (J v) ?_ hx
  intro η hη _ hs
  have hbK : ball x₀ R ⊆ K := (ball_subset_ball (by linarith only [hR] : R ≤ 2 * R)).trans hball
  obtain ⟨d, hd⟩ := hplane v η hη (hs.trans (interior_maximal hbK isOpen_ball))
  have hc := (scalarPlane_smooth hη v (J v)).continuous
  obtain ⟨B, hB⟩ := hK.bddAbove_image hc.norm.continuousOn
  have hb : ∀ᵐ y ∂μ.restrict K, ‖scalarPlane v (J v) η y‖ ≤ B := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    exact hB (mem_image_of_mem _ hy)
  have hi := scalar_pairing_limit hC hμ hφ hf hu hl hc.aestronglyMeasurable hb
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := tendsto_nhds_unique (hi.add (ht.mul_const d)) hd
  rw [zero_mul, add_zero, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    hK.measurableSet hbK (by
      intro y hy
      rw [scalarPlane_zero_off v (J v) (fun h => hy.2 (hs h)), mul_zero])] at hh
  exact hh

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The almost everywhere upper bound on H(b) − u becomes a pointwise
bound on the smooth representative. -/
theorem scalar_representative_le {q f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hq : Continuous q) (he : q =ᵐ[μ.restrict U] f) {B : ℝ}
    (hb : ∀ᵐ x ∂μ.restrict U, f x ≤ B) : ∀ x ∈ U, q x ≤ B := by
  have h : q =ᵐ[μ.restrict U] (fun x => min (q x) B) := by
    filter_upwards [he, hb] with x hx hf
    exact (min_eq_left (hx.le.trans hf)).symm
  intro x hx
  exact (eqOn_open_of_ae_eq h hU hq.continuousOn
    (hq.min continuous_const).continuousOn hx).le.trans (min_le_right _ _)

end MMPCheck
