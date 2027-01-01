/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import ScalarMean
import ScalarLocal

/-! # Weak initial-current tests and the scalar equation on a compact chart

Work throughout with the flat measure, the complex eigenvalues relative
to the flat Kähler form β and the density ratio ρ = 𝒱 / βⁿ. The weak
tests use one positive cutoff for the mass and arbitrary compactly
supported trace and complex-line tests for the identification.
-/

open Set Metric Filter MeasureTheory MeasureTheory.Measure
open scoped ContDiff Topology Laplacian

noncomputable section
namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- W is the pairing of ω(t) with a fixed smooth positive test dominating
β^(n-1)/(n-1)! on K. In the two remaining test families d is the fixed
pairing with χ. No bound at time zero for φ is used. -/
def scalarChartTests (μ : Measure E) (n : ℕ) (K : Set E) (T : ℝ)
    (φ : ℝ → E → ℝ) (u : E → ℝ) (J : E → E) : Prop :=
  IntegrableOn u K μ ∧
  ContinuousOn (fun p : ℝ × E => φ p.1 p.2) (Ioo 0 T ×ˢ K) ∧
  (∃ (v tr : ℝ → E → ℝ) (ρ : E → ℝ) (W : ℝ → ℝ) (w : ℝ),
    ContinuousOn (fun p : ℝ × E => v p.1 p.2) (Ioo 0 T ×ˢ K) ∧
    (∀ s ∈ Ioo 0 T, ∀ y ∈ K, HasDerivAt (fun t => φ t y) (v s y) s) ∧
    (∀ t ∈ Ioo 0 T, ContinuousOn (tr t) K) ∧
    ContinuousOn ρ K ∧ (∀ y ∈ K, 0 < ρ y) ∧
    (∀ t ∈ Ioo 0 T, ∀ y ∈ K, ∃ e : Fin n → ℝ, (∀ i, 0 < e i) ∧
      tr t y = ∑ i, e i ∧ v t y = 2 * Real.log ((∏ i, e i) / ρ y)) ∧
    (∀ᶠ t in 𝓝[>] 0, (∫ y in K, tr t y ∂μ) ≤ W t) ∧ Tendsto W (𝓝[>] 0) (𝓝 w)) ∧
  (∀ η : E → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ interior K →
    ∃ d : ℝ, Tendsto (fun t => (∫ y in K, (φ t y - u y) * Δ η y ∂μ) + t * d)
      (𝓝[>] 0) (𝓝 0)) ∧
  ∀ (v : E) (η : E → ℝ), ContDiff ℝ ∞ η → tsupport η ⊆ interior K →
    ∃ d : ℝ, Tendsto (fun t =>
      (∫ y in K, (φ t y - u y) * scalarPlane v (J v) η y ∂μ) + t * d) (𝓝[>] 0) (𝓝 0)

variable {μ : Measure E} [μ.IsAddHaarMeasure] {K : Set E} {n : ℕ} {T b d D : ℝ}
    {φ : ℝ → E → ℝ} {u : E → ℝ} {J : E → E}

/-- The compact chart tests give both the almost everywhere time limit
and a smooth pluriharmonic representative for its difference from u. -/
theorem scalarChartTests.identify (h : scalarChartTests μ n K T φ u J)
    (hK : IsCompact K) {x : E} {R : ℝ} (hR : 0 < R) (hball : ball x (2 * R) ⊆ K)
    (hb : 0 < b) (hT : 2 * b < T)
    (hc : ∀ y ∈ K, ConcaveOn ℝ (Ioo 0 T) (fun t => φ t y - d * t * Real.log t))
    (hs : ∀ y ∈ K, |φ b y| ≤ D ∧ |φ (2 * b) y| ≤ D) :
    (∀ᵐ y ∂μ.restrict K, Tendsto (fun t => φ t y) (𝓝[>] 0) (𝓝 (scalarTrace φ y))) ∧
    ∃ Q : E → ℝ, ContDiff ℝ ∞ Q ∧ Q =ᵐ[μ.restrict (ball x R)] (scalarTrace φ - u) ∧
      ∀ w : E, fderiv ℝ (fderiv ℝ Q) x w w + fderiv ℝ (fderiv ℝ Q) x (J w) (J w) = 0 := by
  obtain ⟨hu, hφ, ⟨v, tr, ρ, W, w, hv, hd, htr, hρ, hp, he, hW, hw⟩, htest, hplane⟩ := h
  have hvel (t : ℝ) (ht : t ∈ Ioo 0 T) (y : E) (hy : y ∈ K) :
      v t y ≤ 2 * tr t y + 2 * |Real.log (ρ y)| := by
    obtain ⟨e, hpos, ht', hv'⟩ := he t ht y hy
    rw [ht', hv']
    exact scalar_speed_upper e hpos (hp _ hy)
  have ht0 : 0 < T := by linarith
  obtain ⟨m, hm⟩ := scalar_mean_lower ht0 hK hφ hv hd htr
    (hρ.log (fun y hy => (hp y hy).ne')) hvel hW hw
  let : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hi (t : ℝ) (ht : t ∈ Ioc 0 b) : Integrable (φ t) (μ.restrict K) := by
    have ht' : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_lt (by linarith)⟩
    have hf : ContinuousOn (φ t) K :=
      hφ.comp (Continuous.prodMk_right t).continuousOn (fun _ hy => ⟨ht', hy⟩)
    exact hf.integrableOn_compact hK
  obtain ⟨hf, ht, hl⟩ := scalar_trace_of_concavity (μ := μ.restrict K) hb hT
    ((ae_restrict_mem hK.measurableSet).mono hc)
    ((ae_restrict_mem hK.measurableSet).mono hs) hi hm
  have hi' : ∀ᶠ t in 𝓝[>] 0, IntegrableOn (φ t) K μ := by
    filter_upwards [Ioo_mem_nhdsGT hb] with t ht'
    exact hi _ (Ioo_subset_Ioc_self ht')
  obtain ⟨Q, hQ, hQe, hQp⟩ := scalar_trace_local (μ := μ) hK hR hball
    (C := 1) ENNReal.one_ne_top (by simp) hi' hf hu hl htest J hplane
  exact ⟨ht, Q, hQ, hQe, fun z => hQp z x (mem_ball_self hR)⟩

end MMPCheck
end
