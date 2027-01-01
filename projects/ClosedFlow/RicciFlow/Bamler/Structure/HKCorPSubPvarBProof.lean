/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowPStarRadiusProof
import RicciFlow.Bamler.Transport.IntervalOrdinaryComparison
import RicciFlow.Bamler.MetricFlow.OriginalKernelTransport

/-! # `Cor_P_sub_Pvar`(b) for the heat-kernel metric flow of a Ricci flow

Bamler, HK paper arXiv:2008.07093v3, `HK08-arxiv-3.tex`, `Cor_P_sub_Pvar`(b), l.1916–1925
(proof l.2054–2107), with `A = 2`, `T^± = 2`.

* `mem_transportNeighborhoodOn_of_mem_parabolicNeighborhood` — a point of the `P*`
  neighbourhood of `metricFlowOfRicciFlowOn` lies in the interval transport neighbourhood
  `transportNeighborhoodOn` of the same kernel (the metric-flow rows are the conjugate heat
  kernel measures, and the primal `W₁` is the Riemannian one).
* `hkCorPSubPvarB` — `HKCorPSubPvarBStatement`, from the kernel-checked interval reverse
  comparison `transport_subset_ordinary_on_of_continuous_threshold` (Corollary 9.6(b) on the
  original time domain) with `α = 1`, `A = 2`, `T^± = 2` and
  `A' = ordinaryComparisonContinuousThreshold n 1 2 K 2 2`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Transport
open scoped ENNReal NNReal Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two interval transport distances with equal source times agree. -/
theorem distanceAtOn_congr_source {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {J : Set ℝ} (k : KernelFunction M)
    (hk : IsEvolvingHeatKernelOn g J k) (hJ : OrdConnected J) (p q : M × J) {s s' : ℝ}
    (h : s = s') (hs : s ∈ J) (hsp : s ≤ p.2.1) (hsq : s ≤ q.2.1) (hs' : s' ∈ J)
    (hsp' : s' ≤ p.2.1) (hsq' : s' ≤ q.2.1) :
    distanceAtOn g k hk hJ p q hs hsp hsq = distanceAtOn g k hk hJ p q hs' hsp' hsq' := by
  subst h
  rfl

/-- **`Cor_P_sub_Pvar`(b), `A = 2`, `T^± = 2`, for `metricFlowOfRicciFlowOn`.** With `α = 1`,
`A' = ordinaryComparisonContinuousThreshold n 1 2 K 2 2`: a point of the metric-flow `P*`
neighbourhood lies in the interval transport neighbourhood of the same kernel, and the
interval reverse comparison puts it in the ordinary neighbourhood `P(x₀, t₀; A' r, -2r², 2r²)`.
-/
theorem hkCorPSubPvarB : HKCorPSubPvarBStatement.{u} E := by
  intro _ K hK
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨h1, hmain⟩ := transport_subset_ordinary_on_of_continuous_threshold.{uE, uE, u}
    (Module.finrank ℝ E) hn 1 2 K 2 2 one_pos one_le_two hK zero_le_two zero_le_two
  set A' := ordinaryComparisonContinuousThreshold (Module.finrank ℝ E) 1 2 K 2 2 with hA'
  refine ⟨A', zero_lt_one.trans h1, ?_⟩
  intro M _ _ _ _ _ _ α β g hg k hk t₀ x₀ r hr hb hRic y hy
  have hrr : (0 : ℝ) < r := hr
  have hm2 : ((2 * r ^ 2 : ℝ≥0) : ℝ) = 2 * (r : ℝ) ^ 2 := by push_cast; ring
  have h2r : (((2 * r : ℝ≥0) : ℝ≥0∞)) = ENNReal.ofReal (2 * (r : ℝ)) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    push_cast
    rfl
  set p : M × Icc α β := (x₀, t₀) with hp
  have hb' : p.2.1 - 2 * (r : ℝ) ^ 2 ∈ Icc α β := by
    rw [← hm2]
    exact hb
  have hRic' : ∀ q ∈ ordinaryNeighborhoodOn g p (A' * r) (2 * (r : ℝ) ^ 2) (2 * (r : ℝ) ^ 2),
      Real.sqrt (normSq0S (g q.2.1) q.1 2 (metricRicciAt (g q.2.1) q.1)) ≤ K / (r : ℝ) ^ 2 := by
    rintro ⟨z, s⟩ ⟨hs1, hs2, hs3⟩
    refine hRic s s.2 (abs_le.mpr ⟨by linarith, by linarith⟩) z ?_
    exact (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr hs3
  have hsub := hmain A' le_rfl rfl hg ordConnected_Icc k hk p r hrr hb' hRic'
  obtain ⟨hyt, hup, hcost⟩ := hy
  have hyt' : (t₀ : ℝ) - ((2 * r ^ 2 : ℝ≥0) : ℝ) ≤ y.time := hyt
  have hαβ : α < β := by
    have := hb.1
    have := t₀.2.2
    nlinarith
  have hst : (t₀ : ℝ) - ((2 * r ^ 2 : ℝ≥0) : ℝ) ≤ t₀ := sub_le_self _ (2 * r ^ 2).coe_nonneg
  have heq := metricFlowOfRicciFlowOn_kernel_wassersteinOne_eq ordConnected_Icc hg hk hαβ
    subset_rfl ⟨_, hb⟩ t₀ y.time hb.1 hst hyt t₀.2.2 y.time.2.2 x₀ y.point
  rw [heq, h2r] at hcost
  have hq : ((show M from y.point), y.time) ∈ transportNeighborhoodOn g k hk ordConnected_Icc p
      (2 * r) (2 * (r : ℝ) ^ 2) (2 * (r : ℝ) ^ 2) := by
    refine ⟨hb', sub_le_self _ (by positivity), by rw [← hm2]; exact hyt', by
      change (y.time : ℝ) ≤ t₀ + 2 * (r : ℝ) ^ 2
      rw [← hm2]
      exact hup, ?_⟩
    rw [distanceAtOn_congr_source g k hk ordConnected_Icc _ _
      (s' := (t₀ : ℝ) - ((2 * r ^ 2 : ℝ≥0) : ℝ)) (by rw [hm2]) _ _ _ hb hst hyt']
    exact ENNReal.toReal_lt_of_lt_ofReal hcost
  obtain ⟨-, -, hd⟩ := hsub hq
  exact (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr hd

end RicciFlow.Bamler.Structure
