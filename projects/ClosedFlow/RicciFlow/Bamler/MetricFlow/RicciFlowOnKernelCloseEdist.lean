/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalKernelTransport
import RicciFlow.Bamler.Transport.IntervalOrdinaryComparison

/-! # Close backward kernels and a Ricci bound give close points

Bamler, HK paper arXiv:2008.07093v3, `HK08-arxiv-3.tex`, `Cor_P_sub_Pvar`(b)
(l.1916–1925, proof l.2054–2107), used through the kernel-checked interval reverse comparison
`transport_subset_ordinary_on_of_continuous_threshold` (`IntervalOrdinaryComparison.lean`).

`metricFlowOfRicciFlowOn_edist_lt_of_ricci_le` is the generic form of step (C3) of the
curvature-floor route (`kernelSlab_edist_lt_of_floor`, `RowSliceGoodPointsFloorRoute.lean`):
for any closed connected Ricci flow on a compact interval `[α, β]` with its kernel, there is
`A' > 1` depending only on `n` such that if two points `x, x'` at the time `T₁` have backward
kernels `r`-close in `W₁` at the time `T₁ - r²`, and `|Ric| ≤ 4 n² r⁻²` on the ordinary
cylinder `P(x, T₁; A' r, -r², 0)`, then `d_{T₁}(x', x) < A' r`. The Ricci bound is a hypothesis
on the cylinder itself, so the lemma applies to any flow presentation (original or translated
slabs).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Transport MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal
universe u uE
namespace Bamler.SmoothFlow

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two interval transport distances with equal source times agree. -/
theorem distanceAtOn_congr_source {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {J : Set ℝ} (k : KernelFunction M)
    (hk : IsEvolvingHeatKernelOn g J k) (hJ : OrdConnected J) (p q : M × J) {s s' : ℝ}
    (h : s = s') (hs : s ∈ J) (hsp : s ≤ p.2.1) (hsq : s ≤ q.2.1) (hs' : s' ∈ J)
    (hsp' : s' ≤ p.2.1) (hsq' : s' ≤ q.2.1) :
    distanceAtOn g k hk hJ p q hs hsp hsq = distanceAtOn g k hk hJ p q hs' hsp' hsq' := by
  subst h
  rfl

/-- **(C3), generic: close backward kernels and a Ricci bound give close points.** There is
`A' > 1`, depending only on `n = dim E`, such that for every closed connected Ricci flow `g`
on `[α, β]` with kernel `k`, every `r > 0`, points `x, x'` at times `T₂ = T₁` and the slab time
`s = T₁ - r²`: if `|Ric| ≤ 4 n² r⁻²` on the cylinder `P(x, T₁; A' r, -r², 0)` and the
`W₁`-distance of the backward kernels of `x` and `x'` at `s` is `< r`, then
`d_{T₁}(x', x) < A' r` (`Cor_P_sub_Pvar`(b) with `α = A = 1`, `T⁻ = 1`, `T⁺ = 0`). -/
theorem metricFlowOfRicciFlowOn_edist_lt_of_ricci_le [NeZero (Module.finrank ℝ E)] :
    ∃ A' : ℝ, 1 < A' ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {k : KernelFunction M} {α β : ℝ}
      (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc α β))
      (hker : IsEvolvingHeatKernelOn g (Icc α β) k), α < β →
      ∀ r : ℝ, 0 < r → ∀ (T₁ T₂ s : Icc α β), (T₂ : ℝ) = T₁ → (s : ℝ) = T₁ - r ^ 2 →
      ∀ (hs₁ : s ≤ T₁) (hs₂ : s ≤ T₂) (x x' : M),
      (∀ τ : ℝ, τ ∈ Icc α β → (T₁ : ℝ) - r ^ 2 ≤ τ → τ ≤ T₁ → ∀ z : M,
        riemannianEDistOf (g T₁) x z < ENNReal.ofReal (A' * r) →
        Real.sqrt (normSq0S (g τ) z 2 (metricRicciAt (g τ) z)) ≤
          4 * (Module.finrank ℝ E : ℝ) ^ 2 / r ^ 2) →
      wassersteinOnePrimal
        ((metricFlowOfRicciFlowOn ordConnected_Icc hflow hker).kernelProbability s T₁ hs₁ x)
        ((metricFlowOfRicciFlowOn ordConnected_Icc hflow hker).kernelProbability s T₂ hs₂ x') <
        ENNReal.ofReal r →
      riemannianEDistOf (g T₁) x' x < ENNReal.ofReal (A' * r) := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨h1, hmain⟩ := transport_subset_ordinary_on_of_continuous_threshold.{uE, uE, u}
    (Module.finrank ℝ E) hn 1 1 (4 * (Module.finrank ℝ E : ℝ) ^ 2) 1 0 one_pos le_rfl
    (by positivity) zero_le_one le_rfl
  set A' := ordinaryComparisonContinuousThreshold (Module.finrank ℝ E) 1 1
    (4 * (Module.finrank ℝ E : ℝ) ^ 2) 1 0 with hA'
  refine ⟨A', h1, ?_⟩
  intro M _ _ _ _ _ _ g k α β hflow hker hαβ r hr T₁ T₂ s hT hs hs₁ hs₂ x x' hRicB hW
  -- the Riemannian form of the hypothesis
  have heq := metricFlowOfRicciFlowOn_kernel_wassersteinOne_eq ordConnected_Icc hflow hker
    hαβ subset_rfl s T₁ T₂ s.2.1 hs₁ hs₂ T₁.2.2 T₂.2.2 x x'
  have hW' := heq.symm.trans_lt hW
  set p : M × Icc α β := (x, T₁) with hp
  set q : M × Icc α β := (x', T₂) with hq
  have hsr : p.2.1 - 1 * r ^ 2 = s := by
    change (T₁ : ℝ) - 1 * r ^ 2 = s
    rw [hs]
    ring
  have hpast : p.2.1 - 1 * r ^ 2 ∈ Icc α β := by
    rw [hsr]
    exact s.2
  have hqmem : q ∈ transportNeighborhoodOn g k hker ordConnected_Icc p
      (1 * r) (1 * r ^ 2) (0 * r ^ 2) := by
    refine ⟨hpast, by rw [hsr]; exact hs₁, by rw [hsr]; exact hs₂, ?_, ?_⟩
    · change (T₂ : ℝ) ≤ T₁ + 0 * r ^ 2
      rw [hT]
      simp
    · rw [distanceAtOn_congr_source g k hker ordConnected_Icc p q hsr hpast _ _ s.2 hs₁ hs₂,
        one_mul]
      exact ENNReal.toReal_lt_of_lt_ofReal hW'
  have hRic : ∀ z ∈ ordinaryNeighborhoodOn g p (A' * r) (1 * r ^ 2) (0 * r ^ 2),
      Real.sqrt (normSq0S (g z.2.1) z.1 2 (metricRicciAt (g z.2.1) z.1)) ≤
        4 * (Module.finrank ℝ E : ℝ) ^ 2 / r ^ 2 := by
    rintro ⟨z, τ⟩ ⟨hτ1, hτ2, hτ3⟩
    change (T₁ : ℝ) - 1 * r ^ 2 ≤ τ at hτ1
    change (τ : ℝ) ≤ T₁ + 0 * r ^ 2 at hτ2
    change (riemannianEDistOf (g T₁) x z).toReal < A' * r at hτ3
    exact hRicB τ τ.2 (by linarith) (by linarith)
      z ((ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr hτ3)
  have hsub := hmain A' le_rfl rfl hflow ordConnected_Icc k hker p r hr hpast hRic hqmem
  obtain ⟨-, -, hd⟩ := hsub
  change (riemannianEDistOf (g T₁) x x').toReal < A' * r at hd
  have hcomm : riemannianEDistOf (g T₁) x' x = riemannianEDistOf (g T₁) x x' := by
    have e1 := metricFlowOfRicciFlowOn_edist ordConnected_Icc hflow hker T₁ x' x
    have e2 := metricFlowOfRicciFlowOn_edist ordConnected_Icc hflow hker T₁ x x'
    rw [← e1, ← e2]
    exact edist_comm _ _
  rw [hcomm]
  exact (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr hd

end Bamler.SmoothFlow
