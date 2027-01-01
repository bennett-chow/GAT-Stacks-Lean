/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenter
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelContinuity
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelZeroDim

/-! # Transfer of the kernel through the centre-of-mass reparametrizations

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21(b)); Hamilton 1995, §4.

`limitRowGlueCenterKernel` proves `LimitRowGlueCenterKernelStatement E`. Fix a compact `K` of
pairs in `W_α × W_β` with `t(y) < t(x)`, and `ε > 0`.

* The time gap `t(x) - t(y)` has a positive minimum `δ` on `K`. With the compact sets
  `K'_α ⊆ W_α`, `K'_β ⊆ W_β` of `reparam_eq` for the two projections of `K`, the pairs
  `(Θ^α_k x, Θ^β_k y)` lie for large `k` in the compact `L = {(x', y') ∈ K'_α × K'_β :
  t(y') + δ ≤ t(x')}` (the reparametrizations preserve time), and `ψ_k = ψ^α_k ∘ Θ^α_k`,
  `ψ_k = ψ^β_k ∘ Θ^β_k` there. The field `kernel_pairs` of the atlas on `L` gives
  `|K_k(ψ_k x, ψ_k y) - K^∞(Θ^α_k x, Θ^β_k y)| < ε/2`.
* The limit kernel is continuous at every pair of `K` (`continuousAt_regularPartHeatKernel`,
  `continuousAt_regularPartHeatKernel_of_dim_eq_zero`: the second point lies in `ℛ* ⊆ ℛ`), and
  `Θ → id` locally uniformly (`reparam_tendsto`); a finite subcover of `K` gives
  `|K^∞(Θ^α_k x, Θ^β_k y) - K^∞(x, y)| < ε/2` for large `k`, uniformly on `K`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **The limit kernel is continuous** at `(x, y)` with `y` regular and `t(y) < t(x)`, for a
metric flow pair over `(-∞, 0]`. -/
theorem lrgck_continuousAt (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (hR : R.times = Iic 0)
    {x y : R.flow.SpaceTime} (hy : y ∈ R.flow.regularPart) (hyx : (y.time : ℝ) < x.time) :
    ContinuousAt (fun z : R.flow.SpaceTime × R.flow.SpaceTime =>
      R.flow.regularPartHeatKernel z.1 z.2) (x, y) := by
  have hI : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    intro t ht
    refine ⟨t - 1, ?_, by linarith⟩
    rw [hR] at ht ⊢
    exact (show t - 1 ≤ 0 by have : t ≤ 0 := ht; linarith)
  obtain ⟨c, hct, hyr⟩ := hy
  rcases Nat.eq_zero_or_pos c.dim with h0 | hpos
  · exact continuousAt_regularPartHeatKernel_of_dim_eq_zero hI hIl ⟨c, h0, hct, hyr⟩ hyx
  · exact continuousAt_regularPartHeatKernel hI hIl hpos ⟨c, rfl, hct, hyr⟩ hyx

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Transfer of the kernel** (`LimitRowGlueCenterKernelStatement E`). See the module
docstring. -/
theorem limitRowGlueCenterKernel : LimitRowGlueCenterKernelStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A D α β K hK hKd ε hε
  have hR : R.times = Iic 0 := hZ.2.1
  -- the limit kernel moves little under the reparametrizations, uniformly on `K`
  have hloc : ∀ z ∈ K, ∃ N ∈ 𝓝 z, ∀ᶠ k in atTop, ∀ w ∈ N,
      |R.flow.regularPartHeatKernel (D.reparam α k w.1) (D.reparam β k w.2) -
        R.flow.regularPartHeatKernel w.1 w.2| < ε / 2 := by
    rintro ⟨z1, z2⟩ hz
    obtain ⟨h1, h2, h3⟩ := hKd _ hz
    have hreg : z2 ∈ R.flow.regularPart :=
      limitRowStar_subset_regularPart hR hS hI hIn hcompat (A.dom_subset β h2)
    have hc := lrgck_continuousAt R hR hreg h3
    have hball := hc.preimage_mem_nhds
      (Metric.ball_mem_nhds (R.flow.regularPartHeatKernel z1 z2) (by positivity : 0 < ε / 4))
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hball
    obtain ⟨N1, hN1, hk1⟩ := D.reparam_tendsto α z1 h1 U hU
    obtain ⟨N2, hN2, hk2⟩ := D.reparam_tendsto β z2 h2 V hV
    refine ⟨(N1 ∩ U) ×ˢ (N2 ∩ V), prod_mem_nhds (inter_mem hN1 hU) (inter_mem hN2 hV), ?_⟩
    filter_upwards [hk1, hk2] with k hk1 hk2 w hw
    have ha : dist (R.flow.regularPartHeatKernel (D.reparam α k w.1) (D.reparam β k w.2))
        (R.flow.regularPartHeatKernel z1 z2) < ε / 4 :=
      hUV (mk_mem_prod (hk1 w.1 hw.1.1) (hk2 w.2 hw.2.1))
    have hb : dist (R.flow.regularPartHeatKernel w.1 w.2)
        (R.flow.regularPartHeatKernel z1 z2) < ε / 4 := hUV (mk_mem_prod hw.1.2 hw.2.2)
    rw [Real.dist_eq] at ha hb
    rw [abs_sub_lt_iff] at ha hb ⊢
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  choose! N hN hkN using hloc
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover N hN
  have hpart1 : ∀ᶠ k in atTop, ∀ z ∈ K,
      |R.flow.regularPartHeatKernel (D.reparam α k z.1) (D.reparam β k z.2) -
        R.flow.regularPartHeatKernel z.1 z.2| < ε / 2 := by
    filter_upwards [(eventually_all_finset t).2 fun z hz => hkN z (htK z hz)] with k hk z hz
    obtain ⟨z0, hz0, hzz⟩ := mem_iUnion₂.1 (hcov hz)
    exact hk z0 hz0 z hzz
  -- the time gap on `K`
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · exact Eventually.of_forall fun i z hz => by rw [hKe] at hz; exact absurd hz (by simp)
  have htc : Continuous fun z : R.flow.SpaceTime × R.flow.SpaceTime =>
      (z.1.time : ℝ) - z.2.time :=
    (R.flow.continuous_time.comp continuous_fst).sub (R.flow.continuous_time.comp continuous_snd)
  obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn hKne htc.continuousOn
  set δ : ℝ := (z0.1.time : ℝ) - z0.2.time with hδdef
  have hδ : 0 < δ := by have := (hKd z0 hz0).2.2; rw [hδdef]; linarith
  have hgap : ∀ z ∈ K, (z.2.time : ℝ) + δ ≤ z.1.time := by
    intro z hz
    have h := isMinOn_iff.1 hmin z hz
    have h' : δ ≤ (z.1.time : ℝ) - z.2.time := h
    linarith
  -- the compact sets of `reparam_eq`
  have hK1 : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  have hK1W : Prod.fst '' K ⊆ A.dom α := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hKd z hz).1
  have hK2 : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  have hK2W : Prod.snd '' K ⊆ A.dom β := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hKd z hz).2.1
  obtain ⟨K1', hK1', hK1'W, hev1⟩ := D.reparam_eq α _ hK1 hK1W
  obtain ⟨K2', hK2', hK2'W, hev2⟩ := D.reparam_eq β _ hK2 hK2W
  set L : Set (R.flow.SpaceTime × R.flow.SpaceTime) :=
    (K1' ×ˢ K2') ∩ {w | (w.2.time : ℝ) + δ ≤ w.1.time} with hLdef
  have hL : IsCompact L :=
    (hK1'.prod hK2').inter_right
      (isClosed_le ((R.flow.continuous_time.comp continuous_snd).add continuous_const)
        (R.flow.continuous_time.comp continuous_fst))
  have hLd : ∀ w ∈ L, w.1 ∈ A.dom α ∧ w.2 ∈ A.dom β ∧ (w.2.time : ℝ) < w.1.time := by
    intro w hw
    have h3 : (w.2.time : ℝ) + δ ≤ w.1.time := hw.2
    exact ⟨hK1'W hw.1.1, hK2'W hw.1.2, by linarith⟩
  have hkp := A.kernel_pairs α β L hL hLd (ε / 2) (by positivity)
  filter_upwards [hpart1, hev1, hev2, hkp] with k hk1 hk2 hk3 hk4 z hz
  obtain ⟨hz1, hz1e⟩ := hk2 z.1 ⟨z, hz, rfl⟩
  obtain ⟨hz2, hz2e⟩ := hk3 z.2 ⟨z, hz, rfl⟩
  have hw : (D.reparam α k z.1, D.reparam β k z.2) ∈ L := by
    refine ⟨⟨hz1, hz2⟩, ?_⟩
    change ((D.reparam β k z.2).time : ℝ) + δ ≤ (D.reparam α k z.1).time
    rw [D.reparam_time, D.reparam_time]
    exact hgap z hz
  have h4 := hk4 _ hw
  simp only [D.reparam_time] at h4
  have h1 := hk1 z hz
  rw [hz1e, hz2e]
  rw [abs_sub_lt_iff] at h1 h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h4.1, h4.2]

end RicciFlow.Bamler.Structure
