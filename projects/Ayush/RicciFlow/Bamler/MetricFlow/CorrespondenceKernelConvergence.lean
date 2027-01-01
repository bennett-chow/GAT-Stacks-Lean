/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceLocalKernelControl
import RicciFlow.Bamler.MetricFlow.CorrespondenceSymmetry
import RicciFlow.Bamler.MetricFlow.CorrespondenceCostLaws
import RicciFlow.MeasureTheory.Measure.SupportConvergence
/-! # Actual backward kernel convergence to a supported target -/
universe u v w
open Set MeasureTheory Filter
open scoped ENNReal Topology
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A J : Set ℝ}

/-- Within-convergence retaining s and t, together with convergence of actual
terminal points to a supported point of the GIVEN target, forces primal
transport convergence of their actual backward kernel rows. No ambient
completeness, separability or moment assumption is required. Use fixed positive
target-ball mass and the NON-STRICT Lemma5.15 estimate in the target-first order. -/
theorem tendsto_kernelTransportCost_of_supported_target
    (C : Correspondence.{u, v} F A) (μ : ∀ i, (F i).ConjugateHeatFlow)
    (φ : ℕ → ι) (j : ι) (s t : A)
    (hs : ∀ n, (s : ℝ) ∈ C.times (φ n)) (ht : ∀ n, (t : ℝ) ∈ C.times (φ n))
    (hsj : (s : ℝ) ∈ C.times j) (htj : (t : ℝ) ∈ C.times j)
    (hst : s ≤ t) (hsJ : (s : ℝ) ∈ J) (htJ : (t : ℝ) ∈ J)
    (hd : Tendsto (fun n => C.fDistanceWithin (φ n) j (μ (φ n)) (μ j) J) atTop (𝓝 0))
    (x : (F j).Slice ⟨t, C.subset_domain j htj⟩)
    (hx : x ∈ ((μ j).probability ⟨t, C.subset_domain j htj⟩ : Measure _).support)
    (xn : ∀ n, (F (φ n)).Slice ⟨t, C.subset_domain (φ n) (ht n)⟩)
    (hxn : Tendsto (fun n => C.embedding (φ n) ⟨t, ht n⟩ (xn n))
      atTop (𝓝 (C.embedding j ⟨t, htj⟩ x))) :
    Tendsto (fun n => C.kernelTransportCost (φ n) j ⟨s, hs n, hsj⟩
      ⟨t, ht n, htj⟩ hst (xn n, x)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hηR : 0 < (η : ℝ) := by exact_mod_cast hη
  let r : ℝ := η / 4
  have hr : 0 < r := div_pos hηR (by norm_num)
  have hmpos : 0 < ((μ j).probability ⟨t, C.subset_domain j htj⟩ : Measure _)
      (Metric.ball x r) := by
    exact (Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds x hr)
  obtain ⟨c, _hc, hcpos, hcm⟩ := ENNReal.lt_iff_exists_real_btwn.mp hmpos
  have hcR : 0 < c := ENNReal.ofReal_pos.mp hcpos
  have hmass : ENNReal.ofReal (2 * (c / 2)) ≤
      ((μ j).probability ⟨t, C.subset_domain j htj⟩ : Measure _) (Metric.ball x r) := by
    simpa only [show 2 * (c / 2) = c by ring] using hcm.le
  have hp := (tendsto_iff_edist_tendsto_0.mp hxn).eventually_lt_const (ENNReal.ofReal_pos.mpr hr)
  filter_upwards [hd.eventually_lt_const (ENNReal.ofReal_pos.mpr (mul_pos (half_pos hcR) hr)), hp]
    with n hn hpn
  have hdn : C.fDistanceWithin j (φ n) (μ j) (μ (φ n)) J ≤
      ENNReal.ofReal ((c / 2) * r) := by
    rw [C.fDistanceWithin_comm]
    exact hn.le
  have hpn' : edist (C.embedding j ⟨t, htj⟩ x) (C.embedding (φ n) ⟨t, ht n⟩ (xn n)) ≤
      ENNReal.ofReal r := by rw [edist_comm]; exact hpn.le
  have hcost := C.kernelTransportCost_le_four_mul_of_local_mass j (φ n)
    ⟨s, hsj, hs n⟩ ⟨t, htj, ht n⟩ hst (μ j) (μ (φ n)) hsJ htJ (x, xn n)
      (half_pos hcR) hdn hpn' hmass
  have he : ENNReal.ofReal (4 * r) = (η : ℝ≥0∞) := by
    have hh : 4 * r = (η : ℝ) := by dsimp [r]; ring
    rw [hh, ENNReal.ofReal_coe_nnreal]
  have hswap : C.kernelTransportCost (φ n) j ⟨s, hs n, hsj⟩ ⟨t, ht n, htj⟩ hst (xn n, x) =
      C.kernelTransportCost j (φ n) ⟨s, hsj, hs n⟩ ⟨t, htj, ht n⟩ hst (x, xn n) := by
    exact C.kernelTransportCost_swap j (φ n) ⟨s, hsj, hs n⟩ ⟨t, htj, ht n⟩ hst (x, xn n)
  exact hswap.trans_le (hcost.trans (he.trans_le hηε.le))
end Bamler.MetricFlow.Correspondence
