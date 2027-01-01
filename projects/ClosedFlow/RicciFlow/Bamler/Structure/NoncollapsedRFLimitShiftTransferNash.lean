/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftTransferRows

/-! # The Nash entropy and the curvature radius of a shifted row

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.657–659 (`𝒩_{(μ_{i,t})}(τ)`) and the
radius `r_Rm` of `subsec_setup_limit` (l.4471–4480), for the rows `SmoothSeq.shiftRows`
(`NoncollapsedRFLimitShiftTransferRows.lean`).

* `shiftRows_rowNash`: `𝒩_{(μ'_{k,t})}(τ) = 𝒩_{y, t₀}(τ)`, the argument of
  `box27DiagonalRowNash` at scale `1` with a possibly infinite lifespan.
* `shiftRows_radius`: the radius of the `k`-th shifted row at `(x, t - t₀)` is the radius of the
  original row on `(-T_j, 0) ∩ (-∞, t₀)` at `(x, t)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology ENNReal NNReal Manifold ContDiff

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

namespace SmoothSeq

variable {n : ℕ} [NeZero n] (S : SmoothSeq n)

/-- **The Nash entropy of a shifted row**: for `0 < τ < T_j - |t₀|`,
`𝒩_{(μ'_{k,t})}(τ) = 𝒩_{y, t₀}(τ)`. -/
theorem shiftRows_rowNash (r : ℕ → ShiftRow S) (k : ℕ) (τ : ℝ) (hτ : 0 < τ)
    (hτT : ENNReal.ofReal τ < (r k).T) :
    (S.shiftRows r).rowNash k τ =
      pointedNashEntropy (S.g (r k).j) (S.K (r k).j) ((r k).t₀ - τ) (r k).t₀ (r k).y := by
  set q := r k with hq
  have h1 : -τ ∈ limitTimes ((S.shiftRows r).T k) := by
    refine ⟨by linarith, ?_⟩
    change ENNReal.ofReal (-(-τ)) < q.T
    rw [neg_neg]
    exact hτT
  have h2 : -(τ / 2) ∈ limitTimes ((S.shiftRows r).T k) := by
    refine ⟨by linarith, ?_⟩
    change ENNReal.ofReal (-(-(τ / 2))) < q.T
    rw [neg_neg]
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hτT
  have hw : Icc (-τ) 0 ⊆ q.window := fun s hs =>
    ⟨hs.2, (ENNReal.ofReal_le_ofReal (by linarith [hs.1])).trans_lt hτT⟩
  have hK : IsEvolvingHeatKernel q.metric (-τ) 0 q.kernel :=
    q.isKernel_window (-τ) 0 (by linarith) hw
  have : BorelSpace (S.M q.j) := borelSpace_borelOf (S.M q.j)
  -- The measures of the row are the shifted kernel measures of `(y, 0)`.
  have hmeas : ∀ (s : ℝ) (hs : s ∈ limitTimes ((S.shiftRows r).T k)),
      (ProbabilityMeasure.toMeasure (((S.shiftRows r).μ k).probability ⟨s, hs⟩) :
        Measure (S.M q.j)) =
        (sliceVolume q.metric s).withDensity fun z => ENNReal.ofReal (q.kernel q.y 0 z s) := by
    intro s hs
    change q.closedFlow.kernel ⟨s, q.limitTimes_subset_window hs⟩ ⟨0, q.zero_mem_window⟩
      hs.1.le q.y = _
    rw [metricFlowOfRicciFlowOn_kernel, conjugateKernelMeasure_of_lt _ _ hs.1]
  have hcont : ∀ s, -τ ≤ s → s < 0 → Continuous fun z => q.kernel q.y 0 z s := fun s hs hs0 =>
    (continuous_of_kernelSmoothOn hK.smooth hs hs0 le_rfl).comp
      (continuous_const.prodMk continuous_id)
  -- The reproduction formula of `rowNash` gives the kernel `K'(y, 0; ·, -τ)`.
  have hinner : ∀ z : S.M q.j,
      ∫ y', q.kernel y' (-(τ / 2)) z (-τ) ∂(ProbabilityMeasure.toMeasure
        (((S.shiftRows r).μ k).probability ⟨-(τ / 2), h2⟩) : Measure (S.M q.j)) =
        q.kernel q.y 0 z (-τ) := by
    intro z
    rw [hmeas, integral_withDensity_eq_integral_toReal_smul
      (hcont _ (by linarith) (by linarith)).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hfun : (fun y' => (ENNReal.ofReal (q.kernel q.y 0 y' (-(τ / 2)))).toReal •
        q.kernel y' (-(τ / 2)) z (-τ)) =
        fun y' => q.kernel q.y 0 y' (-(τ / 2)) * q.kernel y' (-(τ / 2)) z (-τ) := by
      funext y'
      rw [ENNReal.toReal_ofReal (hK.positive _ _ (by linarith) (by linarith) le_rfl _ _).le,
        smul_eq_mul]
    rw [hfun]
    exact (hK.composition (-τ) (-(τ / 2)) 0 le_rfl (by linarith) (by linarith) le_rfl q.y z).symm
  rw [SmoothSeq.rowNash, dite_eq_left_of_eq_true (eq_true ⟨hτ, h1, h2⟩)]
  have hprob : IsProbabilityMeasure (ProbabilityMeasure.toMeasure
      (((S.shiftRows r).μ k).probability ⟨-τ, h1⟩) : Measure (S.M q.j)) :=
    (((S.shiftRows r).μ k).probability ⟨-τ, h1⟩).prop
  have hout := box27_integral_neg_log_sub_of_withDensity (X := S.M q.j) _ _
    (hcont _ le_rfl (by linarith)) (fun z => hK.positive _ _ le_rfl (by linarith) le_rfl q.y z)
    (hmeas _ h1) ((n : ℝ) / 2 * Real.log (4 * Real.pi * τ))
  -- Invariance under the shift (the parabolic rescaling at scale `1`).
  have hs0 : q.t₀ - τ ∈ limitTimes (S.T q.j) := by
    have h := q.window_subset (show -τ ∈ q.window from ⟨by linarith, by
      rw [neg_neg]; exact hτT⟩)
    simp only [mem_preimage, div_one] at h
    rwa [← sub_eq_add_neg] at h
  have hst : q.t₀ - τ < q.t₀ := sub_lt_self _ hτ
  have hKo := S.isKernel q.j _ _ hst ((limitTimes_ordConnected _).out hs0 q.t₀_mem)
  have hres := pointedNashEntropy_rescaled hKo le_rfl hst le_rfl one_pos q.t₀ q.y
  have he1 : (1 : ℝ) * (q.t₀ - τ - q.t₀) = -τ := by ring
  rw [he1, sub_self, mul_zero, finrank_euclideanSpace_fin] at hres
  rw [← hres]
  change (∫ z : S.M q.j, (-Real.log (∫ y' : S.M q.j, q.kernel y' (-(τ / 2)) z (-τ)
      ∂(ProbabilityMeasure.toMeasure (((S.shiftRows r).μ k).probability ⟨-(τ / 2), h2⟩) :
        Measure (S.M q.j))) - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ))
      ∂(ProbabilityMeasure.toMeasure (((S.shiftRows r).μ k).probability ⟨-τ, h1⟩) :
        Measure (S.M q.j))) - (n : ℝ) / 2 = _
  simp_rw [hinner]
  rw [hout]
  simp only [pointedNashEntropy, finrank_euclideanSpace_fin, sub_neg_eq_add, zero_add]

/-- **The radius of a shifted row** at `(x, t - t₀)` is the radius of the original row on the
window `(-T_j, 0) ∩ (-∞, t₀)` at `(x, t)`. -/
theorem shiftRows_radius (r : ℕ → ShiftRow S) (k : ℕ) (x : S.M (r k).j) (t : ℝ) :
    parabolicBoundRadius (fun s => riemannianEDistOf ((S.shiftRows r).g k s))
        (fun s y => Real.sqrt (normSq0S ((S.shiftRows r).g k s) y 4
          ((⟨(S.shiftRows r).g k⟩ : SolutionFamily (I := 𝓡 n) (M := S.M (r k).j)).rm04 s y)))
        (limitTimes ((S.shiftRows r).T k)) x (t - (r k).t₀) =
      parabolicBoundRadius (fun s => riemannianEDistOf (S.g (r k).j s))
        (fun s y => Real.sqrt (normSq0S (S.g (r k).j s) y 4
          ((⟨S.g (r k).j⟩ : SolutionFamily (I := 𝓡 n) (M := S.M (r k).j)).rm04 s y)))
        (limitTimes (S.T (r k).j) ∩ Iio (r k).t₀) x t := by
  have hg : (S.shiftRows r).g k = fun s => S.g (r k).j ((r k).t₀ + s) :=
    funext (r k).metric_apply
  have hI : limitTimes ((S.shiftRows r).T k) =
      (fun s => (r k).t₀ + s) ⁻¹' (limitTimes (S.T (r k).j) ∩ Iio (r k).t₀) :=
    Set.ext (r k).mem_limitTimes_iff
  rw [hI, hg]
  exact parabolicBoundRadius_shift (fun s => riemannianEDistOf (S.g (r k).j s))
    (fun s y => Real.sqrt (normSq0S (S.g (r k).j s) y 4
      ((⟨S.g (r k).j⟩ : SolutionFamily (I := 𝓡 n) (M := S.M (r k).j)).rm04 s y)))
    _ x t (r k).t₀

end SmoothSeq

end RicciFlow.Bamler.Structure
