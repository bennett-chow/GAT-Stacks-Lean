/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27Diagonal
import RicciFlow.Bamler.Entropy.ParabolicScaling
import RicciFlow.Analysis.Heat.SmoothKernelContract

/-! # The Nash entropy of a rescaled row

`Box27DiagonalRowNashStatement` (`Box27Diagonal.lean`) is proved here as `box27DiagonalRowNash`:
the Nash entropy `𝒩_{(μ'_{k,t})}(τ)` (Bamler III, l.657–659) of the `k`-th row of `S.rows r`
is the pointed Nash entropy `𝒩_{y,t₀}(τ / c)` of the original row.

* The density of `μ'_{k,-τ}` read through the reproduction formula of `rowNash` is the rescaled
  kernel `K'(y, 0; ·, -τ)` (`IsEvolvingHeatKernel.composition`), so `rowNash` is the smooth
  `pointedNashEntropy g' K' (-τ) 0 y` (the integral computation of the model test
  `limitPointedNash_evolvingMetricFlowOfSuperRicciFlowOn`).
* Parabolic invariance (`pointedNashEntropy_rescaled`) identifies it with
  `pointedNashEntropy g K (t₀ - τ/c) t₀ y`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology ENNReal NNReal Manifold ContDiff

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- The entropy integral against a probability measure with a positive continuous density. -/
theorem box27_integral_neg_log_sub_of_withDensity {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (ν vol : Measure X)
    [IsProbabilityMeasure ν] {k : X → ℝ} (hk : Continuous k) (hpos : ∀ p, 0 < k p)
    (hν : ν = vol.withDensity fun y => ENNReal.ofReal (k y)) (c : ℝ) :
    ∫ y, (-Real.log (k y) - c) ∂ν = -(∫ y, k y * Real.log (k y) ∂vol) - c := by
  have hlog : Continuous fun p => Real.log (k p) := hk.log fun p => (hpos p).ne'
  have hint : Integrable (fun p => Real.log (k p)) ν :=
    hlog.integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  rw [integral_sub (f := fun y => -Real.log (k y)) (g := fun _ => c) hint.neg (integrable_const c),
    integral_neg, integral_const]
  simp only [probReal_univ, one_smul]
  rw [hν, integral_withDensity_eq_integral_toReal_smul hk.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hfun : (fun p => (ENNReal.ofReal (k p)).toReal • Real.log (k p)) =
      fun p => k p * Real.log (k p) := by
    funext p
    rw [ENNReal.toReal_ofReal (hpos p).le, smul_eq_mul]
  rw [hfun]

/-- **The Nash entropy of a rescaled row** (`Box27DiagonalRowNashStatement`). -/
theorem box27DiagonalRowNash : Box27DiagonalRowNashStatement := by
  intro n _ S r k τ hτ hτT
  set q := r k with hq
  have hc := q.c_pos
  have hcd : 0 < q.c * q.d := mul_pos hc q.d_pos
  have h1 : -τ ∈ limitTimes ((S.rows r).T k) := by
    refine ⟨by linarith, ?_⟩
    change ENNReal.ofReal (-(-τ)) < ENNReal.ofReal (q.c * q.d)
    rw [neg_neg, ENNReal.ofReal_lt_ofReal_iff hcd]
    exact hτT
  have h2 : -(τ / 2) ∈ limitTimes ((S.rows r).T k) := by
    refine ⟨by linarith, ?_⟩
    change ENNReal.ofReal (-(-(τ / 2))) < ENNReal.ofReal (q.c * q.d)
    rw [neg_neg, ENNReal.ofReal_lt_ofReal_iff hcd]
    linarith
  have hw : Icc (-τ) 0 ⊆ q.window := fun s hs => ⟨by linarith [hs.1], hs.2⟩
  have hK : IsEvolvingHeatKernel q.metric (-τ) 0 q.kernel :=
    q.isKernel_window (-τ) 0 (by linarith) hw
  have : BorelSpace (S.M q.j) := borelSpace_borelOf (S.M q.j)
  -- The measures of the row are the rescaled kernel measures of `(y, 0)`.
  have hmeas : ∀ (s : ℝ) (hs : s ∈ limitTimes ((S.rows r).T k)),
      (ProbabilityMeasure.toMeasure (((S.rows r).μ k).probability ⟨s, hs⟩) :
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
        (((S.rows r).μ k).probability ⟨-(τ / 2), h2⟩) : Measure (S.M q.j)) =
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
      (((S.rows r).μ k).probability ⟨-τ, h1⟩) : Measure (S.M q.j)) :=
    (((S.rows r).μ k).probability ⟨-τ, h1⟩).prop
  have hout := box27_integral_neg_log_sub_of_withDensity (X := S.M q.j) _ _
    (hcont _ le_rfl (by linarith)) (fun z => hK.positive _ _ le_rfl (by linarith) le_rfl q.y z)
    (hmeas _ h1) ((n : ℝ) / 2 * Real.log (4 * Real.pi * τ))
  -- Parabolic invariance.
  have hs0 : q.t₀ - τ / q.c ∈ limitTimes (S.T q.j) := by
    have h := q.window_subset (show -τ ∈ q.window from ⟨by linarith, by linarith⟩)
    simp only [mem_preimage, neg_div] at h
    rwa [← sub_eq_add_neg] at h
  have hst : q.t₀ - τ / q.c < q.t₀ := sub_lt_self _ (div_pos hτ hc)
  have hKo := S.isKernel q.j _ _ hst ((limitTimes_ordConnected _).out hs0 q.t₀_mem)
  have hres := pointedNashEntropy_rescaled hKo le_rfl hst le_rfl hc q.t₀ q.y
  have he1 : q.c * (q.t₀ - τ / q.c - q.t₀) = -τ := by
    rw [sub_sub_cancel_left, mul_neg, mul_div_cancel₀ _ hc.ne']
  rw [he1, sub_self, mul_zero, finrank_euclideanSpace_fin] at hres
  rw [← hres]
  change (∫ z : S.M q.j, (-Real.log (∫ y' : S.M q.j, q.kernel y' (-(τ / 2)) z (-τ)
      ∂(ProbabilityMeasure.toMeasure (((S.rows r).μ k).probability ⟨-(τ / 2), h2⟩) :
        Measure (S.M q.j))) - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ))
      ∂(ProbabilityMeasure.toMeasure (((S.rows r).μ k).probability ⟨-τ, h1⟩) :
        Measure (S.M q.j))) - (n : ℝ) / 2 = _
  simp_rw [hinner]
  rw [hout]
  simp only [pointedNashEntropy, finrank_euclideanSpace_fin, sub_neg_eq_add, zero_add]

end RicciFlow.Bamler.Structure
