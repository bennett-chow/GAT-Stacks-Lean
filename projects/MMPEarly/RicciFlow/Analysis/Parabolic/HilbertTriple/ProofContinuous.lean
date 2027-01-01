/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HilbertTriple.ProofEnergy

/-! Construct the middle-space curve from uniform Cauchy convergence. No middle-space
representative, trace, compact embedding, or separability of either Hilbert space is assumed. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Pro.HilbertTriple
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
variable (V W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Convergence of the two graph factors makes the actual W curves uniformly Cauchy. -/
theorem graph_uniformCauchy (ι : V →L[ℝ] W) (T : ℝ) (hT : 0 < T)
    (u : timeL2 V T) (g : timeL2 (V →L[ℝ] ℝ) T) (v : ℕ → timeH1 V T)
    (hv : Tendsto (fun n => (v n).toFunL2) atTop (𝓝 u))
    (hg : Tendsto (fun n => (massOnV V W ι).compLpL 2 (timeMeasure T) (v n).deriv)
      atTop (𝓝 g)) :
    UniformCauchySeqOn (fun n t => ι ((v n).toFun t)) atTop (Icc (0 : ℝ) T) := by
  let f := fun n => (v n).toFunL2
  let d := fun n => (massOnV V W ι).compLpL 2 (timeMeasure T) (v n).deriv
  have hf₁ : Tendsto (fun p : ℕ × ℕ => f p.1) atTop (𝓝 u) := by
    rw [← prod_atTop_atTop_eq]
    exact hv.comp tendsto_fst
  have hf₂ : Tendsto (fun p : ℕ × ℕ => f p.2) atTop (𝓝 u) := by
    rw [← prod_atTop_atTop_eq]
    exact hv.comp tendsto_snd
  have hd₁ : Tendsto (fun p : ℕ × ℕ => d p.1) atTop (𝓝 g) := by
    rw [← prod_atTop_atTop_eq]
    exact hg.comp tendsto_fst
  have hd₂ : Tendsto (fun p : ℕ × ℕ => d p.2) atTop (𝓝 g) := by
    rw [← prod_atTop_atTop_eq]
    exact hg.comp tendsto_snd
  have hlim : Tendsto (fun p : ℕ × ℕ =>
      (‖ι‖ ^ 2 / T) * ‖f p.1 - f p.2‖ ^ 2 +
        2 * ‖d p.1 - d p.2‖ * ‖f p.1 - f p.2‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using
      ((tendsto_const_nhds (x := ‖ι‖ ^ 2 / T)).mul ((hf₁.sub hf₂).norm.pow 2)).add
        (((tendsto_const_nhds (x := (2 : ℝ))).mul (hd₁.sub hd₂).norm).mul (hf₁.sub hf₂).norm)
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hε₂ : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self'.mp (hlim.eventually (gt_mem_nhds hε₂))
  refine ⟨N, fun m hm n hn t ht => ?_⟩
  rw [dist_eq_norm]
  apply norm_lt_of_sq_le W hε
    (difference_estimate_producer V W ι T hT (v m) (v n) t ht)
  simpa only [f, d, map_sub] using hN m hm n hn

/-- Completeness of W produces the continuous representative; the original L2 limit identifies
it almost everywhere. Full-support extension then gives both endpoint dual values. -/
theorem continuous_limit_producer : ContinuousLimitContract V W := by
  classical
  intro ι T hT u w hw v hv hg
  have hC := graph_uniformCauchy V W ι T hT u w.deriv v hv hg
  have hex (t : Icc (0 : ℝ) T) :
      ∃ y : W, Tendsto (fun n => ι ((v n).toFun t)) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (hC.cauchySeq t.property)
  let U : ℝ → W := fun t => if ht : t ∈ Icc (0 : ℝ) T then
      Classical.choose (hex ⟨t, ht⟩) else 0
  have hUlim : ∀ t ∈ Icc (0 : ℝ) T,
      Tendsto (fun n => ι ((v n).toFun t)) atTop (𝓝 (U t)) := by
    intro t ht
    simpa only [U, dite_eq_left ht] using Classical.choose_spec (hex ⟨t, ht⟩)
  have huni := hC.tendstoUniformlyOn_of_tendsto hUlim
  have hc : ContinuousOn U (Icc (0 : ℝ) T) := huni.continuousOn
    (Frequently.of_forall fun n => ι.continuous.comp_continuousOn (v n).continuousOn_toFun)
  obtain ⟨ns, hns, hseq⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have hreps : ∀ᵐ t ∂timeMeasure T, ∀ n : ℕ, (v n).toFunL2 t = (v n).toFun t := by
    rw [ae_all_iff]
    intro n
    exact coeFn_ofContinuousOn (v n).continuousOn_toFun
  have hae : U =ᵐ[timeMeasure T] (fun t => ι (u t)) := by
    filter_upwards [hreps, hseq, ae_restrict_mem measurableSet_Icc] with t hrep hst ht
    have hmiddle := (ι.continuous.tendsto (u t)).comp hst
    have hstrong := (hUlim t ht).comp hns.tendsto_atTop
    have hmiddle' : Tendsto (fun n => ι ((v (ns n)).toFun t)) atTop (𝓝 (ι (u t))) := by
      apply hmiddle.congr'
      exact Eventually.of_forall fun n => congrArg ι (hrep (ns n))
    exact tendsto_nhds_unique hstrong hmiddle'
  exact ⟨U, huni, hc, hae, mass_identity_everywhere V W ι T hT u w U hc hae hw⟩

end Pro.HilbertTriple
