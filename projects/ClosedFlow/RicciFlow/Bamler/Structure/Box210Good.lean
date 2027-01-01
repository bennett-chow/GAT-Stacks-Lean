/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210Tight

/-! # Smooth convergence on compacts of `R*` (`Box210IntrinsicGoodStatement`), over one child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a)
(l.5276–5302), with Bamler II, Theorem 9.21 (a), (f).

`box210IntrinsicGood_of_children` closes `Box210IntrinsicGoodStatement` over one child:

* `Box210GoodTransportStatement` (**Theorem 9.21 (a), (f) on a compact `G` of `R_s ∩ R*_s`,
  read through the maps `ψ_k` and the area formula**): along `σ ∘ ns`, `ns` chosen before `G`,
  for every `δ > 0`, for large `k` there are `ψ : 𝒳^∞_s → M_k` and a relative density `ρ`,
  continuous on `G`, with `|ρ - 1| ≤ δ` and `|f_k ∘ ψ - f| ≤ δ` on `G`, such that
  `ν_k(ψ(G)) = ∫_G ρ dν` and `∫_{ψ(G)} f_k dν_k = ∫_G (f_k ∘ ψ) ρ dν`.

Proved here: `f` is continuous on `G` (a uniform limit of the continuous `f_k ∘ ψ`), hence
bounded and measurable on `G`; `G_k = ψ(G)` is compact, hence measurable; the mass arithmetic
`ν_k(G_kᶜ) ≤ 1 - (1 - δ) ν(G) ≤ ν(Gᶜ) + δ`, where `ν(R_s) = 1` by the null hypothesis
(`R*_s ⊆ R_s` below a later time, `lemma923_chart_uniform_bounded`); and the integral estimate
`|∫_G (f_k ∘ ψ) ρ dν - ∫_G f dν| ≤ (δ (1 + δ) + M δ) ν(G)` (`abs_setIntegral_mul_sub_le`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal
universe u

namespace RicciFlow.Bamler.Structure

section Generic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {G : Set X}

/-- **The integral estimate of the transport.** If `|ρ - 1| ≤ δ`, `|g - f| ≤ δ` and `|f| ≤ M` on
`G`, then `|∫_G g ρ dμ - ∫_G f dμ| ≤ (δ (1 + δ) + M δ) μ(G)`. -/
theorem abs_setIntegral_mul_sub_le [IsFiniteMeasure μ] {f g ρ : X → ℝ} {M δ : ℝ}
    (hδ : 0 ≤ δ) (hf : AEStronglyMeasurable f (μ.restrict G))
    (hgρ : AEStronglyMeasurable (fun y => g y * ρ y) (μ.restrict G)) (hG : MeasurableSet G)
    (hfM : ∀ y ∈ G, |f y| ≤ M) (hρ : ∀ y ∈ G, |ρ y - 1| ≤ δ) (hg : ∀ y ∈ G, |g y - f y| ≤ δ) :
    |(∫ y in G, g y * ρ y ∂μ) - ∫ y in G, f y ∂μ| ≤ (δ * (1 + δ) + M * δ) * μ.real G := by
  have hpt : ∀ y ∈ G, ‖g y * ρ y - f y‖ ≤ δ * (1 + δ) + M * δ := by
    intro y hy
    have h1 := hρ y hy
    have h2 := hg y hy
    have h3 := hfM y hy
    have hρabs : |ρ y| ≤ 1 + δ := by
      have := abs_sub_abs_le_abs_sub (ρ y) 1
      rw [abs_one] at this
      linarith
    rw [Real.norm_eq_abs, show g y * ρ y - f y = (g y - f y) * ρ y + f y * (ρ y - 1) by ring]
    calc |(g y - f y) * ρ y + f y * (ρ y - 1)|
        ≤ |(g y - f y) * ρ y| + |f y * (ρ y - 1)| := abs_add_le _ _
      _ = |g y - f y| * |ρ y| + |f y| * |ρ y - 1| := by rw [abs_mul, abs_mul]
      _ ≤ δ * (1 + δ) + M * δ := by
          gcongr
          · exact (abs_nonneg _).trans h3
  have hfb : ∀ y ∈ G, ‖f y‖ ≤ M := fun y hy => by rw [Real.norm_eq_abs]; exact hfM y hy
  have hgb : ∀ y ∈ G, ‖g y * ρ y‖ ≤ M + (δ * (1 + δ) + M * δ) := by
    intro y hy
    have := norm_sub_norm_le (g y * ρ y) (f y)
    linarith [hpt y hy, hfb y hy]
  have hfi : IntegrableOn f G μ :=
    ⟨hf, .restrict_of_bounded M (measure_lt_top μ G)
      ((ae_restrict_iff' hG).2 (Eventually.of_forall hfb))⟩
  have hgi : IntegrableOn (fun y => g y * ρ y) G μ :=
    ⟨hgρ, .restrict_of_bounded _ (measure_lt_top μ G)
      ((ae_restrict_iff' hG).2 (Eventually.of_forall hgb))⟩
  rw [← integral_sub hgi hfi, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top μ G) hpt

end Generic

/-- **Child (transport on a compact of `R_s ∩ R*_s`)** (Bamler II, Theorem 9.21 (a), (f), with
the area formula; Bamler III, l.5293–5302). In the hypotheses of `Box210IntrinsicGoodStatement`
(without the null hypothesis), along `σ ∘ ns` with `ns` chosen before `G`: for every compact
`G ⊆ R_s ∩ R*_s`, `s = t'_∞ - τ`, and every `δ > 0`, for large `k` (whenever `t'_k - τ` is a row
time) there are `ψ : 𝒳^∞_s → 𝒳^k_{t'_k - τ}` and `ρ : 𝒳^∞_s → ℝ` such that `ψ`, `ρ` and
`f_{x'_k} ∘ ψ` are continuous on `G`, `|ρ - 1| ≤ δ` and `|f_{x'_k} ∘ ψ - f_{x'_∞}| ≤ δ` on `G`,
and `ν_k(ψ(G)) = ∫_G ρ dν`, `∫_{ψ(G)} f_{x'_k} dν_k = ∫_G (f_{x'_k} ∘ ψ) ρ dν` (`ν`, `ν_k` the
restricted measures `nashBaseMeasure`).

*Why true.* Theorem 9.21 in atlas form (`thm921_atlas_of_setting`) along a further subsequence
`σ ∘ ns` covers `R*` below `sup I^∞` by chart members; finitely many cover `G`, and on a compact
neighbourhood of `G` the stage maps glue to an injective `ψ_k` (Claim 9.21.1,
`TransitionsTendstoId`), read at the slice time `t'_k - τ → s` (the maps preserve time). Since
`x'_k → x'_∞` within `𝔉`, the conjugate heat kernels converge within `𝔉` and Theorem 9.21 (f)
(`ConjugateTendsto`) gives `K_k(x'_k; ψ_k(·)) → K_∞(x'_∞; ·)` locally uniformly on space-time,
hence uniformly on `G` at the times `t'_k - τ → s`; `K_∞ > 0` is continuous on `R_s`
(`Setting.regularPartHeatKernel_pos`, Theorem 9.12 (f)), so `f_k ∘ ψ_k → f` uniformly on `G`.
With `dν = K_∞ dg_s` and `dν_k = K_k dg_k` on the regular parts, the area formula gives the two
identities with `ρ = (K_k ∘ ψ_k) J_k / K_∞`, `J_k` the Jacobian of `ψ_k` from `g_s` to
`g_{k, t'_k - τ}`, and `J_k → 1` uniformly on `G` by the metric line of Theorem 9.21 (a)
(`MetricTendsto`) and the continuity of `g^∞` in time. -/
def Box210GoodTransportStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (t' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).times)
    (x' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.Slice (t' o)),
    L.C.PointConvergesWithin t' x' ∅ →
    ∀ (τ : ℝ) (hτ : 0 < τ) (hbase : (t' none : ℝ) - τ ∈ L.limit.times),
      ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∀ G : Set (L.flow.Slice ⟨_, hbase⟩), IsCompact G →
          G ⊆ regularSlice L.flow ⟨_, hbase⟩ →
          (∀ y ∈ G, (⟨⟨_, hbase⟩, y⟩ : L.flow.SpaceTime) ∈
            smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible') →
          ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ hk : 0 < τ ∧ ((t' (some (σ (ns k))) : ℝ) - τ ∈
              (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).times),
            ∃ (ψ : L.flow.Slice ⟨_, hbase⟩ →
                (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow.Slice ⟨_, hk.2⟩)
              (ρ : L.flow.Slice ⟨_, hbase⟩ → ℝ),
              ContinuousOn ψ G ∧ ContinuousOn ρ G ∧
              ContinuousOn (fun y => nashIntegrand
                (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow n
                ⟨t' (some (σ (ns k))), x' (some (σ (ns k)))⟩ τ hk (ψ y)) G ∧
              (∀ y ∈ G, |ρ y - 1| ≤ δ) ∧
              (∀ y ∈ G, |nashIntegrand
                  (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow n
                  ⟨t' (some (σ (ns k))), x' (some (σ (ns k)))⟩ τ hk (ψ y) -
                nashIntegrand L.flow n ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ y| ≤ δ) ∧
              nashBaseMeasure (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow
                  ⟨t' (some (σ (ns k))), x' (some (σ (ns k)))⟩ τ hk (ψ '' G) =
                ∫⁻ y in G, ENNReal.ofReal (ρ y)
                  ∂nashBaseMeasure L.flow ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ ∧
              (∫ y in ψ '' G, nashIntegrand
                    (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow n
                    ⟨t' (some (σ (ns k))), x' (some (σ (ns k)))⟩ τ hk y
                  ∂nashBaseMeasure (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow
                    ⟨t' (some (σ (ns k))), x' (some (σ (ns k)))⟩ τ hk) =
                ∫ y in G, nashIntegrand
                    (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow n
                    ⟨t' (some (σ (ns k))), x' (some (σ (ns k)))⟩ τ hk (ψ y) * ρ y
                  ∂nashBaseMeasure L.flow ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩

/-- **`Box210IntrinsicGoodStatement` over the transport child.** -/
theorem box210IntrinsicGood_of_children (htr : Box210GoodTransportStatement) :
    Box210IntrinsicGoodStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn t' x' hconv τ hτ hbase hnull σ hσ
  obtain ⟨ns, hns, hT⟩ := htr L hS hIn t' x' hconv τ hτ hbase σ hσ
  refine ⟨ns, hns, fun G hGc hGR hGs ε hε => ?_⟩
  set ν := nashBaseMeasure L.flow ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ with hν
  set f := nashIntegrand L.flow n ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ with hf
  have hT' := hT G hGc hGR hGs
  have hTt : Tendsto (fun k => ((t' (some k) : ℝ))) atTop (𝓝 (t' none : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have hev := eventually_sub_sq_mem_times hS (fun o => ⟨t' o, x' o⟩) hbase hTt hτ.le
  have hev' := (hσ.comp hns).tendsto_atTop.eventually hev
  -- `f` is a uniform limit on `G` of continuous functions
  have happrox : ∀ m : ℕ, ∃ g : L.flow.Slice ⟨_, hbase⟩ → ℝ, ContinuousOn g G ∧
      ∀ y ∈ G, |g y - f y| ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨k, hk1, hk2⟩ := ((hT' (1 / ((m : ℝ) + 1)) (by positivity)).and hev').exists
    obtain ⟨ψ, ρ, -, -, hc, -, hcl, -⟩ := hk1 ⟨hτ, hk2.1⟩
    exact ⟨_, hc, hcl⟩
  choose g hgc hgf using happrox
  have hfc : ContinuousOn f G := by
    refine TendstoUniformlyOn.continuousOn (F := g) (p := atTop) ?_
      (Frequently.of_forall hgc)
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hη
    filter_upwards [eventually_ge_atTop m₀] with m hm y hy
    rw [dist_comm, Real.dist_eq]
    have hm' : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
    calc |g m y - f y| ≤ 1 / ((m : ℝ) + 1) := hgf m y hy
      _ ≤ 1 / ((m₀ : ℝ) + 1) := by gcongr
      _ < η := hm₀
  -- the constants
  obtain ⟨M, hM⟩ := hGc.exists_bound_of_continuousOn hfc
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hfM : ∀ y ∈ G, |f y| ≤ M' := fun y hy => by
    rw [← Real.norm_eq_abs]
    exact (hM y hy).trans (le_max_left _ _)
  set δ := min 1 (ε / (2 + M')) with hδdef
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε' : δ * (2 + M') ≤ ε := by
    have := min_le_right 1 (ε / (2 + M'))
    rw [← hδdef, le_div_iff₀ (by positivity)] at this
    exact this
  have hδε : δ ≤ ε := by nlinarith
  -- the limit measure
  have hGm : MeasurableSet G := hGc.isClosed.measurableSet
  have := nashBaseMeasure_isFiniteMeasure L.flow ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩
  have hfm : AEStronglyMeasurable f (ν.restrict G) := hfc.aestronglyMeasurable hGm
  have hνuniv : ν univ = 1 := by
    set κ := L.flow.kernel ⟨_, hbase⟩ (t' none) (sub_le_self _ hτ.le) (x' none) with hκ
    have hsub : (regularSlice L.flow ⟨_, hbase⟩)ᶜ ⊆
        {y | (⟨⟨_, hbase⟩, y⟩ : L.flow.SpaceTime) ∉
          smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} := by
      intro y hy hys
      exact hy (lemma923_chart_uniform_bounded hS hS.ordConnected_times hIn
        hS.regularPartsCompatible' _ hys
        ⟨t' none, L.limit.subset (t' none).2, by simp; linarith⟩).1
    have h0 : κ (regularSlice L.flow ⟨_, hbase⟩)ᶜ = 0 := measure_mono_null hsub hnull
    have hle : κ univ ≤ κ (regularSlice L.flow ⟨_, hbase⟩) := by
      calc κ univ ≤ κ (regularSlice L.flow ⟨_, hbase⟩) + κ (regularSlice L.flow ⟨_, hbase⟩)ᶜ := by
            rw [← union_compl_self (regularSlice L.flow ⟨_, hbase⟩)]
            exact measure_union_le _ _
        _ = _ := by rw [h0, add_zero]
    have : IsProbabilityMeasure κ := (L.flow.markov _ _ _).isProbabilityMeasure (x' none)
    rw [hν, nashBaseMeasure, Measure.restrict_apply_univ]
    change κ (regularSlice L.flow ⟨_, hbase⟩) = 1
    exact le_antisymm prob_le_one (by rw [← measure_univ (μ := κ)]; exact hle)
  have hνr : ν.real G + ν.real Gᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hGm, measureReal_def, hνuniv, ENNReal.toReal_one]
  have hνG1 : ν.real G ≤ 1 := by linarith [measureReal_nonneg (μ := ν) (s := Gᶜ)]
  filter_upwards [hT' δ hδ0] with k hk hk'
  obtain ⟨ψ, ρ, hψc, hρc, hgc', hρ, hgf', hmass, hint⟩ := hk hk'
  have hGkm : MeasurableSet (ψ '' G) := (hGc.image_of_continuousOn hψc).isClosed.measurableSet
  refine ⟨ψ '' G, hGkm, ?_, ?_⟩
  · have := nashBaseMeasure_isFiniteMeasure
      (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow
      ⟨t' (some (σ (ns k))), x' (some (σ (ns k)))⟩ τ hk'
    set νk := nashBaseMeasure (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow
      ⟨t' (some (σ (ns k))), x' (some (σ (ns k)))⟩ τ hk' with hνk
    have hk1 : νk univ ≤ 1 := by
      rw [hνk, nashBaseMeasure, Measure.restrict_apply_univ]
      exact prob_le_one
    have hlow : ENNReal.ofReal (1 - δ) * ν G ≤ νk (ψ '' G) := by
      rw [hmass, ← setLIntegral_const]
      exact setLIntegral_mono' hGm fun y hy =>
        ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hρ y hy)).1])
    have hlowr : (1 - δ) * ν.real G ≤ νk.real (ψ '' G) := by
      have h := ENNReal.toReal_mono (measure_ne_top νk _) hlow
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h
    have hk1r : νk.real (ψ '' G) + νk.real (ψ '' G)ᶜ ≤ 1 := by
      rw [measureReal_add_measureReal_compl hGkm, measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
    have hreal : νk.real (ψ '' G)ᶜ ≤ ν.real Gᶜ + ε := by
      nlinarith [measureReal_nonneg (μ := ν) (s := G)]
    calc νk (ψ '' G)ᶜ = ENNReal.ofReal (νk.real (ψ '' G)ᶜ) :=
          (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (ν.real Gᶜ + ε) := ENNReal.ofReal_le_ofReal hreal
      _ = ν Gᶜ + ENNReal.ofReal ε := by
          rw [ENNReal.ofReal_add measureReal_nonneg hε.le, ofReal_measureReal (measure_ne_top _ _)]
  · rw [hint]
    have hgρm : AEStronglyMeasurable (fun y => nashIntegrand
        (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow n
        ⟨t' (some (σ (ns k))), x' (some (σ (ns k)))⟩ τ hk' (ψ y) * ρ y) (ν.restrict G) :=
      (hgc'.mul hρc).aestronglyMeasurable hGm
    have e := abs_setIntegral_mul_sub_le hδ0.le hfm hgρm hGm hfM hρ hgf'
    have hνG0 : 0 ≤ ν.real G := measureReal_nonneg
    have hc : δ * (1 + δ) + M' * δ ≤ ε := by nlinarith
    calc _ ≤ (δ * (1 + δ) + M' * δ) * ν.real G := e
      _ ≤ ε * 1 := by gcongr
      _ = ε := mul_one ε

end RicciFlow.Bamler.Structure
