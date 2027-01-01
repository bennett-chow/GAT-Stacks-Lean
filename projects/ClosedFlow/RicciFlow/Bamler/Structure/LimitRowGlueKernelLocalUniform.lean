/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueKernelLocal

/-! # Theorem 9.21(b), locally uniform, for two atlas members

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21(b)), in atlas form (`ConvergenceChart`).

* `ConvergenceChart.kernelPair_tendsto_of_tendsto`: along a subsequence `κ`, for chart points
  `p_j → p` of `Kα.lim` and `q_j → q` of `Kβ.lim` with `t(q) < t(p)`, the stage kernels at
  `(ψ^α_{κ j} p_j, ψ^β_{κ j} q_j)` converge to `K^∞(φ^α_∞ p; φ^β_∞ q)`. The stage points
  `ψ^α_{κ j} p_j` converge to `φ^α_∞ p` within the correspondence (field (c),
  `convergesIff_self`, with the convergent chart coordinates), and Theorem 9.21(e) of `Kβ`
  (`ConvergenceChart.heatKernel_tendsto`), locally uniform, is evaluated at the convergent
  points `(t(q_j), q_j)` (`TendstoLocallyUniformlyOn.tendsto_comp`, the limit being continuous by
  `contMDiffOn_regularPartHeatKernel`).
* `convergenceChartKernelPairUniform`: the child `ConvergenceChartKernelPairUniformStatement`.
  By contradiction there are stages `n_j → ∞` and pairs of chart points in the compact preimage of
  `L` (the chart maps are open embeddings) where the error is at least `ε`; after a further
  subsequence the chart points converge. The stage kernels converge to `K^∞` at the limit pair by
  the first result, and so do the limit kernels at the chart points, by the first result along a
  diagonal sequence of stages at which the pointwise convergence
  (`ConvergenceChart.heatKernelPairTendsto_all`) is within `1/(j+1)`.
* `limitRowGlueLocalKernel_of_stage`: `LimitRowGlueLocalKernelStatement` over the stage child
  `LimitRowStageKernelStatement` alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold Topology
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u v uE
namespace RicciFlow.Bamler.Structure

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Theorem 9.21(b) along convergent chart points.** See the module docstring. -/
theorem ConvergenceChart.kernelPair_tendsto_of_tendsto {H : ℝ≥0} (hS : Setting P C J H)
    (Kα Kβ : ConvergenceChart P C J) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    {pj : ℕ → Kα.lim.Carrier × Kα.lim.times} {qj : ℕ → Kβ.lim.Carrier × Kβ.lim.times}
    {p : Kα.lim.Carrier × Kα.lim.times} {q : Kβ.lim.Carrier × Kβ.lim.times}
    (hp : Tendsto pj atTop (𝓝 p)) (hq : Tendsto qj atTop (𝓝 q)) (hqp : (q.2 : ℝ) < p.2)
    (hs : ∀ j, ((pj j).2 : ℝ) ∈ (Kα.chart (κ j)).times)
    (ht : ∀ j, ((qj j).2 : ℝ) ∈ (Kβ.chart (κ j)).times) :
    Tendsto (fun j => (P (some (κ j))).flow.regularPartHeatKernel
        ((Kα.chart (κ j)).toSpaceTime (Kα.toCarrier (κ j) (pj j).1, ⟨(pj j).2, hs j⟩))
        ((Kβ.chart (κ j)).toSpaceTime (Kβ.toCarrier (κ j) (qj j).1, ⟨(qj j).2, ht j⟩)))
      atTop (𝓝 ((P none).flow.regularPartHeatKernel (Kα.lim.toSpaceTime p)
        (Kβ.lim.toSpaceTime q))) := by
  set xInf := Kα.lim.toSpaceTime p with hxInf
  let xs : ∀ j, ((fun o => P (o.map κ)) (some j)).flow.SpaceTime := fun j =>
    (Kα.chart (κ j)).toSpaceTime (Kα.toCarrier (κ j) (pj j).1, ⟨(pj j).2, hs j⟩)
  have hpc : Tendsto (fun j => ((pj j).1, ((pj j).2 : ℝ))) atTop (𝓝 (p.1, (p.2 : ℝ))) :=
    ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).tendsto p).comp hp
  have hx := ((Kα.comp hκ).convergesIff_self p.1 p.2 xs).mpr
    ⟨fun j => ((pj j).1, ((pj j).2 : ℝ)),
      Eventually.of_forall fun j => ⟨hs j, (pj j).2.2, rfl⟩, hpc⟩
  have hK := ((Kβ.comp hκ).heatKernel_tendsto (hS.comp_strictMono hκ) xInf xs J hx).1
  set S : Set (ℝ × Kβ.lim.Carrier) :=
    {z | z.1 ∈ interior Kβ.lim.times ∧ z.1 < (xInf.time : ℝ)} with hSdef
  have hSo : IsOpen S :=
    (isOpen_interior.preimage continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hq0 : ((q.2 : ℝ), q.1) ∈ S :=
    ⟨Kβ.mem_interior_times hS q.1 q.2.2 (Kα.lim.times_subset p.2.2) hqp, hqp⟩
  have hIl : ∀ t ∈ (P none).times, ∃ s ∈ (P none).times, s < t := by
    rw [(P none).subset.antisymm (hS.fullyDefined none)]
    exact hS.leftOpen none
  have hcont : ContinuousOn
      (SmoothConvergence.pullFun Kβ.lim id ((P none).flow.regularPartHeatKernel xInf)) S := by
    have h := (contMDiffOn_regularPartHeatKernel (hS.ordConnected_times none) hIl Kβ.lim
      xInf).continuousOn
    refine h.mono fun z hz => ⟨⟨Kβ.lim.mem_openTimes_of_mem_nhds
      (mem_interior_iff_mem_nhds.1 hz.1), hz.2⟩, trivial⟩
  have hqc : Tendsto (fun j => (((qj j).2 : ℝ), (qj j).1)) atTop (𝓝 ((q.2 : ℝ), q.1)) :=
    (((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst).tendsto q).comp hq
  have hg : Tendsto (fun j => (((qj j).2 : ℝ), (qj j).1)) atTop (𝓝[S] ((q.2 : ℝ), q.1)) :=
    tendsto_nhdsWithin_iff.2 ⟨hqc, hqc.eventually (hSo.mem_nhds hq0)⟩
  have hT := hK.tendsto_comp (hcont.continuousWithinAt hq0) hq0 hg
  refine (hT.mono_right (le_of_eq (congrArg 𝓝 ?_))).congr' (Eventually.of_forall fun j => ?_)
  · exact dite_eq_left q.2.2
  · exact dite_eq_left (ht j)

/-- **The child `ConvergenceChartKernelPairUniformStatement`** (Theorem 9.21(b), locally
uniform). See the module docstring. -/
theorem convergenceChartKernelPairUniform : ConvergenceChartKernelPairUniformStatement.{u, v} := by
  intro I P A C J H hS Kα Kβ L hL hLd ε hε
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin Kα.lim.dim))
    Kα.lim.Carrier
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin Kβ.lim.dim))
    Kβ.lim.Carrier
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  simp only [not_forall, not_lt] at hcon
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hcon
  choose z hz p q hpz hqz hsn htn hbad using hφP
  have hiα : IsInducing Kα.lim.toSpaceTime := Kα.lim.isOpenEmbedding.isInducing
  have hiβ : IsInducing Kβ.lim.toSpaceTime := Kβ.lim.isOpenEmbedding.isInducing
  have hf : IsInducing (Prod.map Kα.lim.toSpaceTime Kβ.lim.toSpaceTime) := hiα.prodMap hiβ
  have hLc : IsCompact (Prod.map Kα.lim.toSpaceTime Kβ.lim.toSpaceTime ⁻¹' L) :=
    hf.isCompact_preimage' hL fun w hw => ⟨((hLd w hw).1.choose, (hLd w hw).2.1.choose),
      Prod.ext (hLd w hw).1.choose_spec (hLd w hw).2.1.choose_spec⟩
  have hmem : ∀ j, (p j, q j) ∈ Prod.map Kα.lim.toSpaceTime Kβ.lim.toSpaceTime ⁻¹' L := by
    intro j
    change (Kα.lim.toSpaceTime (p j), Kβ.lim.toSpaceTime (q j)) ∈ L
    rw [hpz j, hqz j]
    exact hz j
  obtain ⟨w, hw, ψ, hψ, hconv⟩ := hLc.tendsto_subseq hmem
  have hwt : (w.2.2 : ℝ) < w.1.2 := (hLd _ hw).2.2
  have hlt : ∀ j, ((q j).2 : ℝ) < (p j).2 := fun j => (hLd _ (hmem j)).2.2
  have hP' : Tendsto (fun k => p (ψ k)) atTop (𝓝 w.1) :=
    (continuous_fst.tendsto _).comp hconv
  have hQ' : Tendsto (fun k => q (ψ k)) atTop (𝓝 w.2) :=
    (continuous_snd.tendsto _).comp hconv
  -- the stage kernels along the bad stages
  have ha := ConvergenceChart.kernelPair_tendsto_of_tendsto hS Kα Kβ (hφ.comp hψ) hP' hQ' hwt
    (fun k => hsn (ψ k)) (fun k => htn (ψ k))
  -- the limit kernels, through a diagonal sequence of stages
  have hpt := ConvergenceChart.heatKernelPairTendsto_all hS Kα Kβ
  have hN : ∀ k, ∃ N, ∀ n ≥ N, (Kα.lim.times ⊆ (Kα.chart n).times ∧
      Kβ.lim.times ⊆ (Kβ.chart n).times) ∧
      ∀ (hsn : ((p (ψ k)).2 : ℝ) ∈ (Kα.chart n).times)
        (htn : ((q (ψ k)).2 : ℝ) ∈ (Kβ.chart n).times),
        |(P (some n)).flow.regularPartHeatKernel
            ((Kα.chart n).toSpaceTime (Kα.toCarrier n (p (ψ k)).1, ⟨(p (ψ k)).2, hsn⟩))
            ((Kβ.chart n).toSpaceTime (Kβ.toCarrier n (q (ψ k)).1, ⟨(q (ψ k)).2, htn⟩)) -
          (P none).flow.regularPartHeatKernel (Kα.lim.toSpaceTime (p (ψ k)))
            (Kβ.lim.toSpaceTime (q (ψ k)))| < 1 / ((k : ℝ) + 1) := fun k =>
    eventually_atTop.1 (((Kα.eventually_embedding.and Kβ.eventually_embedding).and
      (hpt (p (ψ k)).1 (q (ψ k)).1 _ _ (p (ψ k)).2.2 (q (ψ k)).2.2 (hlt (ψ k))
        (1 / ((k : ℝ) + 1)) (by positivity))).mono fun _ hn => ⟨⟨hn.1.1.1, hn.1.2.1⟩, hn.2⟩)
  choose N hN using hN
  set m : ℕ → ℕ := fun k => k + ∑ i ∈ Finset.range (k + 1), N i with hmdef
  have hm : StrictMono m := strictMono_nat_of_lt_succ fun k => by
    simp only [hmdef, Finset.sum_range_succ _ (k + 1)]
    omega
  have hmN : ∀ k, N k ≤ m k := fun k => by
    have := Finset.single_le_sum (f := N) (fun i _ => Nat.zero_le _) (Finset.self_mem_range_succ k)
    simp only [hmdef]
    omega
  have hsm : ∀ k, ((p (ψ k)).2 : ℝ) ∈ (Kα.chart (m k)).times := fun k =>
    (hN k (m k) (hmN k)).1.1 (p (ψ k)).2.2
  have htm : ∀ k, ((q (ψ k)).2 : ℝ) ∈ (Kβ.chart (m k)).times := fun k =>
    (hN k (m k) (hmN k)).1.2 (q (ψ k)).2.2
  have hc := ConvergenceChart.kernelPair_tendsto_of_tendsto hS Kα Kβ hm hP' hQ' hwt hsm htm
  have hd := squeeze_zero_norm' (Eventually.of_forall fun k => by
      rw [Real.norm_eq_abs]
      exact ((hN k (m k) (hmN k)).2 (hsm k) (htm k)).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hb : Tendsto (fun k => (P none).flow.regularPartHeatKernel (Kα.lim.toSpaceTime (p (ψ k)))
      (Kβ.lim.toSpaceTime (q (ψ k)))) atTop
      (𝓝 ((P none).flow.regularPartHeatKernel (Kα.lim.toSpaceTime w.1)
        (Kβ.lim.toSpaceTime w.2) - 0)) :=
    (hc.sub hd).congr fun k => sub_sub_cancel _ _
  rw [sub_zero] at hb
  have hdiff := ha.sub hb
  rw [sub_self] at hdiff
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 hdiff ε hε).exists
  rw [Real.dist_eq, sub_zero] at hk
  have h := hbad (ψ k)
  rw [← hpz (ψ k), ← hqz (ψ k)] at h
  exact absurd hk (not_lt.2 h)

/-- **The two-point kernel child of the local atlas over the stage child alone**:
`limitRowGlueLocalKernel_of_children` with `convergenceChartKernelPairUniform`. -/
theorem limitRowGlueLocalKernel_of_stage {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hB : LimitRowStageKernelStatement.{u} E) : LimitRowGlueLocalKernelStatement.{u} E :=
  limitRowGlueLocalKernel_of_children convergenceChartKernelPairUniform.{u, u} hB

end RicciFlow.Bamler.Structure
