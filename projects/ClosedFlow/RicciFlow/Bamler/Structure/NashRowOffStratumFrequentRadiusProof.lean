/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowOffStratumRadiusProof
import RicciFlow.Bamler.Structure.ContinuousOriginalNeighborhoodSplittingRegularity

/-! # Child (ii) `NashRowOffStratumFrequentRadiusStatement'` over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_cover_sublevel_tdrrm`,
l.4939–4943 (Assumption 15.6 `Aspt_working_ass` at the off-stratum row points), with
`Lem_conv_P_star` (l.4476) for the uniform P-star containment.

* `NashRowUniformPStarContainmentStatement E` (**child (a)**, `Lem_conv_P_star` on the piece):
  for row sequences converging within `W` to points of `P*(x₀; A, Tm, 0)`, the row points lie
  eventually in one P-star neighborhood `P*(p_k; A', top_k − s, 0)` of the poles, `A', s` and a
  past margin `θ` uniform on the piece.
* `NativeNeighborhoodCurvatureScaleStatement E` (**child (b)**): the model-`E` copy of
  `CanonicalSplittingRegularity.exists_continuous_original_neighborhood_curvature_scale` over
  `NativeSplittingRegularity E Δ`, with one scale for all waiting times `Tm ≤ Tmax`.
* `nashRowOffStratumFrequentRadius'_of_children` (**proved**): off the row stratum there is a
  scale `r_k ∈ (σ, ε)` with a selfsimilar splitting alternative; child (a) places the row point,
  child (b) gives `r_Rm ≥ δ r_k ≥ δ σ`; `c = δ`, `ε̄ = min(δ, θ/2)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open scoped Topology Manifold ContDiff ENNReal NNReal

universe u uE
namespace RicciFlow.Bamler.Structure

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **Child (a): uniform P-star containment of the row points** (`Lem_conv_P_star`, l.4476, on
the piece `P*(x₀; A, Tm, 0)`). There are `A'`, a time `s` and a margin `θ > 0` such that for
every row sequence `X` converging within `W` to a point of `P*(x₀; A, Tm, 0)`, eventually
`s − θ²` is a row time, `s ≤ top_k`, and the row point lies in `P*(p_k; A', top_k − s, 0)` of the
row flow.

*Why true.* Take `t₁ = t(x₀) − Tm`, `s = t₁ − η²/2`, `θ = η/2`. Eventually
`[t₁ − η², t(x₀)]` consists of row times (`Setting.converges`, `ambient_subset`), so
`s − θ² ∈ D_k` and `s < t(x₀) ≤ top_k`; `t(X_k) → t(X_∞) ≥ t₁ > s`. For the transport
distance, `wassersteinOnePrimal_conjugate_kernel_eq` turns `d_{W₁}(ν_{p_k; s}, ν_{x_k; s})` into
`d_{W₁}(μ^k_s, ν_{X_k; s})`, and the proof of
`exists_eventually_wassersteinOnePrimal_conjugate_kernel_lt` (window `(s, t₁ − η²/4)`) bounds it
eventually by `1 +` the limit distance at a comparison time `c ≤ t₂ = t₁ − η²/4`. By the
triangle inequality and the two monotonicities (`conjugate_kernel_wassersteinOnePrimal_mono`,
`wassersteinOnePrimal_kernel_mono_of_terminal_times`) that limit distance is at most
`d_{W₁}(μ_{t₂}, ν_{x₀; t₂}) + A`, independent of `X`; so `A' = that + A + 1`. If
`d_{W₁}(μ_{t₂}, ν_{x₀; t₂}) = ∞` no such `X` exists (for one, the same comparison makes it
finite), and the statement is vacuous. -/
def NashRowUniformPStarContainmentStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ),
    Setting P C W (bamlerHn (Module.finrank ℝ E)) →
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ x₀ : (P none).flow.SpaceTime,
    ∀ (Ar Tm : ℝ≥0) (hbase : (x₀.time : ℝ) - Tm ∈ (P none).times) (η : ℝ), 0 < η →
    (x₀.time : ℝ) - Tm - η ^ 2 ∈ (P none).times →
    ∃ (A' : ℝ≥0) (s θ : ℝ), 0 < θ ∧
      ∀ X : ∀ o, (P o).flow.SpaceTime,
        X none ∈ (P none).flow.parabolicNeighborhood x₀ Ar Tm 0 hbase →
        C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W →
        ∀ᶠ k in atTop, s - θ ^ 2 ∈ (ρ k).D ∧ s ≤ (ρ k).top ∧
          ∀ hb : (ρ k).top - ((((ρ k).top - s).toNNReal : ℝ≥0) : ℝ) ∈ (ρ k).D,
            (⟨⟨(X (some k)).time,
                (ρ k).ambient_subset ((P (some k)).subset (X (some k)).time.2)⟩,
              (ρ k).point (X (some k))⟩ :
              (metricFlowOfRicciFlowOn (ρ k).ordConnected (ρ k).isRicciFlowOn
                (ρ k).isKernel).SpaceTime) ∈
            (metricFlowOfRicciFlowOn (ρ k).ordConnected (ρ k).isRicciFlowOn
              (ρ k).isKernel).parabolicNeighborhood ⟨⟨(ρ k).top, (ρ k).isGreatest.1⟩, (ρ k).pole⟩
              A' ((ρ k).top - s).toNNReal 0 hb

/-- **Child (b): the original-neighborhood curvature scale in the model `E`**, uniform in the
waiting time `Tm ≤ Tmax`. `CanonicalSplittingRegularity.exists_continuous_original_neighborhood_
curvature_scale` with `NativeSplittingRegularity E Δ` in place of `CanonicalSplittingRegularity
n Δ` and charts in `E`.

*Why true.* Copy the template proof. Its only use of the assumption is
`exists_continuous_curvature_scale`, whose proof (tolerance monotonicity, the static conversion
`IsScaleNormalizedAlmostStatic → IsAlmostStatic`, window monotonicity) uses the assumption as a
black box and runs verbatim over `NativeSplittingRegularity E Δ`. The Nash floor
`pointedNashEntropy_ge_of_mem_kernelParabolicNeighborhood` is stated for any model `E`. Take
`Y_loc = parabolicNeighborhoodNashLowerBudget (dim E) Y τ₀ A Tmax 0 η`; the budget is
nondecreasing in `Tm` (the `log` factor and `nashTransportLowerBudget` are monotone in the
waiting time, as in `waitingTransportNashBudget_mono`), so `-Y_loc` is a floor for every
`Tm ≤ Tmax` (alternatively: continuity of the template's scale on the compact `[0, Tmax]`). -/
def NativeNeighborhoodCurvatureScaleStatement : Prop :=
  ∀ Δ : ℕ, NativeSplittingRegularity.{u} E Δ →
  ∀ (Y τ₀ : ℝ), 0 < τ₀ → ∀ (A Tmax : ℝ≥0) (η : ℝ), 0 < η →
  ∃ δ : ℝ, δ ∈ Ioo (0 : ℝ) 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M]
      (J : RealTimeInterval) (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) J)
      (hi : OrdConnected J.carrier), interior J.carrier ⊆ J.regular →
      ∀ (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
        (K : KernelFunction M) (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
        (a T : ℝ) (hT : IsGreatest J.carrier T), a ∈ J.carrier →
      ∀ (p : M) (Tm : ℝ≥0), Tm ≤ Tmax → a ≤ T - τ₀ → a ≤ T - (Tm : ℝ) - η ^ 2 →
      -Y ≤ pointedNashEntropy S.base.metric K (T - τ₀) T p →
      ∀ hbase : T - (Tm : ℝ) ∈ J.carrier,
      ∀ z ∈ (metricFlowOfRicciFlowOn hi hf hK).parabolicNeighborhood ⟨⟨T, hT.1⟩, p⟩ A Tm 0 hbase,
      ∀ (ε r : ℝ), ε ∈ Ioc (0 : ℝ) δ → r ∈ Ioc (0 : ℝ) (η / 2) →
        Icc (splittingStart z.time ε r) z.time ⊆ J.carrier →
        (IsStronglySplit S.base.metric K z.time ε r z.point
            ((Module.finrank ℝ E : ℤ) + 3 - Δ) ∨
          (IsScaleNormalizedAlmostStatic S K z.time ε r z.point ∧
            IsStronglySplit S.base.metric K z.time ε r z.point
              ((Module.finrank ℝ E : ℤ) + 1 - Δ))) →
        ENNReal.ofReal (δ * r) ≤ curvatureRadius S z.point z.time

variable {E}

/-- **Child (ii) over (a) and (b)** (l.4939–4943). -/
theorem nashRowOffStratumFrequentRadius'_of_children
    (hcont : NashRowUniformPStarContainmentStatement.{u} E)
    (hscale : NativeNeighborhoodCurvatureScaleStatement.{u} E) :
    NashRowOffStratumFrequentRadiusStatement'.{u} E := by
  intro Δ hnat _h3 hΔ I P A C W hS _hIn τ₀ Y₀ hτ₀ ρ hTop x₀ _hb Ar Tm hbase η hη hmargin
  obtain ⟨A', s, θ, hθ, hP⟩ := hcont P C W hS τ₀ Y₀ hτ₀ ρ hTop x₀ Ar Tm hbase η hη hmargin
  obtain ⟨T, hT⟩ := hTop
  obtain ⟨δ, hδ, hreg⟩ := hscale Δ hnat Y₀ τ₀ hτ₀ A' (T - s).toNNReal θ hθ
  refine ⟨⟨δ, hδ.1.le⟩, hδ.1, hδ.2.le, min δ (θ / 2), lt_min hδ.1 (half_pos hθ), ?_⟩
  intro ε hε hεb σ hσ X hX _hXt hXc hfreq
  apply (hfreq.and_eventually (hP X hX hXc)).mono
  rintro k ⟨hns, hsθ, hstop, hmem⟩
  have htkD : ((X (some k)).time : ℝ) ∈ (ρ k).D :=
    (ρ k).ambient_subset ((P (some k)).subset (X (some k)).time.2)
  have hTm : (ρ k).top - ((((ρ k).top - s).toNNReal : ℝ≥0) : ℝ) = s := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hstop)]
    ring
  have hsD : (ρ k).top - ((((ρ k).top - s).toNNReal : ℝ≥0) : ℝ) ∈ (ρ k).D := by
    rw [hTm]
    exact (ρ k).ordConnected.out hsθ (ρ k).isGreatest.1
      ⟨by nlinarith only [sq_nonneg θ], hstop⟩
  have haD : min ((ρ k).top - τ₀) (s - θ ^ 2) ∈ (ρ k).D := by
    rcases min_choice ((ρ k).top - τ₀) (s - θ ^ 2) with h | h <;> rw [h]
    · exact (ρ k).noncollapsed_mem
    · exact hsθ
  have hk1 : ((Module.finrank ℝ E + 2 - Δ : ℕ) : ℤ) + 1 =
      (Module.finrank ℝ E : ℤ) + 3 - Δ := by omega
  have hkm : ((Module.finrank ℝ E + 2 - Δ : ℕ) : ℤ) - 1 =
      (Module.finrank ℝ E : ℤ) + 1 - Δ := by omega
  have key : ∀ r : ℝ, (σ : ℝ) < r → r < ε →
      Icc (splittingStart ((X (some k)).time : ℝ) ε r) ((X (some k)).time : ℝ) ⊆ (ρ k).D →
      (IsStronglySplit (ρ k).toNashSupportRow.solution.base.metric (ρ k).kernel
          (X (some k)).time ε r ((ρ k).point (X (some k)))
          ((Module.finrank ℝ E : ℤ) + 3 - Δ) ∨
        (IsScaleNormalizedAlmostStatic (ρ k).toNashSupportRow.solution (ρ k).kernel
            (X (some k)).time ε r ((ρ k).point (X (some k))) ∧
          IsStronglySplit (ρ k).toNashSupportRow.solution.base.metric (ρ k).kernel
            (X (some k)).time ε r ((ρ k).point (X (some k)))
            ((Module.finrank ℝ E : ℤ) + 1 - Δ))) →
      ENNReal.ofReal (((⟨δ, hδ.1.le⟩ : ℝ≥0) : ℝ) * σ) ≤ (ρ k).radius (X (some k)) := by
    intro r hσr hrε hwin hcases
    have hcurv := hreg (ρ k).toNashSupportRow.M (ρ k).toNashSupportRow.timeInterval
      (ρ k).toNashSupportRow.solution (ρ k).ordConnected (fun _ h => h) (ρ k).isRicciFlowOn
      (ρ k).kernel (ρ k).isKernel (min ((ρ k).top - τ₀) (s - θ ^ 2)) (ρ k).top
      (ρ k).isGreatest haD (ρ k).pole ((ρ k).top - s).toNNReal
      (Real.toNNReal_le_toNNReal (by linarith [hT k])) (min_le_left _ _)
      (by linarith [min_le_right ((ρ k).top - τ₀) (s - θ ^ 2)])
      (ρ k).noncollapsed hsD ⟨⟨_, htkD⟩, (ρ k).point (X (some k))⟩ (hmem hsD) ε r
      ⟨hε, hεb.trans (min_le_left _ _)⟩
      ⟨hσ.1.trans hσr, (hrε.le.trans hεb).trans (min_le_right _ _)⟩ hwin hcases
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hσr.le hδ.1.le)).trans hcurv
  by_contra hlt
  refine hns ⟨htkD, fun r hσr hrε => ⟨fun h => hlt (key r hσr
    ((ENNReal.ofReal_lt_ofReal_iff hε).mp hrε) h.1.time_domain
    (Or.inl (by rw [← hk1]; exact h.2))), fun h => hlt (key r hσr
    ((ENNReal.ofReal_lt_ofReal_iff hε).mp hrε) h.1.time_domain
    (Or.inr ⟨h.2.1, by rw [← hkm]; exact h.2.2⟩))⟩⟩

end RicciFlow.Bamler.Structure
