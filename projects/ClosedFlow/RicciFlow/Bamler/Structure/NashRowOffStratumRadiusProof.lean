/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowRadiusSublevelCoverUpperSplit
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularity

/-! # Child U2 (`NashRowOffStratumRadiusStatement'`) over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_cover_sublevel_tdrrm`,
l.4939–4943 (Assumption 15.6 `Aspt_working_ass` at the off-stratum points, with the Nash floor of
Prop 15.12).

* `NativeSplittingRegularity E Δ`: `CanonicalSplittingRegularity (dim E) Δ` read in the model
  `E` instead of `ℝⁿ` (same quantifiers, same alternatives, same tolerance).
* `SplittingRegularityModelTransportStatement E` (**child (i)**, model change).
* `NashRowOffStratumFrequentRadiusStatement' E` (**child (ii)**, the adapted selected-radius
  argument): along a row sequence converging to an off-stratum point within `W`, with the row
  points frequently outside the row strata, the row radii are frequently `≥ c σ`.
* `nashRowOffStratumRadius'_of_children` (**proved**): `not_mem_eventualPointLimit_iff` gives
  the sequence; child (ii) the frequent bound; `le_limsup_of_frequently_le` the `limsup`.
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

/-- **The splitting regularity assumption in the model `E`** (`Aspt_working_ass`, l.4581–4593):
`CanonicalSplittingRegularity (dim E) Δ` with the charts valued in `E` instead of
`EuclideanSpace ℝ (Fin n)`; quantifiers, both alternatives and the tolerance are unchanged. -/
def NativeSplittingRegularity (Δ : ℕ) : Prop :=
  ∀ Y : ℝ, ∃ ε : ℝ, ε ∈ Ioo (0 : ℝ) 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] [CompactSpace M]
      (D : RealTimeInterval) (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D),
      OrdConnected D.carrier → interior D.carrier ⊆ D.regular →
      RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
      ∀ K : KernelFunction M, IsEvolvingHeatKernelOn S.base.metric D.carrier K →
      ∀ (p : M) (T r : ℝ), 0 < r →
        Icc (splittingStart T ε r) T ⊆ D.carrier →
        -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
        (IsStronglySplit S.base.metric K T ε r p ((Module.finrank ℝ E : ℤ) + 3 - Δ) ∨
          (IsAlmostStatic S K T ε r p ∧
            IsStronglySplit S.base.metric K T ε r p ((Module.finrank ℝ E : ℤ) + 1 - Δ))) →
        ENNReal.ofReal (ε * r) ≤ curvatureRadius S p T

/-- **Child (i): the model change `ℝⁿ ⇝ E`** for the splitting regularity assumption.

*Why true.* Fix a linear isometry `e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`, `n = dim E`
(`LinearIsometryEquiv` from `finrank_euclideanSpace_fin`). For `M` charted on `E`, compose the
charts with `e` (`RicciFlow.Geometry.ModelChange.ModelChanged`); the metric, Levi-Civita
curvature (`curvatureNorm_modelChanged`), Ricci flow (`isRicciFlowOn_modelChanged`), heat kernel
(`isEvolvingHeatKernelOn_modelChanged`), Nash entropy (`pointedNashEntropy_modelChanged`), the
curvature radius (`curvatureRadius_modelChanged`), and the splitting maps / staticity (built from
gradients, Hessians, Laplacians, volumes and kernels, all chart-independent) are unchanged. Apply
`CanonicalSplittingRegularity n Δ` at the same `Y` and keep its `ε`. Same shape as
`CodimTwoModelTransportStatement`. -/
def SplittingRegularityModelTransportStatement : Prop :=
  ∀ Δ : ℕ, CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) Δ →
    NativeSplittingRegularity.{u} E Δ

variable [NeZero (Module.finrank ℝ E)]

/-- **Child (ii): the off-stratum frequent radius bound** (l.4939–4943), read along one row
sequence: under the model-`E` assumption at `3 ≤ Δ ≤ n + 2`, for `x₀` before a later limit time,
`A, Tm` and a margin `η`, there are `c ∈ (0, 1]` and `ε̄ > 0` such that for `ε ∈ (0, ε̄]`,
`σ ∈ (0, ε)` and every row sequence `X` converging within `C` (time-wise on `W`) to a point of
`P*(x₀; A, Tm, 0)` before `t(x₀)`, with the row points frequently outside the row strata
`𝒮̃^{ε, n+2−Δ}_{σ, ε}`, the row radii are frequently `≥ c σ`.

*Why true.* Frequently there is `r_k ∈ (σ, ε)` with `X_k` `(ε, r_k)`-selfsimilar and strongly
`(n+3−Δ, ε, r_k)`-split, or selfsimilar, scale-normalized static and strongly `(n+1−Δ)`-split.
Selfsimilarity puts `[t_k − ε⁻¹ r_k², t_k]` in the row domain. The Nash floor
`−Y ≤ 𝒩_{X_k}(r_k²)` holds with `Y` uniform for limit points of the piece (Prop 15.12 /
`Lem_conv_P_star`, the piece form of `nashSupportRowUniformNashFloor`: `W₁`-distance to the poles
bounded through `x₀`, pole times `≤ T`, margin `η` for `r_k² ≤ ε̄² ≤ η²/4`). With `ε_Y` from the
assumption at `Y` and `ε̄` small against `ε_Y` (tolerance monotonicity and the static conversion
of `exists_continuous_original_neighborhood_curvature_scale`), the assumption gives
`r_Rm(X_k) ≥ ε_Y r_k ≥ ε_Y σ`; `c = ε_Y`. Template:
`CanonicalSplittingRegularity.exists_continuous_selectedRadius_stratum_scale`.

*Route for the filler.* The Nash floor and the static conversion are already packaged in
`CanonicalSplittingRegularity.exists_continuous_original_neighborhood_curvature_scale` (pole bound
`𝒩_{p}(τ₀) ≥ −Y₀` at the top, row point in the original `P*(p; A', Tm', 0)` of
`metricFlowOfRicciFlowOn`, `ε ≤ δ`, `r ≤ η'/2`, window from selfsimilarity). Its proof uses the
assumption as a black box, so a copy in the model `E` runs over `NativeSplittingRegularity`;
alternatively transport the rows to `ModelChanged E M` as `thm1560SlabSublevelCover_of_windowConv`
does (`curvatureRadius_modelChanged`, `pointedNashEntropy_modelChanged`; splitting/static transport
is not yet in the library). What remains is eventual membership of the row points in one
`P*(p_k; A', top_k − s, 0)` with `A', s` uniform on the piece (`Lem_conv_P_star`, as in the proof
of `nashSupportRowUniformNashFloor`, with `x₀` in place of `X none`). -/
def NashRowOffStratumFrequentRadiusStatement' : Prop :=
  ∀ Δ : ℕ, NativeSplittingRegularity.{u} E Δ → 3 ≤ Δ → Δ ≤ Module.finrank ℝ E + 2 →
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ),
    Setting P C W (bamlerHn (Module.finrank ℝ E)) → (∀ o, (P o).times.Nontrivial) →
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ x₀ : (P none).flow.SpaceTime, (∃ b ∈ (P none).times, (x₀.time : ℝ) < b) →
    ∀ (Ar Tm : ℝ≥0) (hbase : (x₀.time : ℝ) - Tm ∈ (P none).times) (η : ℝ), 0 < η →
    (x₀.time : ℝ) - Tm - η ^ 2 ∈ (P none).times →
    ∃ c : ℝ≥0, 0 < c ∧ c ≤ 1 ∧ ∃ εb : ℝ, 0 < εb ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ εb → ∀ σ : ℝ≥0, (σ : ℝ) ∈ Ioo (0 : ℝ) ε →
      ∀ X : ∀ o, (P o).flow.SpaceTime,
        X none ∈ (P none).flow.parabolicNeighborhood x₀ Ar Tm 0 hbase →
        ((X none).time : ℝ) < x₀.time →
        C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W →
        (∃ᶠ k in atTop, ((ρ k).point (X (some k)), ((X (some k)).time : ℝ)) ∉
          scaleNormalizedStrongQuantitativeStratum (ρ k).toNashSupportRow.solution (ρ k).kernel
            ε (Module.finrank ℝ E + 2 - Δ) σ (ENNReal.ofReal ε)) →
        ∃ᶠ k in atTop, ENNReal.ofReal ((c : ℝ) * σ) ≤ (ρ k).radius (X (some k))

variable {E}

/-- **Child U2 over (i) and (ii)** (l.4939–4943). -/
theorem nashRowOffStratumRadius'_of_children
    (hmodel : SplittingRegularityModelTransportStatement.{u} E)
    (hfreq : NashRowOffStratumFrequentRadiusStatement'.{u} E) :
    NashRowOffStratumRadiusStatement'.{u} E := by
  intro Δ hcsr h3 hΔ I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop x₀ hb Ar Tm hbase η hη hmargin
  obtain ⟨c, hc0, hc1, εb, hεb, H⟩ := hfreq Δ (hmodel Δ hcsr) h3 hΔ P C W hS hIn τ₀ Y₀ hτ₀ ρ
    hTop x₀ hb Ar Tm hbase η hη hmargin
  refine ⟨c, hc0, hc1, εb, hεb, fun ε hε hεε σ hσ z hz hzt hns => ?_⟩
  obtain ⟨Xf, hX0, hXc, hXf⟩ := (C.not_mem_eventualPointLimit_iff _ z).mp hns
  subst hX0
  have he : extend (Xf none) (fun k => Xf (some k)) = Xf := by
    funext o
    cases o <;> rfl
  refine ⟨fun k => Xf (some k), ?_, ?_⟩
  · rw [he]
    exact hXc
  · exact le_limsup_of_frequently_le (H ε hε hεε σ hσ Xf hz hzt hXc hXf) (by isBoundedDefault)

end RicciFlow.Bamler.Structure
