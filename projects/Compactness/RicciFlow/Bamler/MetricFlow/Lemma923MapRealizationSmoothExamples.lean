/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationConstruct
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationExamples
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding

/-!
# Examples for the chart realization of Lemma 9.23

Consumers of `Lemma923MapRealizationSmooth` (Bamler, *Compactness theory of the space of super
Ricci flows*, Inventiones 2023, proof of Lemma 9.23).

- `pointRealization_isSmooth`: the realization `pointRealization` of the constant one-point
  sequence (`Lemma923MapRealizationExamples`) is smooth (`Realization.IsSmooth` is satisfiable);
  its maps into the charts are `pointToChart` (`isLocalDiffeomorph_pointToChart`,
  `inner_pointToChart`).
- `IsChartRealization.shrink_restrict` (library, `Lemma923MapRealizationConstruct`) on a chart
  realization; `ChartFlowLimit.toChart_center` for chart data (the centre goes to `yk (L.sub k)`);
  `IsChartRealization.chart_heq_and_toCarrier_heq`. The composition lemmas and the transport along
  the link (`IsChartRealization.transport_chartTriple`) were promoted from this file to the
  library (R-AIR11 A1). The measurable slice maps were already in the library since IC-90
  (`Realization.measurableEmbedding_slice_of_isSmooth`, `Lemma923MapStageDensity`); this file's
  primed copy was removed (R-AIR14 A6).
-/

open Set MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf borelSpace_borelOf)
open scoped Manifold ContDiff NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

/-- `ℝ⁰`, the model of the `0`-dimensional example. -/
local notation "ℝ⁰" => EuclideanSpace ℝ (Fin 0)

/-! ### `pointRealization` is smooth -/

/-- `ℝ⁰` is a point. -/
private theorem subsingleton_zero : Subsingleton ℝ⁰ :=
  RicciFlow.Geometry.subsingleton_euclideanSpace_of_eq_zero rfl

attribute [local instance] subsingleton_zero

/-- The map of the limit domain of `pointLimit` into the chart `onePointChart` (the maps
`toCarrier k` of `pointRealization`). -/
def pointToChart : pointLimit.domain → onePointChart.Carrier :=
  fun _ => (0 : ℝ⁰)

/-- The map `pointToChart` is a local diffeomorphism: it is the inclusion of the limit domain
`⊤ ⊆ ℝ⁰`. -/
theorem isLocalDiffeomorph_pointToChart :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ⁰) (𝓡 onePointChart.dim) ∞ pointToChart := by
  have hval : pointToChart = (Subtype.val : pointLimit.domain → ℝ⁰) :=
    funext fun _ => Subsingleton.elim (α := ℝ⁰) _ _
  have h := isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℝ⁰)) (⊤ : TopologicalSpace.Opens ℝ⁰)
  rw [hval]
  exact h

/-- The metric identity of `pointToChart`: every tangent vector of `ℝ⁰` vanishes, so both sides
are `0`. -/
theorem inner_pointToChart (w : ℝ) (k : ℕ) (p : pointLimit.domain)
    (a b : TangentSpace 𝓘(ℝ, ℝ⁰) p) :
    (onePointChart.metric w).inner (pointToChart p)
        (mfderiv 𝓘(ℝ, ℝ⁰) (𝓡 onePointChart.dim) pointToChart p a)
        (mfderiv 𝓘(ℝ, ℝ⁰) (𝓡 onePointChart.dim) pointToChart p b) =
      (pointLimit.pullback k (w - (fun _ => (0 : ℝ)) (pointLimit.sub k))).inner p a b := by
  have : Subsingleton (TangentSpace 𝓘(ℝ, ℝ⁰) p) := subsingleton_zero
  obtain rfl : a = 0 := Subsingleton.elim _ _
  rw [map_zero, map_zero, map_zero, zero_apply, zero_apply]

/-- **`pointRealization` is smooth** (`Realization.IsSmooth` is satisfiable): its maps into the
charts are `pointToChart`, a local diffeomorphism with the metric identity. -/
theorem pointRealization_isSmooth : pointRealization.IsSmooth := fun k =>
  (pointRealization.tripleIsSmooth_mk_iff k (m := k) onePointChart pointToChart).2
    ⟨isLocalDiffeomorph_pointToChart, fun w _ p a b => inner_pointToChart w k p a b⟩

/-! ### Chart realizations -/

section Chart

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {n : ℕ} {r : ℝ} {hr : 0 < r} {r₁ R₁ : ℝ} {φ₀ : ℕ → ℕ}
  {ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart} {hn : ∀ k, (ψ k).dim = n}
  {yk : ∀ k, (ψ k).Carrier}
  {L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
    hr r₁ R₁}
  {D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs}

/-- **Shrinking, then restricting** a chart realization gives a chart realization (the shape
`(D.shrink …).restrict φ hφ` on which the mass input `MassPos` is stated;
`IsChartRealization.shrink_restrict`). -/
example (h : D.IsChartRealization ψ hn yk) {lo' hi' : ℝ}
    (hlo : D.lo ≤ lo') (hhi : hi' ≤ D.hi) (hT : (xInf.time : ℝ) ∈ Ioo lo' hi')
    {space' : Set L.domain} (hopen : IsOpen space') (hsub : space' ⊆ D.space)
    (hc : (⟨L.center, L.center_mem⟩ : L.domain) ∈ space') {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    ((D.shrink lo' hi' hlo hhi hT space' hopen hsub hc).restrict ρ hρ).IsChartRealization ψ hn
      yk :=
  h.shrink_restrict hlo hhi hT hopen hsub hc hρ

/-- **The centre goes to the chart point** (`ChartFlowLimit.toChart_center`): for chart data,
`toChart k` maps the centre of the limit domain to `yk (L.sub k)`. -/
example (k : ℕ) : L.toChart k ⟨L.center, L.center_mem⟩ = yk (L.sub k) :=
  L.toChart_center k

/-- **The chart and the map into it** of a chart realization are those of the chart data
(`IsChartRealization.chart_heq_and_toCarrier_heq`). -/
example (h : D.IsChartRealization ψ hn yk) (k : ℕ) :
    HEq (D.chart k) (ψ (L.sub k)) ∧ HEq (D.toCarrier k) (L.toChart k) :=
  h.chart_heq_and_toCarrier_heq k

end Chart

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

end
