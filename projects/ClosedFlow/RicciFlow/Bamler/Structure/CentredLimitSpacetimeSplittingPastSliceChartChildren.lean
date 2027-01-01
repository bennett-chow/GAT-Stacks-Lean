/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingPastSplittingActionChildren
import RicciFlow.Bamler.MetricFlow.ChartRealizationProof
import RicciFlow.Bamler.Spacetime.RegularPartUnconditional
import RicciFlow.Bamler.Spacetime.SliceTransition

/-! # Children of (S3′-c): the slice action maps regular charts onto flow-box charts

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131; Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331, the spacetime clause line 5343).

The frozen (S3′-c) `PastSliceActionChartStatement'`
(`CentredLimitSpacetimeSplittingPastSplittingActionChildren.lean`) is closed by
`pastSliceActionChart'_of_children` over three children with the binders of (S3′-c). Write
`J = c.openTimes ∩ (-∞, -1/2)` and `𝓢` for the regular-part spacetime.

* (c-i) `PastSliceActionWorldlineStatement`: for `τ₀, τ ∈ J` and a carrier point `b`, the point
  `x₀ = Ψ_v(c(b, τ₀))` survives until `τ`, and `x₀(τ) = Ψ_v(c(b, τ))`: `Ψ_v` commutes with `∂_𝔱`.
* (c-ii) `PastSliceActionSliceOpenStatement`: for `τ₀ ∈ J`, the points `Ψ_v(c(b, τ₀))` lie in the
  slice manifold `SliceManifold F τ₀ (dim c)`, and their set is open there.
* (c-iii) `PastSliceActionFlowBoxIsometryStatement`: for an open `S` of that slice manifold whose
  points survive through `J`, and a surjection `f : M' → S` with `f(b)(τ) = Ψ_v(c(b, τ))` for
  `τ ∈ J`, `f` preserves the length distances of `g^c_τ` and of the flow-box metric `Φ_τ^* g_τ`.

The closer: if `J = ∅`, take `c' = c` and `f = id` (every clause is vacuous or trivial). Otherwise
fix `τ₀ ∈ J`, take `S` the open image of (c-ii), its points survive through `J` by (c-i), and take
`c' = RegularChart.flowBox` over `S` with times `J` and `f b = Ψ_v(c(b, τ₀))`. The chart clause is
`mk_flowBoxSlice` with (c-i); the isometry clause is (c-iii).

## Refutation pass (checked by hand)

* (c-i) True. Fix `τ₁` between `τ₀` and `τ`. Split `v = N · (v/N)`. Inductively, the points
  `Ψ_{kv/N}(c(b, σ))` for `σ` near `τ₁` are `c_k(b_k, σ)` for one regular chart `c_k` and carrier
  point `b_k` (`τ₁ ∈ c_k.openTimes`, `Core.regular`). In `c_k` the field `Σₐ vₐ ∇^{g_σ}(y∞ₐ ∘ c_σ)`
  does not depend on `σ` (`∂_σ y∞ = 0` from the `HasDerivAt` clause; `∂_σ g_σ(∇y, ·) =
  -2 Ric(∇y, ·) = 0` since `∇²y = 0`), so its integral curve `γ` through `b_k` exists on one
  `(-ε, ε)` for all such `σ`. At fixed `σ`, the set of `s ∈ (-ε, ε)` with
  `Ψ_{sv}(c_k(b_k, σ)) = c_k(γ s, σ)` is open (`Core.integralCurve` at `γ s₀`, the action law and
  uniqueness of integral curves) and closed (`Core.lipschitz` makes `s ↦ Ψ_{sv}` continuous; the
  slice is Hausdorff), so it is all of `(-ε, ε)`. With `N` large, `σ ↦ Ψ_v(c(b, σ))` is near `τ₁`
  a chart worldline `c_N(b_N, σ)`; so it is a worldline of `𝓢` over the segment `[τ₀, τ] ⊆ J`.
* (c-ii) True. `Ψ_v` restricted to the slice at `τ₀` is a bijection with inverse `Ψ_{-v}`
  (`Core.add`, `Core.zero`), locally a chart flow of a smooth field (as in (c-i)), so a local
  diffeomorphism; it preserves the dimension and is open.
* (c-iii) True. `Φ_τ ∘ f = Ψ_v ∘ c_τ` with `Φ_τ` the injective local diffeomorphism `flowBoxMap`;
  `Ψ_v` is a slice isometry (flow of the parallel, hence Killing, fields `∇y∞ₐ`) and `c_τ` pulls
  the slice metric back to `g^c_τ`, so `f` is a smooth bijection `M' → S` with
  `f^*(Φ_τ^* g_τ) = g^c_τ`, a Riemannian isometry; length distances agree. No junk:
  `flowBoxMetric S τ` is `Φ_τ^* g_τ` at times of `J` (`hsurv`).
* Edge cases. `J = ∅` or an empty carrier: `c' = c`, `f = id` in the closer. `J` is an interval,
  relatively open in `I = Iic 0` (`openTimes_mem_nhdsWithin`), so `flowBox` applies.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (c-i): `Ψ_v` commutes with `∂_𝔱` on chart worldlines** (Bamler III Theorem 15.50,
line 5343). With the binders of (S3′-c), for times `τ₀, τ` of `c.openTimes ∩ (-∞, -1/2)` and a
carrier point `b`, the regular point `x₀ = Ψ_v(c(b, τ₀))` survives until `τ`, with
`x₀(τ) = Ψ_v(c(b, τ))`. See the module docstring for the route. -/
def PastSliceActionWorldlineStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin 2 → R.flow.SpaceTime → ℝ,
    PastChartIdentities' R.flow yinf → (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLines R.flow yinf →
    ∀ Ψ : ∀ t, EuclideanSpace ℝ (Fin 2) → R.flow.Slice t → R.flow.Slice t,
      PastSliceActionCore R.flow yinf Ψ →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ φ ψ : R.flow.RegularChart,
          φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
        (c : R.flow.RegularChart) (v : EuclideanSpace ℝ (Fin 2)) (b : c.Carrier) (τ₀ τ : ℝ)
        (h₀ : τ₀ ∈ c.openTimes) (h : τ ∈ c.openTimes), τ₀ < -1 / 2 → τ < -1 / 2 →
        ∀ x₀ : R.flow.regularPart,
          (x₀ : R.flow.SpaceTime) = pastSliceActionPoint Ψ v (c.toSpaceTime (b, ⟨τ₀, h₀.1⟩)) →
          τ ∈ (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x₀ ∧
            (((R.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x₀ τ :
              R.flow.regularPart) : R.flow.SpaceTime) =
              pastSliceActionPoint Ψ v (c.toSpaceTime (b, ⟨τ, h.1⟩))

/-- **Child (c-ii): the image of a chart slice under `Ψ_v` is open in the slice manifold**. With
the binders of (S3′-c), for `τ₀ ∈ c.openTimes ∩ (-∞, -1/2)`, the points `Ψ_v(c(b, τ₀))` are the
values of a map `g` into the slice manifold `SliceManifold F τ₀ (dim c)` with open range. -/
def PastSliceActionSliceOpenStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin 2 → R.flow.SpaceTime → ℝ,
    PastChartIdentities' R.flow yinf → (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLines R.flow yinf →
    ∀ Ψ : ∀ t, EuclideanSpace ℝ (Fin 2) → R.flow.Slice t → R.flow.Slice t,
      PastSliceActionCore R.flow yinf Ψ →
      ∀ (c : R.flow.RegularChart) (v : EuclideanSpace ℝ (Fin 2)) (τ₀ : ℝ)
        (h₀ : τ₀ ∈ c.openTimes), τ₀ < -1 / 2 →
        ∃ g : c.Carrier → SliceManifold R.flow τ₀ c.dim,
          (∀ b, ((g b : R.flow.regularPart) : R.flow.SpaceTime) =
            pastSliceActionPoint Ψ v (c.toSpaceTime (b, ⟨τ₀, h₀.1⟩))) ∧ IsOpen (range g)

/-- **Child (c-iii): the transported carrier map is an isometry for the flow-box metric**. With
the binders of (S3′-c): let `S` be an open set of `SliceManifold F τ₀ (dim c)` whose points
survive through `J = c.openTimes ∩ (-∞, -1/2)`, and `f : M' → S` a surjection with
`f(b)(τ) = Ψ_v(c(b, τ))` for `τ ∈ J`. Then at every `τ ∈ J`, `f` preserves the length distances
of `g^c_τ` and of the flow-box metric `Φ_τ^* g_τ`. -/
def PastSliceActionFlowBoxIsometryStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin 2 → R.flow.SpaceTime → ℝ,
    PastChartIdentities' R.flow yinf → (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLines R.flow yinf →
    ∀ Ψ : ∀ t, EuclideanSpace ℝ (Fin 2) → R.flow.Slice t → R.flow.Slice t,
      PastSliceActionCore R.flow yinf Ψ →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ φ ψ : R.flow.RegularChart,
          φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
        (c : R.flow.RegularChart) (v : EuclideanSpace ℝ (Fin 2)) (τ₀ : ℝ)
        (S : Opens (SliceManifold R.flow τ₀ c.dim)),
        (∀ y ∈ S, c.openTimes ∩ Iio (-1 / 2) ⊆
          (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes (y : R.flow.regularPart)) →
        ∀ f : c.Carrier → S, Function.Surjective f →
        (∀ (b : c.Carrier) (τ : ℝ) (h : τ ∈ c.openTimes), τ < -1 / 2 →
          (((R.flow.regularPartSpacetime hI hIn hcompat).survivalPoint
              ((f b : SliceManifold R.flow τ₀ c.dim) : R.flow.regularPart) τ :
              R.flow.regularPart) : R.flow.SpaceTime) =
            pastSliceActionPoint Ψ v (c.toSpaceTime (b, ⟨τ, h.1⟩))) →
        ∀ τ ∈ c.openTimes, τ < -1 / 2 → ∀ a b : c.Carrier,
          riemannianEDistOf (SliceManifold.flowBoxMetric hI hIn hcompat S τ) (f a) (f b) =
            riemannianEDistOf (c.metric τ) a b

/-- **(S3′-c) over its three children**: the flow-box chart over the open image
`S = Ψ_v(c_{τ₀}(M'))` (c-ii) with times `J = c.openTimes ∩ (-∞, -1/2)`, whose points survive
through `J` and whose worldlines are the `Ψ_v`-images of the chart worldlines (c-i), with the
isometry clause (c-iii); `c' = c`, `f = id` when `J = ∅`. -/
theorem pastSliceActionChart'_of_children (hW : PastSliceActionWorldlineStatement.{u})
    (hO : PastSliceActionSliceOpenStatement.{u})
    (hM : PastSliceActionFlowBoxIsometryStatement.{u}) :
    PastSliceActionChartStatement'.{u} := by
  intro R H hconc htimes yinf hids hcont hlines Ψ hΨ c v
  set J : Set ℝ := c.openTimes ∩ Iio (-1 / 2) with hJdef
  rcases J.eq_empty_or_nonempty with hJe | ⟨τ₀, hτ₀⟩
  · refine ⟨c, id, ?_, ?_, ?_⟩
    · rw [hJe]; exact empty_subset _
    · intro b τ hτ hτ'
      exact absurd (show (τ : ℝ) ∈ J from ⟨hτ, hτ'⟩) (by rw [hJe]; exact notMem_empty _)
    · intro τ hτ hτ'
      exact absurd (show τ ∈ J from ⟨hτ, hτ'⟩) (by rw [hJe]; exact notMem_empty _)
  have hI : R.times.OrdConnected := by rw [htimes]; exact ordConnected_Iic
  have hIn : R.times.Nontrivial := by
    rw [htimes]
    exact ⟨-1, by norm_num [mem_Iic], 0, by norm_num [mem_Iic], by norm_num⟩
  have hcompat : ∀ φ ψ : R.flow.RegularChart,
      φ.toRegularPartChart.Compatible ψ.toRegularPartChart :=
    RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      hconc.transitionsTimeIndependent
  set 𝓢 := R.flow.regularPartSpacetime hI hIn hcompat with h𝓢
  have hJc : J.OrdConnected := c.ordConnected_openTimes.inter ordConnected_Iio
  have hJI : J ⊆ R.times := fun r hr => c.times_subset hr.1.1
  have hJ : ∀ r ∈ J, J ∈ 𝓝[R.times] r := fun r hr =>
    inter_mem (c.openTimes_mem_nhdsWithin r hr.1)
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr.2))
  obtain ⟨g, hg, hgo⟩ := hO R hconc htimes yinf hids hcont hlines Ψ hΨ c v τ₀ hτ₀.1 hτ₀.2
  let S : Opens (SliceManifold R.flow τ₀ c.dim) := ⟨range g, hgo⟩
  have hW' : ∀ (b : c.Carrier) (τ : ℝ) (h : τ ∈ c.openTimes), τ < -1 / 2 →
      τ ∈ 𝓢.survivalTimes (g b : R.flow.regularPart) ∧
        ((𝓢.survivalPoint (g b : R.flow.regularPart) τ : R.flow.regularPart) :
          R.flow.SpaceTime) = pastSliceActionPoint Ψ v (c.toSpaceTime (b, ⟨τ, h.1⟩)) :=
    fun b τ h hτ => hW R hconc htimes yinf hids hcont hlines Ψ hΨ hI hIn hcompat c v b τ₀ τ
      hτ₀.1 h hτ₀.2 hτ _ (hg b)
  have hsurv : ∀ y ∈ S, J ⊆ 𝓢.survivalTimes (y : R.flow.regularPart) := by
    rintro _ ⟨b, rfl⟩ τ hτ
    exact (hW' b τ hτ.1 hτ.2).1
  let f : c.Carrier → S := fun b => ⟨g b, b, rfl⟩
  have hfs : Function.Surjective f := by
    rintro ⟨_, b, rfl⟩
    exact ⟨b, rfl⟩
  have hfw : ∀ (b : c.Carrier) (τ : ℝ) (h : τ ∈ c.openTimes), τ < -1 / 2 →
      ((𝓢.survivalPoint ((f b : SliceManifold R.flow τ₀ c.dim) : R.flow.regularPart) τ :
        R.flow.regularPart) : R.flow.SpaceTime) =
        pastSliceActionPoint Ψ v (c.toSpaceTime (b, ⟨τ, h.1⟩)) :=
    fun b τ h hτ => (hW' b τ h hτ).2
  refine ⟨RegularChart.flowBox hI hIn hcompat S hJc hJI hJ hsurv, f, subset_rfl, ?_, ?_⟩
  · intro b τ hτ hτ'
    refine ⟨⟨hτ, hτ'⟩, ?_⟩
    refine (SliceManifold.mk_flowBoxSlice hI hIn hcompat S τ (hJI ⟨hτ, hτ'⟩) _ (f b)).trans ?_
    exact hfw b τ hτ hτ'
  · exact hM R hconc htimes yinf hids hcont hlines Ψ hΨ hI hIn hcompat c v τ₀ S hsurv f hfs hfw

end RicciFlow.Bamler.Structure
