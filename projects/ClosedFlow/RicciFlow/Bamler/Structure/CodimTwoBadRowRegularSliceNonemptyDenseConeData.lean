/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoBadRowRegularSliceNonemptyDense
import RicciFlow.Bamler.Structure.CodimTwoBadRowRegularScaleProved
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed

/-! # The cone data at an age over worldline completeness, without fixed-time nullity

`codimTwoRegularSliceTdrrmAtAge_of_alongStatic` is `codimTwoRegularSliceTdrrmAtAge_of_along`
(`CodimTwoBadRowSliceConvergence.lean`) with its nonemptiness input
`CodimTwoBadRowRegularSliceNonemptyStatement` replaced by the almost-static sibling
`CodimTwoBadRowRegularSliceNonemptyStaticStatementGen`, which is used only at the data at hand.

Top assemblies of `CodimTwoRegularSliceConeDataAtAgeStatementGen E n`, the counterparts of
`codimTwoRegularSliceConeDataAtAge_of_remaining` with `RegularPartCompactCaptureStatement` and
`CodimTwoBadRowSingularSliceNotFullStatement` replaced:

* `codimTwoRegularSliceConeDataAtAge_of_worldline`: over the tail slice convergence, worldline
  completeness and the three row children;
* `codimTwoRegularSliceConeDataAtAge_of_worldlineLeaves`: the same with worldline completeness
  over its leaves (`codimTwoRegularWorldlineComplete_of_leaves'`), the gluing core discharged by
  `limitRowGlueMapsCoreTendsto'`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-- **The `eq_tdrrm_q_bound` target over the subsequential bad-row children, the almost-static
nonemptiness sibling and the Claim** (the proof of `codimTwoRegularSliceTdrrmAtAge_of_along`). -/
theorem codimTwoRegularSliceTdrrmAtAge_of_alongStatic {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceAlongStatement.{u} E n)
    (hcpt : CodimTwoBadRowRegularScaleCompactnessStatement.{u} E n)
    (hne : CodimTwoBadRowRegularSliceNonemptyStaticStatementGen.{u} E n)
    (hClaim : CodimTwoTdrrmQBoundStatementGen.{u} E n) :
    CodimTwoRegularSliceTdrrmAtAgeStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplit hst hss φ R C hRC s hs a ha
  have hσ := sliceManifold_sigmaCompactSpace hRC.2.1 (-a) n
  obtain ⟨ψ, hψ, L, f, hf, hv, hfwd, hback⟩ := hconv hdim Y X htol φ R C hRC a ha s hs
  have hsψ : StrictMono (s ∘ ψ) := hs.comp hψ
  have hQ := codimTwoTdrrmQBound_of_workingAssumption hClaim workingAssumptionOne
  have hN := hne hdim Y X y δ htol hδ hsplit hst hss φ R C hRC a ha
  refine ⟨ψ, hψ, MetricFlow.SliceManifold R.flow (-a) n, inferInstance,
    inferInstance, inferInstance, inferInstance, hσ,
    MetricFlow.SliceManifold.metric R.flow (-a) n, L, hN, fun ρ hρ => ?_,
    fun χ hχ yinf q hy hq => ⟨?_, ?_⟩⟩
  · -- capture
    obtain ⟨K₀, hK₀, hK₀c⟩ := hcpt hdim Y X htol φ R C hRC a ha ρ hρ
    exact exists_compact_eventually_subset_image (M := fun i => (X (φ (s (ψ i)))).M)
      (fun i => {x | ENNReal.ofReal ρ ≤
          curvatureRadius (X (φ (s (ψ i)))).S x ((X (φ (s (ψ i)))).T - a) ∧
        (X (φ (s (ψ i)))).potential ((X (φ (s (ψ i)))).T - a) x ≤ ρ⁻¹}) L.chart
      (fun κ x z => LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C
        (s ∘ ψ ∘ κ) (fun _ => -a) x (sliceManifoldInclusion R.flow (-a) n z)) K₀ hK₀
      (fun κ hκ x hx => hK₀c (s ∘ ψ ∘ κ) (hsψ.comp hκ) x hx)
      (fun κ hκ x z h => by
        obtain ⟨zs, hzs, hev⟩ := hback κ hκ x z h
        exact ⟨zs, hzs, hev.mono fun _ h => h.2⟩)
  · -- the Claim
    exact hQ hdim Y X y δ htol hδ hsplit hst hss φ R C hRC a ha (s ∘ ψ) hsψ L
      (hfwd id strictMono_id) χ hχ yinf q hy hq
  · -- finite volume
    have ha0 : a ≠ 0 := (zero_lt_one.trans ha.1).ne'
    have hlimW : ∀ z, Tendsto (fun i => (X (φ (s (ψ (χ i))))).unitEntropy) atTop
        (𝓝 (f z - (q z + ∑ j, yinf j z ^ 2) / (4 * a))) := by
      intro z
      have h1 : Tendsto (fun i => (X (φ (s (ψ (χ i))))).potential
          ((X (φ (s (ψ (χ i))))).T - a) (L.chart (χ i) z)) atTop (𝓝 (f z)) :=
        (hf.tendsto_apply z).comp hχ.tendsto_atTop
      have h2 := hq.tendsto_apply z
      have h3 : ∀ j, Tendsto (fun i => y (φ (s (ψ (χ i)))) j ((X (φ (s (ψ (χ i))))).T + -a)
          (L.chart (χ i) z)) atTop (𝓝 (yinf j z)) := fun j =>
        (show L.FunctionLimit (fun i => y i j ((X i).T + -a)) χ (yinf j) from
          ⟨hy.1 j, hy.2 j⟩).tendsto_apply z
      have h5 : Tendsto (fun i => ∑ j, y (φ (s (ψ (χ i)))) j ((X (φ (s (ψ (χ i))))).T + -a)
          (L.chart (χ i) z) ^ 2) atTop (𝓝 (∑ j, yinf j z ^ 2)) :=
        tendsto_finsetSum _ fun j _ => (h3 j).pow 2
      have h4 := h1.sub ((h2.add h5).div_const (4 * a))
      have key : ∀ p r S W : ℝ, r = 4 * a * (p - W) - S → p - (r + S) / (4 * a) = W := by
        intro p r S W h
        rw [h]
        field_simp
        ring
      exact h4.congr fun i => key _ _ _ _ (CodimTwoBadRowGen.toLimitRow_radial_neg _ _ a _)
    obtain ⟨z₀⟩ := hN
    set w := f z₀ - (q z₀ + ∑ j, yinf j z₀ ^ 2) / (4 * a)
    have hw : ∀ z, f z - (q z + ∑ j, yinf j z ^ 2) / (4 * a) = w := fun z =>
      tendsto_nhds_unique (hlimW z) (hlimW z₀)
    have hP : 0 < (4 * Real.pi * a) ^ ((n : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by have := ha.1; positivity) _
    have hpt : ∀ z, ENNReal.ofReal (Real.exp (-((4 * a)⁻¹ * (q z + ∑ j, yinf j z ^ 2)))) =
        ENNReal.ofReal (Real.exp w * (4 * Real.pi * a) ^ ((n : ℝ) / 2)) *
          badRowSliceDensity n a f z := by
      intro z
      rw [badRowSliceDensity, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have harg : -((4 * a)⁻¹ * (q z + ∑ j, yinf j z ^ 2)) = w + -f z := by
        rw [← hw z]
        field_simp
        ring
      rw [harg, Real.exp_add]
      field_simp [hP.ne']
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv

/-- **The leaf `CodimTwoRegularSliceConeDataAtAgeStatementGen`** over the tail slice convergence,
worldline completeness and the three row children of the curvature bound; nonemptiness from
dense regular times (`codimTwoBadRowRegularSliceNonemptyStatic_of_worldline`). No compact
capture or singular-slice child. -/
theorem codimTwoRegularSliceConeDataAtAge_of_worldline {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceTailStatement.{u} E n)
    (hW : CodimTwoRegularWorldlineCompleteStatementGen.{u} E n)
    (hent : CodimTwoTdrrmRowEntropyFloorStatementGen.{u} E n)
    (hstatic : CodimTwoTdrrmRowStaticStatementGen.{u} E n)
    (hsplit : CodimTwoTdrrmRowSplitStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n :=
  codimTwoRegularSliceConeDataAtAge_of_tdrrm
    (codimTwoRegularSliceTdrrmAtAge_of_alongStatic
      (codimTwoBadRowSliceConvergenceAlong_of_tail hconv)
      (codimTwoBadRowRegularScaleCompactness_of_children codimTwoBadRowRegularScaleSubconverge
        codimTwoBadRowRegularScaleLimitCompact)
      (codimTwoBadRowRegularSliceNonemptyStatic_of_worldline hW)
      (codimTwoTdrrmQBoundGen_of_children
        (codimTwoTdrrmRowRadius_of_children hent hstatic hsplit)
        (codimTwoTdrrmBallCompact_of_children
          (codimTwoBadRowRegularScaleCompactness_of_children
            codimTwoBadRowRegularScaleSubconverge codimTwoBadRowRegularScaleLimitCompact)
          codimTwoBadRowSliceLimitUnique)))

/-- **The leaf `CodimTwoRegularSliceConeDataAtAgeStatementGen`** with worldline completeness over
its leaves: the weak kernel form and the endpoint radius floor (the gluing core is
`limitRowGlueMapsCoreTendsto'`). -/
theorem codimTwoRegularSliceConeDataAtAge_of_worldlineLeaves {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceTailStatement.{u} E n)
    (hweak : Thm1560KernelWeakLeftStatement.{u} E)
    (hfloor : CodimTwoWorldlineEndpointRadiusFloorStatementGen.{u} E n)
    (hent : CodimTwoTdrrmRowEntropyFloorStatementGen.{u} E n)
    (hstatic : CodimTwoTdrrmRowStaticStatementGen.{u} E n)
    (hsplit : CodimTwoTdrrmRowSplitStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n :=
  codimTwoRegularSliceConeDataAtAge_of_worldline hconv
    (codimTwoRegularWorldlineComplete_of_leaves' limitRowGlueMapsCoreTendsto' hweak hfloor)
    hent hstatic hsplit

end RicciFlow.Bamler.Structure
