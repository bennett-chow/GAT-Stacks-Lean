/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartFields
import RicciFlow.Bamler.MetricFlow.Lemma923ChartOpen
import RicciFlow.Bamler.MetricFlow.RegularPart
import RicciFlow.Geometry.Operator.HeatLocalIsometry

/-!
# `φ_∞` is a regular chart: the assembly after Claim 9.23.8

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23 (`Lem_smooth_conv_local`, arXiv v2 `synthflow31-arxiv-2.tex`), the paragraph
after Claim 9.23.8 (l.5969): "It follows that `x_∞ ∈ U := φ_∞(M' × I') ⊂ R^∞`." This file is
checkpoint CP-D of the L6 plan (the project notes): the
limit map `φ_∞` (an extension `X : KernelExtension Φ Cs` of the limit maps, Claim 9.23.5) is a
regular chart of `X^∞` in the sense of Definition 9.11 (`Def_regular_pt`), given the two analytic
conditions of Claim 9.23.8 as hypotheses.

## The chart

`KernelExtension.toRegularChart X hheat hconj : (P none).flow.RegularChart` has
- dimension `n` and carrier `ULift.{u} M'`, `M' = D.spaceOpens`, with the charts of
  DifferentialGeometry's `ULift` layer (`uliftChartedSpace`, `isManifold_ulift`, local
  instances); the lift is needed because `M'` lives in `Type` and the carrier of a chart of `X^∞`
  in the universe `u` of its slices (CP-C);
- times the window `I' = (lo, hi)`;
- metric `w ↦ uliftMetric (g'_w|M')`, a smooth Ricci flow on the window
  (`Realization.isRicciFlowOn_uliftMetric_limitMetric`, CP-C);
- slices `w q ↦ φ_{∞,w}(q.down)`;
- condition (2) from Claim 9.23.7(a) (`KernelExtension.isOpenEmbedding_ulift_spaceOpens`, CP-B);
- condition (3) from Claim 9.23.6 (`KernelExtension.exists_mem_nhds_edist_eq`, CP-A) and the
  distances of the lifted metric (`riemannianEDistOf_uliftMetric`, CP-C):
  `KernelExtension.exists_mem_nhds_edist_eq_ulift`;
- conditions (4) and (5) from the hypotheses `hheat : X.HeatField` and `hconj : X.ConjugateField`
  (Claim 9.23.8(b), (a); `Lemma923ChartFields`, frozen interface), stated on the unlifted carrier
  `M'` with the metric `g'|M'` and transported here along the isometric diffeomorphism
  `ULift.down`:
  - (4): the pulled-back heat flow on `ULift M'` is `v ∘ ULift.up` on `M'` read through
    `ULift.down` (`isHeatOn_ulift`: `IsHeatOn.comp_isLocalDiffeomorph` with
    `inner_mfderiv_ulift_down`);
  - (5): the density is `v_t ∘ ULift.down`; the measure identity is moved along the Borel
    measurable equivalence `ULift.down` (`uliftDownMeasurableEquiv`,
    `comap_comp_measurableEquiv_eq_withDensity`) and the volume of the lifted metric is the
    push-forward of that of `g'_t|M'` (`riemannianVolumeMeasure_uliftMetric`, CP-C); the
    conjugate heat equation is transported by `isConjugateHeatOn_ulift`
    (`IsConjugateHeatOn.comp_isLocalDiffeomorph`), whose time-differentiability hypothesis is that
    of the Ricci flow `g'|M'` (`IsRicciFlowOn.differentiableAt_inner`).

## Main results

Generic (relocation candidates):
- `RicciFlow.Geometry.comap_comp_measurableEquiv`: `(f ∘ e)^* μ = (e⁻¹)_* (f^* μ)` for a
  measurable equivalence `e`, with no hypothesis on `f`;
  `RicciFlow.Geometry.comap_comp_measurableEquiv_eq_withDensity`: the density form.
- `RicciFlow.Geometry.uliftDownMeasurableEquiv`: `ULift.down` as a measurable equivalence of the
  Borel σ-algebras (`borelOf`).
- `RicciFlow.Geometry.isHeatOn_ulift`, `RicciFlow.Geometry.isConjugateHeatOn_ulift`: classical
  solutions of the heat and conjugate heat equations of `g` on `X` lift to solutions of those of
  `uliftMetric ∘ g` on `ULift X`.

For the limit map of Lemma 9.23:
- `KernelExtension.exists_mem_nhds_edist_eq_ulift`: Definition 9.11(3) on the lifted carrier.
- `KernelExtension.toRegularChart`: **`φ_∞` is a regular chart of `X^∞`** (Definition 9.11
  (2)–(5)), given Claim 9.23.8; `toRegularChart_dim`, `toRegularChart_times`,
  `toRegularChart_carrier`, `toRegularChart_metric`, `toRegularChart_slice`,
  `toRegularChart_toSpaceTime_center`,
  `range_toSpaceTime_toRegularChart` (the chart image is the image of CP-B's `toSpaceTime`), and
  the pointwise bridges `toRegularChart_toSpaceTime`, `toSpaceTime_eq_toRegularChart_toSpaceTime`
  (through `ULift.down` and `ULift.up`).
- `KernelExtension.isRegularPoint_xInf`: **`x_∞ ∈ R^∞`** (the paragraph after Claim 9.23.8);
  `KernelExtension.hasLocalDimension_xInf`: with a chart of dimension `n`;
  `KernelExtension.localDimension_xInf_le`.
- `KernelExtension.range_toSpaceTime_subset_regularPart`: **`U = φ_∞(M' × I') ⊆ R^∞`**;
  `KernelExtension.hasLocalDimension_toSpaceTime`: every point of `U` has a chart of dimension
  `n`; `KernelExtension.regularPart_mem_nhds_xInf`: `R^∞` is a neighbourhood of `x_∞` in the
  natural topology.

## Labels

The assembly is **C given** the hypotheses `HeatField` and `ConjugateField` (the two conditions of
Claim 9.23.8, which is open; plain hypotheses in exactly the shape of the fields `RegularChart.heat`
and `RegularChart.conjugate` on `M'`, proved by lanes L6b and L6c, not corrections), and **C on
`MassPos`** through `Φ`. The grounds for C are statement-level and inherited from Claims 9.23.6 and
9.23.7: the corrected domain (the realization's open window `(lo, hi)` for `I'`, and
`M' = D.space`), and dependence on `Φ`, which exists on `MassPos`. The natural topology is a
reading of Definition 9.11(2), not a ground; the `ULift` carrier is a universe device with the
same image (`range_toSpaceTime_toRegularChart`), not a correction. The transport along
`ULift.down` and the measure lemmas are **P**. There is no new K, and given `Φ`, `hheat` and
`hconj` nothing here uses `MassPos`, `n ≠ 0` or another hypothesis (R-AIR11 F1).

## Deviations

- The paper's chart is `φ_∞ : M' × I' → X^∞` itself; here the carrier is `ULift.{u} M'` (the
  universe gap, CP-C), and the slices read `q.down`. The image is the same set
  (`range_toSpaceTime_toRegularChart`).
- The paper's `U ⊂ R^∞` is stated for the image of CP-B's `toSpaceTime` on `M' × I'`.
- The conditions (4) and (5) enter as the frozen predicates `HeatField` and `ConjugateField` on the
  unlifted carrier `M'` with the metric `g'|M'` (the shape in which lanes L6b and L6c prove them);
  the transport to `ULift M'` is done here, once.
- The time condition of Definition 9.11 (`I'` a neighbourhood of `t(x_∞)` in `I^∞`) holds because
  the window is open and contains `t(x_∞)` (`toRegularChart_times_mem_nhdsWithin`).
-/

open Set Filter MeasureTheory Topology Function
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace RicciFlow.Geometry

section MeasureTransport

variable {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ}

/-- **Pull-back along a map precomposed with a measurable equivalence**: for `e : α ≃ᵐ β` and any
`f : β → γ`, `(f ∘ e)^* μ = (e⁻¹)_* (f^* μ)`. No injectivity or measurability hypothesis on `f`
is needed: `f ∘ e` satisfies the conditions of `Measure.comap` iff `f` does. -/
theorem comap_comp_measurableEquiv (e : α ≃ᵐ β) (f : β → γ) (μ : Measure γ) :
    μ.comap (f ∘ e) = (μ.comap f).map e.symm := by
  by_cases h : Injective f ∧ ∀ s, MeasurableSet s → NullMeasurableSet (f '' s) μ
  · ext s hs
    rw [e.symm.map_apply, Measure.comap_apply₀ _ _ (h.1.comp e.injective)
        (fun t ht => by rw [image_comp]; exact h.2 _ (e.measurableSet_image.2 ht))
        hs.nullMeasurableSet,
      Measure.comap_apply₀ _ _ h.1 h.2 (e.symm.measurable hs).nullMeasurableSet,
      image_comp, e.image_eq_preimage_symm]
  · have h' : ¬(Injective (f ∘ e) ∧
        ∀ s, MeasurableSet s → NullMeasurableSet ((f ∘ e) '' s) μ) := by
      refine fun h' => h ⟨fun a b hab => ?_, fun s hs => ?_⟩
      · have hab' := h'.1 (show (f ∘ e) (e.symm a) = (f ∘ e) (e.symm b) by simpa using hab)
        simpa using congrArg e hab'
      · have hs' : (f ∘ e) '' (e.symm '' s) = f '' s := by
          rw [image_comp, e.image_eq_preimage_symm, e.symm.injective.preimage_image]
        rw [← hs']
        exact h'.2 _ (e.symm.measurableSet_image.2 hs)
    rw [Measure.comap_undef h', Measure.comap_undef h, Measure.map_zero]

/-- **Densities along a measurable equivalence**: if `f^* μ = ρ ν`, then
`(f ∘ e)^* μ = (ρ ∘ e) · (e⁻¹)_* ν` for `e : α ≃ᵐ β`. -/
theorem comap_comp_measurableEquiv_eq_withDensity (e : α ≃ᵐ β) {f : β → γ} {μ : Measure γ}
    {ν : Measure β} {ρ : β → ℝ≥0∞} (h : μ.comap f = ν.withDensity ρ) :
    μ.comap (f ∘ e) = (ν.map e.symm).withDensity (ρ ∘ e) := by
  rw [comap_comp_measurableEquiv, h]
  ext s hs
  rw [e.symm.map_apply, withDensity_apply _ (e.symm.measurable hs), withDensity_apply _ hs,
    e.symm.restrict_map, lintegral_map_equiv]
  simp

end MeasureTransport

/-- **`ULift.down` as a measurable equivalence of the Borel σ-algebras** (`borelOf`, the
measurable structures of `riemannianVolumeMeasure` and of the conditions of a regular chart);
`ULift`'s own measurable-space instance is not used. -/
def uliftDownMeasurableEquiv (X : Type*) [TopologicalSpace X] :
    @MeasurableEquiv (ULift.{u} X) X (borelOf (ULift.{u} X)) (borelOf X) :=
  @MeasurableEquiv.mk (ULift.{u} X) X (borelOf _) (borelOf X) Equiv.ulift
    continuous_uliftDown.borel_measurable continuous_uliftUp.borel_measurable

section ULiftTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]

attribute [local instance] uliftChartedSpace isManifold_ulift

/-- **Heat flows lift to `ULift X`**: if `y ↦ v_t(ULift.up y)` solves the heat equation of `g` on
`[c, d]`, then `v` solves that of the lifted metric `uliftMetric ∘ g` (the transfer
`IsHeatOn.comp_isLocalDiffeomorph` along the isometric local diffeomorphism `ULift.down`). -/
theorem isHeatOn_ulift {g : ℝ → SmoothRiemannianMetric I X} {c d : ℝ} {hcd : c ≤ d}
    {v : ℝ → ULift.{u} X → ℝ}
    (h : IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g)
      fun t y => v t (ULift.up y)) :
    IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily fun t => uliftMetric (g t)) v :=
  RicciFlow.Analysis.Heat.SmoothKernel.IsHeatOn.comp_isLocalDiffeomorph (χ := ULift.down) h
    isLocalDiffeomorph_ulift_down fun r _ a v₁ v₂ => inner_mfderiv_ulift_down (g r) a v₁ v₂

/-- **Conjugate heat flows lift to `ULift X`**: if `v` solves the conjugate heat equation of `g`
on `[c, d]` and `g` is differentiable in time at the open times, then `q ↦ v_t(q.down)` solves
that of the lifted metric `uliftMetric ∘ g` (`IsConjugateHeatOn.comp_isLocalDiffeomorph` along
`ULift.down`). -/
theorem isConjugateHeatOn_ulift {g : ℝ → SmoothRiemannianMetric I X} {c d : ℝ}
    {v : ℝ → X → ℝ} (h : IsConjugateHeatOn g c d v)
    (hdiff : ∀ t ∈ Ioo c d, ∀ (y : X) (v₁ v₂ : TangentSpace I y),
      DifferentiableAt ℝ (fun s => (g s).inner y v₁ v₂) t) :
    IsConjugateHeatOn (fun t => uliftMetric.{u} (g t)) c d fun t q => v t q.down :=
  RicciFlow.Analysis.Heat.SmoothKernel.IsConjugateHeatOn.comp_isLocalDiffeomorph (χ := ULift.down) h
    isLocalDiffeomorph_ulift_down (fun r _ a v₁ v₂ => inner_mfderiv_ulift_down (g r) a v₁ v₂)
    hdiff

end ULiftTransport

end RicciFlow.Geometry

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {n : ℕ} {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 n) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {D : Realization P C J H L τ xInf xs} {Φ : LimitMap D} {Cs : ℝ}

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens uliftChartedSpace
  isManifold_ulift
attribute [-instance] Subtype.instMeasurableSpace

namespace KernelExtension

/-- **Definition 9.11(3) for `φ_∞` on the lifted carrier** `ULift.{u} M'` with the lifted chart
metric `uliftMetric (g'_w|M')`: every point has a neighbourhood on which `q ↦ φ_{∞,w}(q.down)`
preserves distances (Claim 9.23.6 through `exists_mem_nhds_edist_eq`, and
`riemannianEDistOf_uliftMetric`). -/
theorem exists_mem_nhds_edist_eq_ulift (X : KernelExtension Φ Cs) {w : ℝ}
    (hw : w ∈ Ioo D.lo D.hi) (p : ULift.{u} D.spaceOpens) :
    ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      edist (X.map w hw ⟨a.down.1, a.down.2⟩) (X.map w hw ⟨b.down.1, b.down.2⟩) =
        riemannianEDistOf (uliftMetric ((D.limitMetric w).restrictOpen D.spaceOpens)) a b := by
  obtain ⟨V, hV, hVeq⟩ := X.exists_mem_nhds_edist_eq hw p.down
  refine ⟨ULift.down ⁻¹' V, continuous_uliftDown.continuousAt.preimage_mem_nhds hV,
    fun a ha b hb => ?_⟩
  rw [riemannianEDistOf_uliftMetric]
  exact hVeq a.down ha b.down hb

/-- **`φ_∞` is a regular chart of `X^∞`** (Definition 9.11 (2)–(5); the paragraph after Claim
9.23.8), given Claim 9.23.8 in the form of the hypotheses `hheat : X.HeatField` (condition (4))
and `hconj : X.ConjugateField` (condition (5)). Dimension `n`, carrier `ULift.{u} M'`, times the
window `(lo, hi)`, metric `w ↦ uliftMetric (g'_w|M')`, slices `w q ↦ φ_{∞,w}(q.down)`; condition
(2) is Claim 9.23.7(a) and condition (3) is Claim 9.23.6. Conditions (4) and (5) are transported
from `M'` to `ULift M'` along the isometric diffeomorphism `ULift.down`. -/
def toRegularChart (X : KernelExtension Φ Cs) (hheat : X.HeatField)
    (hconj : X.ConjugateField) : (P none).flow.RegularChart where
  dim := n
  Carrier := ULift.{u} D.spaceOpens
  times := Ioo D.lo D.hi
  ordConnected_times := ordConnected_Ioo
  times_subset := D.times_none
  metric w := uliftMetric ((D.limitMetric w).restrictOpen D.spaceOpens)
  isRicciFlowOn := D.isRicciFlowOn_uliftMetric_limitMetric D.spaceOpens
  slice w q := X.map w w.2 ⟨q.down.1, q.down.2⟩
  isOpenEmbedding := X.isOpenEmbedding_ulift_spaceOpens
  localIsometry w p := X.exists_mem_nhds_edist_eq_ulift w.2 p
  heat J' hJ hJc hJl u' hu v' hv c hc d hd hcd :=
    isHeatOn_ulift (hheat J' hJ hJc hJl u' hu (fun w q => v' w (ULift.up q))
      (fun w hw q => hv w hw (ULift.up q)) c hc d hd hcd)
  conjugate J' hJ hJc hJr μ := by
    obtain ⟨v', hv0, hvμ, hvh⟩ := hconj J' hJ hJc hJr μ
    refine ⟨fun w q => v' w q.down, fun w hw q => hv0 w hw q.down, fun w hw => ?_,
      fun c hc d hd hcd => ?_⟩
    · have key := comap_comp_measurableEquiv_eq_withDensity
        (uliftDownMeasurableEquiv.{u} D.spaceOpens) (hvμ w hw)
      rw [riemannianVolumeMeasure_uliftMetric]
      exact key
    · have hT : Ioo c d ⊆ Ioo D.lo D.hi :=
        Ioo_subset_Icc_self.trans (ordConnected_Ioo.out (hJ hc) (hJ hd))
      exact isConjugateHeatOn_ulift (hvh c hc d hd hcd) fun _ hσ z v₁ v₂ =>
        (D.isRicciFlowOn_limitMetric_restrictOpen D.spaceOpens).differentiableAt_inner hT hσ
          z v₁ v₂

variable (X : KernelExtension Φ Cs) (hheat : X.HeatField) (hconj : X.ConjugateField)
include hheat hconj

/-- The chart `φ_∞` has dimension `n`. -/
@[simp] theorem toRegularChart_dim : (X.toRegularChart hheat hconj).dim = n :=
  rfl

/-- The time interval of the chart `φ_∞` is the window `(lo, hi)`. -/
@[simp] theorem toRegularChart_times : (X.toRegularChart hheat hconj).times = Ioo D.lo D.hi :=
  rfl

/-- The carrier of the chart `φ_∞` is `ULift.{u} M'`. -/
theorem toRegularChart_carrier : (X.toRegularChart hheat hconj).Carrier = ULift.{u} D.spaceOpens :=
  rfl

/-- The metric of the chart `φ_∞` at time `w` is the restricted limit metric `g'_w|M'` read on
`ULift M'`. -/
theorem toRegularChart_metric (w : ℝ) :
    (X.toRegularChart hheat hconj).metric w =
      uliftMetric ((D.limitMetric w).restrictOpen D.spaceOpens) :=
  rfl

/-- The slices of the chart `φ_∞` are the maps `φ_{∞,w}` read through `ULift.down`. -/
theorem toRegularChart_slice (w : Ioo D.lo D.hi) (q : ULift.{u} D.spaceOpens) :
    (X.toRegularChart hheat hconj).slice w q = X.map w w.2 ⟨q.down.1, q.down.2⟩ :=
  rfl

/-- **The chart `φ_∞` passes through `x_∞`**: `φ_∞(x', t(x_∞)) = x_∞` (Claim 9.23.5(c), through
CP-B's `toSpaceTime_center`). -/
theorem toRegularChart_toSpaceTime_center :
    (X.toRegularChart hheat hconj).toSpaceTime
        (ULift.up ⟨⟨L.center, L.center_mem⟩, D.center_mem_space⟩,
          ⟨(xInf.time : ℝ), D.time_mem⟩) = xInf :=
  X.toSpaceTime_center

/-- **The image of the chart `φ_∞`** is the image `φ_∞(M' × I')` of CP-B's space-time map
`KernelExtension.toSpaceTime`. -/
theorem range_toSpaceTime_toRegularChart :
    range (X.toRegularChart hheat hconj).toSpaceTime = range X.toSpaceTime := by
  ext z
  constructor
  · rintro ⟨⟨q, w⟩, rfl⟩
    exact ⟨(⟨q.down.1, q.down.2⟩, w), rfl⟩
  · rintro ⟨⟨p, w⟩, rfl⟩
    exact ⟨(ULift.up ⟨p.1, p.2⟩, w), rfl⟩

/-- **The chart `φ_∞` reads CP-B's space-time map** (R-AIR10 A5): at a point of the lifted
carrier `ULift.{u} M'` and a window time, the regular chart `φ_∞` and
`KernelExtension.toSpaceTime` agree through `ULift.down`. -/
theorem toRegularChart_toSpaceTime (q : ULift.{u} D.spaceOpens) (w : Ioo D.lo D.hi) :
    (X.toRegularChart hheat hconj).toSpaceTime (q, w) =
      X.toSpaceTime (⟨q.down.1, q.down.2⟩, w) :=
  rfl

/-- **CP-B's space-time map through the chart `φ_∞`** (R-AIR10 A5): at `p ∈ M'` and a window
time, `KernelExtension.toSpaceTime` is the regular chart `φ_∞` at `ULift.up p`. -/
theorem toSpaceTime_eq_toRegularChart_toSpaceTime (p : D.space) (w : Ioo D.lo D.hi) :
    X.toSpaceTime (p, w) =
      (X.toRegularChart hheat hconj).toSpaceTime (ULift.up ⟨p.1, p.2⟩, w) :=
  rfl

/-- The time interval of the chart `φ_∞` is a neighbourhood, within the times of `X^∞`, of every
time of the window. -/
theorem toRegularChart_times_mem_nhdsWithin {w : ℝ} (hw : w ∈ Ioo D.lo D.hi) :
    (X.toRegularChart hheat hconj).times ∈ 𝓝[(P none).times] w :=
  mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hw.1 hw.2)

/-- **`U = φ_∞(M' × I')` has local dimension `n` at every point**: each point of the image of
`φ_∞` lies in the image of the regular chart `φ_∞` of dimension `n`, at a time of the open
window. -/
theorem hasLocalDimension_toSpaceTime (q : D.space × Ioo D.lo D.hi) :
    (P none).flow.HasLocalDimension (X.toSpaceTime q) n :=
  ⟨X.toRegularChart hheat hconj, rfl, X.toRegularChart_times_mem_nhdsWithin hheat hconj q.2.2,
    (ULift.up ⟨q.1.1, q.1.2⟩, q.2), rfl⟩

/-- **`U = φ_∞(M' × I') ⊆ R^∞`** (the paragraph after Claim 9.23.8): every point of the image of
`φ_∞` is a regular point of `X^∞`. -/
theorem range_toSpaceTime_subset_regularPart :
    range X.toSpaceTime ⊆ (P none).flow.regularPart := by
  rintro _ ⟨q, rfl⟩
  exact isRegularPoint_iff_exists_hasLocalDimension.2
    ⟨n, X.hasLocalDimension_toSpaceTime hheat hconj q⟩

/-- **`x_∞` has local dimension `n`**: the regular chart `φ_∞` of dimension `n` passes through
`x_∞` at the time `t(x_∞)` of the open window. -/
theorem hasLocalDimension_xInf : (P none).flow.HasLocalDimension xInf n :=
  ⟨X.toRegularChart hheat hconj, rfl, X.toRegularChart_times_mem_nhdsWithin hheat hconj D.time_mem,
    _, X.toRegularChart_toSpaceTime_center hheat hconj⟩

/-- **`x_∞ ∈ R^∞`** (the paragraph after Claim 9.23.8): `x_∞` is a regular point of `X^∞`. -/
theorem isRegularPoint_xInf : (P none).flow.IsRegularPoint xInf :=
  isRegularPoint_iff_exists_hasLocalDimension.2 ⟨n, X.hasLocalDimension_xInf hheat hconj⟩

/-- The local dimension of `X^∞` at `x_∞` is at most `n`. -/
theorem localDimension_xInf_le : (P none).flow.localDimension xInf ≤ n :=
  localDimension_le (X.hasLocalDimension_xInf hheat hconj)

/-- **`R^∞` is a neighbourhood of `x_∞`** in the natural topology of `X^∞`: it contains the open
image `U` of `φ_∞`, which contains `x_∞`. -/
theorem regularPart_mem_nhds_xInf : (P none).flow.regularPart ∈ 𝓝 xInf :=
  mem_of_superset X.range_toSpaceTime_mem_nhds (X.range_toSpaceTime_subset_regularPart hheat hconj)

end KernelExtension

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map

end
