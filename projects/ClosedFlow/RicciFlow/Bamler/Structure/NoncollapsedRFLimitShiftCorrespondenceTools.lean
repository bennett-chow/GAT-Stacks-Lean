/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairRescalingDistance
import RicciFlow.Bamler.MetricFlow.ConjugateSupportFlowIsometry
import RicciFlow.Bamler.MetricFlow.CorrespondenceTruncation
import RicciFlow.Bamler.MetricFlow.CorrespondenceFlowIsometryPointConvergence

/-! # Tools for the shifted correspondence

Bamler II, arXiv:2003.07708v2, Definition 3.7 (flow isometries), Lemma 3.4 (parabolic
rescaling) and Definition 5.5 (the distance within a correspondence).

* `ShiftCorr.rescaleIso`: a flow isometry `F → G` gives one between the parabolic rescalings.
* `ShiftCorr.rescaleRestrictIso`: rescaling a restriction and restricting the rescaling give the
  same flow (the identity slice maps).
* `ShiftCorr.supportIso`: the support pair of a conjugate heat flow of full support is flow
  isometric to the flow itself.
* `ShiftCorr.fDistanceWithin_truncate_congr`: the distance within a restricted truncation only
  depends on the truncation sets, the ambient set and the probabilities as sets and measures.
* `ShiftCorr.fDistanceWithin_rescale_truncate`: the distance within a rescaled truncation of a
  rescaled correspondence is `c` times the distance within the truncation.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open Bamler Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlowPair
open scoped NNReal ENNReal

universe u v w

namespace RicciFlow.Bamler.Structure.ShiftCorr

section Iso

variable {I : Set ℝ} {F G : MetricFlow.{u} I}

/-- **A flow isometry between the parabolic rescalings.** -/
def rescaleIso (φ : FlowIsometry F G) (c : ℝ≥0) [NeZero c] (t₀ : ℝ) :
    FlowIsometry (F.parabolicRescale c t₀) (G.parabolicRescale c t₀) where
  slice t' := ScaledMetric.congr c (φ.slice (parabolicPreTime t'))
  map_kernel s' t' h x := by
    have h1 := F.parabolicRescale_kernel_apply c t₀ h x.val
    have h2 := G.parabolicRescale_kernel_apply c t₀ h (φ.slice _ x.val)
    change ((F.parabolicRescale c t₀).kernel s' t' h (F.parabolicRescaleEquiv c t₀ t' x.val)).map
        (ScaledMetric.congr c (φ.slice (parabolicPreTime s'))) =
      (G.parabolicRescale c t₀).kernel s' t' h (G.parabolicRescaleEquiv c t₀ t'
        (φ.slice _ x.val))
    rw [h1, h2, ← φ.map_kernel]
    change Measure.map (fun y : ScaledMetric c (F.Slice (parabolicPreTime s')) =>
        ScaledMetric.congr c (φ.slice (parabolicPreTime s')) y)
        (Measure.map (fun z : F.Slice (parabolicPreTime s') => (ScaledMetric.mk z :
          ScaledMetric c (F.Slice (parabolicPreTime s'))))
          (F.kernel (parabolicPreTime s') (parabolicPreTime t') _ x.val)) =
      Measure.map (fun z : G.Slice (parabolicPreTime s') => (ScaledMetric.mk z :
          ScaledMetric c (G.Slice (parabolicPreTime s'))))
        (Measure.map (φ.slice (parabolicPreTime s'))
          (F.kernel (parabolicPreTime s') (parabolicPreTime t') _ x.val))
    rw [Measure.map_map
        (ScaledMetric.congr c (φ.slice (parabolicPreTime s'))).continuous.measurable
        ScaledMetric.measurable_mk,
      Measure.map_map ScaledMetric.measurable_mk (φ.measurable_slice _)]
    rfl

@[simp] theorem rescaleIso_slice_val (φ : FlowIsometry F G) (c : ℝ≥0) [NeZero c] (t₀ : ℝ)
    (t' : parabolicTimes I c t₀) (x : (F.parabolicRescale c t₀).Slice t') :
    ((rescaleIso φ c t₀).slice t' x).val = φ.slice (parabolicPreTime t') x.val :=
  rfl

/-- **Rescaling a restriction is restricting the rescaling**, up to the identity slice maps. -/
def rescaleRestrictIso (F : MetricFlow.{u} I) (c : ℝ≥0) [NeZero c] (t₀ : ℝ) {J K : Set ℝ}
    (h1 : J ⊆ I) (h2 : K ⊆ parabolicTimes J c t₀) (h3 : K ⊆ parabolicTimes I c t₀) :
    FlowIsometry (((F.restrict h1).parabolicRescale c t₀).restrict h2)
      ((F.parabolicRescale c t₀).restrict h3) where
  slice _ := IsometryEquiv.refl _
  map_kernel _ _ _ _ := Measure.map_id

end Iso

section Support

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **The support pair of a conjugate heat flow of full support is flow isometric to the
flow**, through the inclusions. -/
def supportIso (μ : F.ConjugateHeatFlow)
    (hfull : ∀ t, (μ.probability t : Measure (F.Slice t)).support = univ) :
    FlowIsometry (ofConjugateHeatFlowSupport μ).flow F where
  slice t := ofConjugateHeatFlowSupportSliceIsometry μ t (hfull t)
  map_kernel s t hst x := ofConjugateHeatFlowSupport_map_kernel μ s t hst x

@[simp] theorem supportIso_slice (μ : F.ConjugateHeatFlow)
    (hfull : ∀ t, (μ.probability t : Measure (F.Slice t)).support = univ) (t : I)
    (x : (ofConjugateHeatFlowSupport μ).flow.Slice t) :
    (supportIso μ hfull).slice t x = x.val :=
  rfl

end Support

section Distance

variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}

/-- **The distance within a restricted truncation only depends on the sets and measures.** -/
theorem fDistanceWithin_truncate_congr (C : Correspondence.{u, v} F A)
    {S₁ S₂ : ι → Set ℝ} (hS₁ : ∀ i, S₁ i ⊆ I i) (hS₂ : ∀ i, S₂ i ⊆ I i)
    {B₁ B₂ K₁ K₂ : Set ℝ} (hB₁ : B₁ ⊆ A) (hB₂ : B₂ ⊆ A) (hK₁ : K₁ ⊆ B₁) (hK₂ : K₂ ⊆ B₂)
    (hS : ∀ i, S₁ i = S₂ i) (hB : B₁ = B₂) (hK : K₁ = K₂) (i j : ι)
    (μ₁ : ((F i).restrict (hS₁ i)).ConjugateHeatFlow)
    (ν₁ : ((F j).restrict (hS₁ j)).ConjugateHeatFlow)
    (μ₂ : ((F i).restrict (hS₂ i)).ConjugateHeatFlow)
    (ν₂ : ((F j).restrict (hS₂ j)).ConjugateHeatFlow)
    (hμ : ∀ (t : ℝ) (h₁ : t ∈ S₁ i) (h₂ : t ∈ S₂ i),
      @Eq (Measure ((F i).Slice ⟨t, hS₁ i h₁⟩)) (μ₁.probability ⟨t, h₁⟩).toMeasure
        (μ₂.probability ⟨t, h₂⟩).toMeasure)
    (hν : ∀ (t : ℝ) (h₁ : t ∈ S₁ j) (h₂ : t ∈ S₂ j),
      @Eq (Measure ((F j).Slice ⟨t, hS₁ j h₁⟩)) (ν₁.probability ⟨t, h₁⟩).toMeasure
        (ν₂.probability ⟨t, h₂⟩).toMeasure) :
    ((C.truncate S₁ hS₁ hB₁).restrictTime hK₁).fDistanceWithin i j μ₁ ν₁ ∅ =
      ((C.truncate S₂ hS₂ hB₂).restrictTime hK₂).fDistanceWithin i j μ₂ ν₂ ∅ := by
  obtain rfl : S₁ = S₂ := funext hS
  subst hB hK
  obtain rfl : μ₁ = μ₂ := ConjugateHeatFlow.ext _ fun s => Subtype.ext (hμ s s.2 s.2)
  obtain rfl : ν₁ = ν₂ := ConjugateHeatFlow.ext _ fun s => Subtype.ext (hν s s.2 s.2)
  rfl

variable (c : ℝ≥0) [NeZero c] (t₀ : ℝ)

/-- **The distance within a rescaled truncation.** Rescaling a restricted truncation of `C` is
the restricted truncation of the rescaled `C` at the rescaled sets; the distance is multiplied
by `c`. -/
theorem fDistanceWithin_rescale_truncate (C : Correspondence.{u, v} F A)
    (S : ι → Set ℝ) (hS : ∀ i, S i ⊆ I i) {B K : Set ℝ} (hB : B ⊆ A) (hK : K ⊆ B) (i j : ι)
    (μ : ((F i).restrict (hS i)).ConjugateHeatFlow)
    (ν : ((F j).restrict (hS j)).ConjugateHeatFlow) :
    (((C.parabolicRescale c t₀).truncate (fun i => parabolicTimes (S i) c t₀)
        (fun i => parabolicTimes_mono (hS i)) (parabolicTimes_mono hB)).restrictTime
        (parabolicTimes_mono hK)).fDistanceWithin i j
        (μ.parabolicRescale _ c t₀) (ν.parabolicRescale _ c t₀) ∅ =
      c * ((C.truncate S hS hB).restrictTime hK).fDistanceWithin i j μ ν ∅ :=
  Correspondence.fDistanceWithin_parabolicRescale c t₀ (C := (C.truncate S hS hB).restrictTime hK)
    (μ := μ) (ν := ν) (J := ∅)

end Distance

end RicciFlow.Bamler.Structure.ShiftCorr
