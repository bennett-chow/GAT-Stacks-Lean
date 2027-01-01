/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ForwardHeat
import RicciFlow.Bamler.MetricFlow.Concentration
import RicciFlow.MeasureTheory.MetricVariance.Isometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Isometries between metric flows

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Definition 3.7 (time-map conventions in Definition 3.6); arXiv 2008.09298v2, the definition
"Isometry between metric flows".

A flow isometry over a common time set `I` consists of metric isometric equivalences
`φ_t : 𝒳¹_t ≃ᵢ 𝒳²_t` such that `(φ_s)_* ν¹_{x;s} = ν²_{φ_t(x);s}` for every `s ≤ t` in `I` and
every `x ∈ 𝒳¹_t`. Following the source:
- a *flow isometry between `𝒳¹, 𝒳²` over `I'`* is a flow isometry between the restrictions to
  a common subset `I' ⊆ I¹ ∩ I²`;
- an *almost everywhere flow isometry* is one over an `I'` whose complements `I¹ \ I'` and
  `I² \ I'` are Lebesgue-null;
- a *flow isometric embedding* is the case `I¹ ⊆ I²` of a flow isometry from `𝒳¹` onto
  `𝒳²_{I¹}`. Its slice maps remain surjective onto the slices of `𝒳²` at the times of `I¹`.

No field assumes a transport, heat-flow or concentration conclusion. The consumers below are
heat-flow pullback, conjugate-heat-flow pushforward and invariance of H-concentration. They are
proved from the kernel equation.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

universe u

noncomputable section

namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- A flow isometry over a common time set (journal Definition 3.7): slice-wise metric isometric
equivalences transporting every conjugate heat kernel. -/
structure FlowIsometry (F G : MetricFlow.{u} I) where
  /-- The slice isometries `φ_t`. -/
  slice : ∀ t, F.Slice t ≃ᵢ G.Slice t
  /-- The kernel equation `(φ_s)_* ν¹_{x;s} = ν²_{φ_t(x);s}`. -/
  map_kernel : ∀ (s t : I) (hst : s ≤ t) (x : F.Slice t),
    (F.kernel s t hst x).map (slice s) = G.kernel s t hst (slice t x)

namespace FlowIsometry

variable {F G H : MetricFlow.{u} I}

/-- Flow isometries with the same slice maps are equal. -/
@[ext] theorem ext {φ ψ : FlowIsometry F G} (h : ∀ t, φ.slice t = ψ.slice t) : φ = ψ := by
  obtain ⟨φs, _⟩ := φ
  obtain ⟨ψs, _⟩ := ψ
  obtain rfl : φs = ψs := funext h
  rfl

/-- Slice maps of a flow isometry are measurable. -/
theorem measurable_slice (φ : FlowIsometry F G) (t : I) : Measurable (φ.slice t) :=
  (φ.slice t).continuous.measurable

/-- The identity flow isometry. -/
def refl (F : MetricFlow.{u} I) : FlowIsometry F F where
  slice _ := IsometryEquiv.refl _
  map_kernel s t hst x := by
    change (F.kernel s t hst x).map id = F.kernel s t hst x
    rw [Measure.map_id]

/-- The inverse flow isometry. -/
def symm (φ : FlowIsometry F G) : FlowIsometry G F where
  slice t := (φ.slice t).symm
  map_kernel s t hst y := by
    obtain ⟨x, rfl⟩ := (φ.slice t).surjective y
    rw [← φ.map_kernel, Measure.map_map (φ.slice s).symm.continuous.measurable
      (φ.measurable_slice s), IsometryEquiv.symm_comp_self, Measure.map_id]
    simp

/-- Composition of flow isometries. -/
def trans (φ : FlowIsometry F G) (ψ : FlowIsometry G H) : FlowIsometry F H where
  slice t := (φ.slice t).trans (ψ.slice t)
  map_kernel s t hst x := by
    change (F.kernel s t hst x).map (ψ.slice s ∘ φ.slice s) =
      H.kernel s t hst (ψ.slice t (φ.slice t x))
    rw [← Measure.map_map (ψ.measurable_slice s) (φ.measurable_slice s), φ.map_kernel,
      ψ.map_kernel]

@[simp] theorem refl_slice (F : MetricFlow.{u} I) (t : I) :
    (refl F).slice t = IsometryEquiv.refl _ := rfl

@[simp] theorem symm_slice (φ : FlowIsometry F G) (t : I) :
    φ.symm.slice t = (φ.slice t).symm := rfl

@[simp] theorem trans_slice (φ : FlowIsometry F G) (ψ : FlowIsometry G H) (t : I) :
    (φ.trans ψ).slice t = (φ.slice t).trans (ψ.slice t) := rfl

@[simp] theorem symm_symm (φ : FlowIsometry F G) : φ.symm.symm = φ := by
  ext t x
  rfl

theorem self_trans_symm (φ : FlowIsometry F G) : φ.trans φ.symm = refl F := by
  ext t x
  exact (φ.slice t).symm_apply_apply x

theorem symm_trans_self (φ : FlowIsometry F G) : φ.symm.trans φ = refl G := by
  ext t x
  exact (φ.slice t).apply_symm_apply x

theorem refl_trans (φ : FlowIsometry F G) : (refl F).trans φ = φ := by
  ext t x
  rfl

theorem trans_refl (φ : FlowIsometry F G) : φ.trans (refl G) = φ := by
  ext t x
  rfl

theorem trans_assoc {K : MetricFlow.{u} I} (φ : FlowIsometry F G) (ψ : FlowIsometry G H)
    (χ : FlowIsometry H K) : (φ.trans ψ).trans χ = φ.trans (ψ.trans χ) := by
  ext t x
  rfl

/-- Restrict a flow isometry to any subset of its time set. -/
def restrict (φ : FlowIsometry F G) {J : Set ℝ} (hJI : J ⊆ I) :
    FlowIsometry (F.restrict hJI) (G.restrict hJI) where
  slice t := φ.slice ⟨t, hJI t.2⟩
  map_kernel _ _ hst x := φ.map_kernel _ _ hst x

@[simp] theorem restrict_slice (φ : FlowIsometry F G) {J : Set ℝ} (hJI : J ⊆ I) (t : J) :
    (φ.restrict hJI).slice t = φ.slice ⟨t, hJI t.2⟩ := rfl

theorem restrict_refl (F : MetricFlow.{u} I) {J : Set ℝ} (hJI : J ⊆ I) :
    (refl F).restrict hJI = refl (F.restrict hJI) := by
  ext t x
  rfl

theorem restrict_trans (φ : FlowIsometry F G) (ψ : FlowIsometry G H) {J : Set ℝ} (hJI : J ⊆ I) :
    (φ.trans ψ).restrict hJI = (φ.restrict hJI).trans (ψ.restrict hJI) := by
  ext t x
  rfl

theorem restrict_symm (φ : FlowIsometry F G) {J : Set ℝ} (hJI : J ⊆ I) :
    φ.symm.restrict hJI = (φ.restrict hJI).symm := by
  ext t x
  rfl

/-- Pull back a forward heat flow along a flow isometry. -/
def comapHeatFlow (φ : FlowIsometry F G) (v : G.HeatFlow) : F.HeatFlow where
  value t x := v.value t (φ.slice t x)
  integrable s t hst x := by
    have h := v.integrable s t hst (φ.slice t x)
    rw [← φ.map_kernel] at h
    exact (integrable_map_measure h.aestronglyMeasurable
      (φ.measurable_slice s).aemeasurable).mp h
  reproduction s t hst x := by
    have h := v.integrable s t hst (φ.slice t x)
    rw [← φ.map_kernel] at h
    rw [v.reproduction s t hst (φ.slice t x), ← φ.map_kernel,
      integral_map (φ.measurable_slice s).aemeasurable h.aestronglyMeasurable]

@[simp] theorem comapHeatFlow_value (φ : FlowIsometry F G) (v : G.HeatFlow) (t : I)
    (x : F.Slice t) : (φ.comapHeatFlow v).value t x = v.value t (φ.slice t x) := rfl

/-- Push a conjugate heat flow forward along a flow isometry. -/
def mapConjugateHeatFlow (φ : FlowIsometry F G) (μ : F.ConjugateHeatFlow) :
    G.ConjugateHeatFlow where
  probability t := (μ.probability t).map (φ.slice t)
  reproduction s t hst := by
    ext A hA
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (φ.measurable_slice s) hA,
      μ.reproduction s t hst, Measure.bind_apply ((φ.measurable_slice s) hA)
        (Kernel.aemeasurable _), ProbabilityMeasure.toMeasure_map,
      Measure.bind_apply hA (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ hA) (φ.measurable_slice t)]
    congr 1
    funext x
    rw [← φ.map_kernel, Measure.map_apply (φ.measurable_slice s) hA]

@[simp] theorem mapConjugateHeatFlow_probability (φ : FlowIsometry F G)
    (μ : F.ConjugateHeatFlow) (t : I) :
    ((φ.mapConjugateHeatFlow μ).probability t : Measure (G.Slice t)) =
      (μ.probability t : Measure (F.Slice t)).map (φ.slice t) := by
  simp [mapConjugateHeatFlow]

private theorem isHConcentrated_of (φ : FlowIsometry F G) {H : NNReal}
    (hF : F.IsHConcentrated H) : G.IsHConcentrated H := by
  intro s t hst y₁ y₂
  obtain ⟨x₁, rfl⟩ := (φ.slice t).surjective y₁
  obtain ⟨x₂, rfl⟩ := (φ.slice t).surjective y₂
  rw [← φ.map_kernel, ← φ.map_kernel,
    metricVariance_map_isometry _ _ (φ.slice s).isometry, (φ.slice t).isometry.edist_eq]
  exact hF s t hst x₁ x₂

/-- H-concentration is invariant under flow isometries. -/
theorem isHConcentrated_iff (φ : FlowIsometry F G) (H : NNReal) :
    F.IsHConcentrated H ↔ G.IsHConcentrated H :=
  ⟨φ.isHConcentrated_of, φ.symm.isHConcentrated_of⟩

end FlowIsometry

/-- A flow isometry between flows over `I₁` and `I₂` over a common subset `I' ⊆ I₁ ∩ I₂`
(journal Definition 3.7): a flow isometry between the restrictions. -/
abbrev FlowIsometryOver {I₁ I₂ I' : Set ℝ} (F : MetricFlow.{u} I₁) (G : MetricFlow.{u} I₂)
    (h₁ : I' ⊆ I₁) (h₂ : I' ⊆ I₂) : Type _ :=
  FlowIsometry (F.restrict h₁) (G.restrict h₂)

/-- An almost-everywhere flow isometry (journal Definition 3.7): a flow isometry over a common
subset of times whose complements in both time sets are Lebesgue-null. -/
structure AEFlowIsometry {I₁ I₂ : Set ℝ} (F : MetricFlow.{u} I₁) (G : MetricFlow.{u} I₂) where
  /-- The common set of times. -/
  times : Set ℝ
  /-- The common times lie in the first time set. -/
  subset_left : times ⊆ I₁
  /-- The common times lie in the second time set. -/
  subset_right : times ⊆ I₂
  /-- The first time set differs from the common times by a null set. -/
  null_left : volume (I₁ \ times) = 0
  /-- The second time set differs from the common times by a null set. -/
  null_right : volume (I₂ \ times) = 0
  /-- The flow isometry over the common times. -/
  iso : FlowIsometryOver F G subset_left subset_right

/-- A flow isometric embedding (journal Definition 3.7): for `I₁ ⊆ I₂`, a flow isometry from the
first flow onto the restriction of the second to `I₁`. Its slice maps are isometric
equivalences, so they remain surjective at the times of `I₁`. -/
abbrev FlowIsometricEmbedding {I₁ I₂ : Set ℝ} (F : MetricFlow.{u} I₁) (G : MetricFlow.{u} I₂)
    (h : I₁ ⊆ I₂) : Type _ :=
  FlowIsometry F (G.restrict h)

/-- Restriction to a subset of times is a flow isometric embedding into the original flow. -/
def restrictFlowIsometricEmbedding (F : MetricFlow.{u} I) {J : Set ℝ} (hJI : J ⊆ I) :
    FlowIsometricEmbedding (F.restrict hJI) F hJI :=
  FlowIsometry.refl _

end Bamler.MetricFlow

end
