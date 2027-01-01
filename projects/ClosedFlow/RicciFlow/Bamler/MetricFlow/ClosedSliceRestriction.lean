/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted), Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Support
import RicciFlow.MeasureTheory.Measure.ProbabilitySupport
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Restriction of a metric flow to closed slices

This module holds the single restriction engine of the repository. `restrictCarriedSlices` takes
closed sets `S t ⊆ 𝒳_t` such that every strictly backward row from a point of `S t` is carried by
`S s`, and makes the slices `S t`, with the inherited distances and the actual backward
transition measures, a metric flow. The Gaussian regularization law (Definition 3.1(6)) passes to
the restriction by McShane extension of the Lipschitz test functions.

The other restrictions are defined through it:
* `restrictClosedSlices`: closed slices containing the intrinsic supports
  (`ae_mem_of_sliceSupport_subset`), definitionally `restrictCarriedSlices`
  (`restrictClosedSlices_eq_restrictCarriedSlices`). It cannot shrink a slice at a greatest time;
* `branchFlow` (`SingularBranch`): backward-invariant slices, the same hypothesis in another form
  (`isBackwardInvariant_iff_ae_mem`, `branchFlow_eq_restrictCarriedSlices`);
* `ConjugateHeatFlow.restrictSupport` (`ConjugateSupportPair`) and `supportFlow`
  (`SupportRestriction`).

The transfer of variances, concentration, conjugate heat flows and time continuity to the
restriction is in `ClosedSliceContinuity`.
-/

open MeasureTheory ProbabilityTheory Set Function Filter Metric
open scoped ENNReal NNReal Topology

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} (F : MetricFlow.{u} I)
variable (S : ∀ t : I, Set (F.Slice t)) (hS : ∀ t, IsClosed (S t))

/-! ### Closed slices carrying the backward rows -/

section Carried

variable (hAE : ∀ (s t : I) (hst : s < t) (x : S t), ∀ᵐ y ∂F.kernel s t hst.le x.val, y ∈ S s)

include hS hAE in
private theorem ae_mem_carriedSlice (s t : I) (hst : s ≤ t) (x : S t) :
    ∀ᵐ y ∂F.kernel s t hst x.val, y ∈ S s := by
  rcases lt_or_eq_of_le hst with hlt | rfl
  · exact hAE s t hlt x
  · rw [F.kernel_refl, Kernel.id_apply]
    exact (ae_dirac_iff (hS s).measurableSet).mpr x.property

/-- The original transition kernel with domain and values restricted to the closed slices. -/
private noncomputable def carriedSliceKernel (s t : I) (hst : s ≤ t) : Kernel (S t) (S s) :=
  ((F.kernel s t hst).comap Subtype.val measurable_subtype_coe).comapRight
    (MeasurableEmbedding.subtype_coe (hS s).measurableSet)

private instance carriedSliceKernel_isFiniteKernel (s t : I) (hst : s ≤ t) :
    IsFiniteKernel (F.carriedSliceKernel S hS s t hst) := by
  unfold carriedSliceKernel
  infer_instance

include hAE in
private theorem carriedSliceKernel_isMarkovKernel (s t : I) (hst : s ≤ t) :
    IsMarkovKernel (F.carriedSliceKernel S hS s t hst) := by
  apply Kernel.IsMarkovKernel.comapRight
  intro x
  change F.kernel s t hst x.val (Set.range Subtype.val) = 1
  rw [Subtype.range_coe]
  exact (prob_compl_eq_zero_iff (hS s).measurableSet).mp
    (mem_ae_iff.mp (F.ae_mem_carriedSlice S hS hAE s t hst x))

include hAE in
private theorem map_carriedSliceKernel (s t : I) (hst : s ≤ t) (x : S t) :
    (F.carriedSliceKernel S hS s t hst x).map Subtype.val = F.kernel s t hst x.val := by
  change ((F.kernel s t hst x.val).comap Subtype.val).map Subtype.val = _
  rw [map_comap_subtype_coe (hS s).measurableSet]
  exact Measure.restrict_eq_self_of_ae_mem (F.ae_mem_carriedSlice S hS hAE s t hst x)

include hAE in
private theorem carriedSliceKernel_map (s t : I) (hst : s ≤ t) :
    (F.carriedSliceKernel S hS s t hst).map Subtype.val =
      (F.kernel s t hst).comap Subtype.val measurable_subtype_coe := by
  apply Kernel.ext
  intro x
  rw [Kernel.map_apply _ measurable_subtype_coe, Kernel.comap_apply]
  exact F.map_carriedSliceKernel S hS hAE s t hst x

include hAE in
private theorem carriedSliceKernel_refl (t : I) :
    F.carriedSliceKernel S hS t t le_rfl = Kernel.id := by
  apply Kernel.ext
  intro x
  apply (MeasurableEmbedding.subtype_coe (hS t).measurableSet).map_injective
  rw [F.map_carriedSliceKernel S hS hAE, F.kernel_refl, Kernel.id_apply, Kernel.id_apply,
    Measure.map_dirac' measurable_subtype_coe]

include hAE in
private theorem carriedSliceKernel_comp (r s t : I) (hrs : r ≤ s) (hst : s ≤ t) :
    (F.carriedSliceKernel S hS r s hrs) ∘ₖ (F.carriedSliceKernel S hS s t hst) =
      F.carriedSliceKernel S hS r t (hrs.trans hst) := by
  have heq :
      ((F.carriedSliceKernel S hS r s hrs) ∘ₖ (F.carriedSliceKernel S hS s t hst)).map
          Subtype.val =
        (F.carriedSliceKernel S hS r t (hrs.trans hst)).map Subtype.val := by
    rw [Kernel.map_comp, F.carriedSliceKernel_map S hS hAE, ← Kernel.comp_map,
      F.carriedSliceKernel_map S hS hAE, ← Kernel.comp_deterministic_eq_comap,
      ← Kernel.comp_assoc, F.kernel_comp, Kernel.comp_deterministic_eq_comap,
      F.carriedSliceKernel_map S hS hAE]
  apply Kernel.ext
  intro x
  apply (MeasurableEmbedding.subtype_coe (hS r).measurableSet).map_injective
  simpa only [Kernel.map_apply _ measurable_subtype_coe] using congrArg (fun κ => κ x) heq

include hS in
private theorem extend_carriedSlice_gaussian_test (s : I) (T : ℝ≥0)
    (v : S s → ℝ) (hv : Measurable v)
    (hb : ∀ y, v y ∈ Icc (0 : ℝ) 1)
    (hi : 0 < T → ∃ f : S s → ℝ,
      LipschitzWith (NNReal.sqrt T)⁻¹ f ∧ ∀ y, v y = gaussianProfile (f y)) :
    ∃ w : F.Slice s → ℝ, Measurable w ∧ (∀ y, w y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y : S s, w y.val = v y) ∧
      (0 < T → ∃ f : F.Slice s → ℝ,
        LipschitzWith (NNReal.sqrt T)⁻¹ f ∧ ∀ y, w y = gaussianProfile (f y)) := by
  classical
  by_cases hT : 0 < T
  · obtain ⟨f, hf, hfv⟩ := hi hT
    let f₀ : F.Slice s → ℝ := Function.extend Subtype.val f (fun _ => 0)
    have he (y : S s) : f₀ y.val = f y :=
      Subtype.coe_injective.extend_apply _ _ _
    have hl : LipschitzOnWith (NNReal.sqrt T)⁻¹ f₀ (S s) := by
      intro x hx y hy
      simpa only [he ⟨x, hx⟩, he ⟨y, hy⟩, Subtype.edist_eq] using hf ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨g, hg, hfg⟩ := hl.extend_real
    refine ⟨gaussianProfile ∘ g, (continuous_gaussianProfile.comp hg.continuous).measurable,
      fun y => ⟨(gaussianProfile_mem_Ioo (g y)).1.le,
        (gaussianProfile_mem_Ioo (g y)).2.le⟩, ?_, fun _ => ⟨g, hg, fun _ => rfl⟩⟩
    intro y
    change gaussianProfile (g y.val) = v y
    rw [← hfg y.property, he, hfv]
  · let w := Function.extend Subtype.val v (fun _ : F.Slice s => (0 : ℝ))
    have he (y : S s) : w y.val = v y :=
      Subtype.coe_injective.extend_apply _ _ _
    refine ⟨w, (MeasurableEmbedding.subtype_coe
      (hS s).measurableSet).measurable_extend hv measurable_const,
      ?_, he, fun h => False.elim (hT h)⟩
    intro y
    by_cases hy : y ∈ S s
    · simpa only [he ⟨y, hy⟩] using hb ⟨y, hy⟩
    · have hn : ¬ ∃ x : S s, x.val = y := by
        rintro ⟨x, rfl⟩
        exact hy x.property
      simp only [w, Function.extend_apply' _ _ _ hn]
      exact ⟨le_rfl, zero_le_one⟩

include hAE in
private theorem carriedSliceKernel_gaussian_regularization (s t : I) (hst : s < t) (T : ℝ≥0)
    (v : S s → ℝ) (hv : Measurable v)
    (hb : ∀ y, v y ∈ Icc (0 : ℝ) 1)
    (hi : 0 < T → ∃ f : S s → ℝ,
      LipschitzWith (NNReal.sqrt T)⁻¹ f ∧ ∀ y, v y = gaussianProfile (f y)) :
    (∃ c : ℝ, ∀ x, (∫ y, v y ∂F.carriedSliceKernel S hS s t hst.le x) = c) ∨
      ∃ f : S t → ℝ,
        LipschitzWith (NNReal.sqrt (Real.toNNReal ((t : ℝ) - (s : ℝ)) + T))⁻¹ f ∧
        ∀ x, (∫ y, v y ∂F.carriedSliceKernel S hS s t hst.le x) = gaussianProfile (f x) := by
  obtain ⟨w, hw, hwb, he, hwi⟩ := F.extend_carriedSlice_gaussian_test S hS s T v hv hb hi
  have hint (x : S t) :
      (∫ y, w y ∂F.kernel s t hst.le x.val) =
        ∫ y, v y ∂F.carriedSliceKernel S hS s t hst.le x := by
    rw [← F.map_carriedSliceKernel S hS hAE s t hst.le x,
      (MeasurableEmbedding.subtype_coe (hS s).measurableSet).integral_map]
    simp only [he]
  rcases F.gaussian_regularization s t hst T w hw hwb hwi with hc | hf
  · obtain ⟨c, hc⟩ := hc
    exact Or.inl ⟨c, fun x => (hint x).symm.trans (hc x.val)⟩
  · obtain ⟨f, hf, hfe⟩ := hf
    refine Or.inr ⟨f ∘ Subtype.val, ?_, fun x => (hint x).symm.trans (hfe x.val)⟩
    simpa only [mul_one] using hf.comp (isometry_subtype_coe.lipschitzWith)

/-- **Restriction to closed slices carrying the backward rows.** If `S t ⊆ 𝒳_t` is closed for
every time and every strictly backward row from a point of `S t` is carried by `S s`, then the
slices `S t`, with the inherited distances and the original rows, form a metric flow. Unlike
`restrictClosedSlices` (hypothesis `sliceSupport t ⊆ S t`), the slice at a greatest time may be
shrunk. `restrictClosedSlices` below and `branchFlow` of `SingularBranch` are defined through it
(`restrictClosedSlices_eq_restrictCarriedSlices`, `branchFlow_eq_restrictCarriedSlices`). -/
noncomputable def restrictCarriedSlices : MetricFlow.{u} I where
  Slice t := S t
  metric _ := inferInstance
  complete t := (hS t).isComplete.completeSpace_coe
  separable _ := inferInstance
  measurableSpace _ := inferInstance
  borelSpace _ := inferInstance
  kernel := F.carriedSliceKernel S hS
  markov := F.carriedSliceKernel_isMarkovKernel S hS hAE
  kernel_refl := F.carriedSliceKernel_refl S hS hAE
  kernel_comp := F.carriedSliceKernel_comp S hS hAE
  gaussian_regularization := F.carriedSliceKernel_gaussian_regularization S hS hAE

/-- The inclusion recovers the original backward row, including at equal times. -/
theorem restrictCarriedSlices_map_kernel (s t : I) (hst : s ≤ t)
    (x : (F.restrictCarriedSlices S hS hAE).Slice t) :
    ((F.restrictCarriedSlices S hS hAE).kernel s t hst x).map Subtype.val =
      F.kernel s t hst x.val :=
  F.map_carriedSliceKernel S hS hAE s t hst x

/-- The inclusion commutes with the backward evolution of a measure on a restricted slice. -/
theorem restrictCarriedSlices_map_comp (s t : I) (hst : s ≤ t)
    (ν : Measure ((F.restrictCarriedSlices S hS hAE).Slice t)) :
    ((F.restrictCarriedSlices S hS hAE).kernel s t hst ∘ₘ ν).map Subtype.val =
      F.kernel s t hst ∘ₘ ν.map Subtype.val := by
  have h (ν : Measure (S t)) :
      (F.carriedSliceKernel S hS s t hst ∘ₘ ν).map (Subtype.val : S s → F.Slice s) =
        F.kernel s t hst ∘ₘ ν.map Subtype.val := by
    rw [Measure.map_comp _ _ measurable_subtype_coe, F.carriedSliceKernel_map S hS hAE,
      ← Kernel.comp_deterministic_eq_comap,
      ← Measure.comp_assoc, Measure.deterministic_comp_eq_map]
  exact h ν

/-- The inclusion of a restricted slice into the original slice preserves distances. -/
theorem restrictCarriedSlices_isometry (t : I) :
    Isometry (fun x : (F.restrictCarriedSlices S hS hAE).Slice t => (x.val : F.Slice t)) :=
  isometry_subtype_coe

/-- The inclusion of a restricted slice into the original slice is a measurable embedding. -/
theorem restrictCarriedSlices_measurableEmbedding (t : I) :
    MeasurableEmbedding
      (fun x : (F.restrictCarriedSlices S hS hAE).Slice t => (x.val : F.Slice t)) :=
  MeasurableEmbedding.subtype_coe (hS t).measurableSet

/-- At a time whose restricted slice is the intrinsic support, every strictly backward restricted
row has full support. -/
private theorem carriedSliceKernel_support (s t : I) (hst : s < t)
    (hs : S s = F.sliceSupport s) (x : S t) :
    (F.carriedSliceKernel S hS s t hst.le x).support = univ := by
  have heq := hs.trans (F.sliceSupport_eq_kernel_support s t hst x.val)
  change ((F.kernel s t hst.le x.val).comap
    (Subtype.val : S s → F.Slice s)).support = univ
  generalize hμ : F.kernel s t hst.le x.val = μ at heq ⊢
  have hprob : IsProbabilityMeasure μ := hμ ▸ inferInstance
  rw [heq]
  let ν : ProbabilityMeasure (F.Slice s) := ⟨μ, hprob⟩
  exact Measure.support_eq_univ (μ := (ν.onSupport :
    Measure (ν : Measure (F.Slice s)).support))

end Carried

/-! ### Closed slices containing the intrinsic supports -/

/-- If the closed slices contain the intrinsic supports, every strictly backward row is carried by
them: the hypothesis of `restrictClosedSlices` gives that of `restrictCarriedSlices`. -/
theorem ae_mem_of_sliceSupport_subset (hSupport : ∀ t, F.sliceSupport t ⊆ S t) (s t : I)
    (hst : s < t) (x : S t) : ∀ᵐ y ∂F.kernel s t hst.le x.val, y ∈ S s := by
  filter_upwards [mem_ae_iff.mpr (F.kernel_sliceSupport_compl s t hst x.val)] with y hy
  exact hSupport s hy

variable (hSupport : ∀ t, F.sliceSupport t ⊆ S t)

/-- Restrict to closed slices containing the intrinsic supports, with the inherited
distances and actual backward transition measures. This is `restrictCarriedSlices`. -/
noncomputable def restrictClosedSlices : MetricFlow.{u} I :=
  F.restrictCarriedSlices S hS (F.ae_mem_of_sliceSupport_subset S hSupport)

/-- **`restrictClosedSlices` is definitionally the special case of `restrictCarriedSlices`** whose
slices contain the intrinsic supports. -/
theorem restrictClosedSlices_eq_restrictCarriedSlices :
    F.restrictClosedSlices S hS hSupport =
      F.restrictCarriedSlices S hS (F.ae_mem_of_sliceSupport_subset S hSupport) :=
  rfl

/-- The inclusion preserves every spatial distance. It need not be surjective. -/
theorem restrictClosedSlices_isometry (t : I) :
    Isometry (Subtype.val : (F.restrictClosedSlices S hS hSupport).Slice t → F.Slice t) :=
  isometry_subtype_coe

include hS in
/-- The canonical inclusion is a measurable embedding. -/
theorem restrictClosedSlices_measurableEmbedding (t : I) :
    MeasurableEmbedding
      (Subtype.val : (F.restrictClosedSlices S hS hSupport).Slice t → F.Slice t) :=
  MeasurableEmbedding.subtype_coe (hS t).measurableSet

/-- Inclusion recovers the original backward transition measure. -/
theorem restrictClosedSlices_map_kernel (s t : I) (hst : s ≤ t)
    (x : (F.restrictClosedSlices S hS hSupport).Slice t) :
    ((F.restrictClosedSlices S hS hSupport).kernel s t hst x).map Subtype.val =
      F.kernel s t hst x.val :=
  F.restrictCarriedSlices_map_kernel S hS _ s t hst x

/-- Inclusion commutes with evolution of an arbitrary measure on a support slice. -/
theorem restrictClosedSlices_map_comp (s t : I) (hst : s ≤ t)
    (μ : Measure ((F.restrictClosedSlices S hS hSupport).Slice t)) :
    ((F.restrictClosedSlices S hS hSupport).kernel s t hst ∘ₘ μ).map Subtype.val =
      F.kernel s t hst ∘ₘ μ.map Subtype.val :=
  F.restrictCarriedSlices_map_comp S hS _ s t hst μ

/-- A restricted slice equal to the original intrinsic support has full intrinsic
support in the new flow, independently of the choices at other times. -/
theorem restrictClosedSlices_sliceSupport (s : I) (hs : S s = F.sliceSupport s) :
    (F.restrictClosedSlices S hS hSupport).sliceSupport s = univ := by
  apply Set.eq_univ_of_forall
  intro x
  simp only [sliceSupport, mem_iInter]
  intro t hst y
  change x ∈ (F.carriedSliceKernel S hS s t hst.le y).support
  rw [F.carriedSliceKernel_support S hS s t hst hs y]
  exact mem_univ x

end Bamler.MetricFlow
