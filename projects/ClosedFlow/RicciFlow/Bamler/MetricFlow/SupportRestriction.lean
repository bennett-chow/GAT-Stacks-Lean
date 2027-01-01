/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ClosedSliceRestriction

/-!
# Restriction of a metric flow to its intrinsic support

The support is the existing intersection of future kernel supports. In particular,
when there is no actual future point this construction retains the entire slice.
-/

open MeasureTheory ProbabilityTheory Set Function Filter Metric
open scoped ENNReal NNReal Topology

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} (F : MetricFlow.{u} I)

/-- The original transition kernel, with both its domain and its values restricted
to the intrinsic supports. -/
noncomputable def supportKernel (s t : I) (hst : s ≤ t) :
    Kernel (F.sliceSupport t) (F.sliceSupport s) :=
  ((F.kernel s t hst).comap Subtype.val measurable_subtype_coe).comapRight
    (MeasurableEmbedding.subtype_coe (F.isClosed_sliceSupport s).measurableSet)

instance supportKernel_isMarkovKernel (s t : I) (hst : s ≤ t) :
    IsMarkovKernel (F.supportKernel s t hst) :=
  (F.restrictClosedSlices F.sliceSupport F.isClosed_sliceSupport
    (fun _ => Subset.rfl)).markov s t hst

/-- The support inclusion recovers the original row, including at equal times. -/
theorem map_supportKernel (s t : I) (hst : s ≤ t) (x : F.sliceSupport t) :
    (F.supportKernel s t hst x).map Subtype.val = F.kernel s t hst x.val :=
  F.restrictClosedSlices_map_kernel F.sliceSupport F.isClosed_sliceSupport
    (fun _ => Subset.rfl) s t hst x

/-- Equal-time support kernels are the actual subtype Dirac kernels. -/
theorem supportKernel_refl (t : I) : F.supportKernel t t le_rfl = Kernel.id :=
  (F.restrictClosedSlices F.sliceSupport F.isClosed_sliceSupport
    (fun _ => Subset.rfl)).kernel_refl t

/-- The restricted kernels reproduce with no extra nonemptiness assumption. -/
theorem supportKernel_comp (r s t : I) (hrs : r ≤ s) (hst : s ≤ t) :
    (F.supportKernel r s hrs) ∘ₖ (F.supportKernel s t hst) =
      F.supportKernel r t (hrs.trans hst) :=
  (F.restrictClosedSlices F.sliceSupport F.isClosed_sliceSupport
    (fun _ => Subset.rfl)).kernel_comp r s t hrs hst

/-- Gaussian regularization is preserved with exactly the original time factor
and constant-output alternative. -/
theorem supportKernel_gaussian_regularization (s t : I) (hst : s < t) (T : ℝ≥0)
    (v : F.sliceSupport s → ℝ) (hv : Measurable v)
    (hb : ∀ y, v y ∈ Icc (0 : ℝ) 1)
    (hi : 0 < T → ∃ f : F.sliceSupport s → ℝ,
      LipschitzWith (NNReal.sqrt T)⁻¹ f ∧ ∀ y, v y = gaussianProfile (f y)) :
    (∃ c : ℝ, ∀ x, (∫ y, v y ∂F.supportKernel s t hst.le x) = c) ∨
      ∃ f : F.sliceSupport t → ℝ,
        LipschitzWith (NNReal.sqrt (Real.toNNReal ((t : ℝ) - (s : ℝ)) + T))⁻¹ f ∧
        ∀ x, (∫ y, v y ∂F.supportKernel s t hst.le x) = gaussianProfile (f x) :=
  (F.restrictClosedSlices F.sliceSupport F.isClosed_sliceSupport
    (fun _ => Subset.rfl)).gaussian_regularization s t hst T v hv hb hi

/-- The actual metric flow on the intrinsic support, with inherited distances. -/
noncomputable def supportFlow : MetricFlow.{u} I :=
  F.restrictClosedSlices F.sliceSupport F.isClosed_sliceSupport (fun _ => Subset.rfl)

/-- The inclusion preserves every spatial distance. It need not be surjective. -/
theorem supportFlow_isometry (t : I) :
    Isometry (Subtype.val : F.supportFlow.Slice t → F.Slice t) :=
  isometry_subtype_coe

/-- The canonical inclusion is a measurable embedding. -/
theorem supportFlow_measurableEmbedding (t : I) :
    MeasurableEmbedding (Subtype.val : F.supportFlow.Slice t → F.Slice t) :=
  MeasurableEmbedding.subtype_coe (F.isClosed_sliceSupport t).measurableSet

/-- The support flow has precisely the original backward transition measures. -/
theorem supportFlow_map_kernel (s t : I) (hst : s ≤ t) (x : F.supportFlow.Slice t) :
    (F.supportFlow.kernel s t hst x).map Subtype.val = F.kernel s t hst x.val :=
  F.map_supportKernel s t hst x

/-- Inclusion commutes with evolution of an arbitrary measure on a support slice. -/
theorem supportFlow_map_comp (s t : I) (hst : s ≤ t)
    (μ : Measure (F.supportFlow.Slice t)) :
    (F.supportFlow.kernel s t hst ∘ₘ μ).map Subtype.val =
      F.kernel s t hst ∘ₘ μ.map Subtype.val :=
  F.restrictClosedSlices_map_comp F.sliceSupport F.isClosed_sliceSupport
    (fun _ => Subset.rfl) s t hst μ

/-- In the absence of any actual future point the intersection support is the
whole slice, even when the time is not greatest in the time domain. -/
theorem sliceSupport_eq_univ_of_no_future_point (s : I)
    (hs : ¬ ∃ t : I, s < t ∧ Nonempty (F.Slice t)) : F.sliceSupport s = univ := by
  apply Set.eq_univ_of_forall
  intro x
  simp only [sliceSupport, mem_iInter]
  intro t hst y
  exact False.elim (hs ⟨t, hst, ⟨y⟩⟩)

/-- Restricting to intrinsic support preserves exactly which slices are nonempty. -/
theorem supportFlow_nonempty_iff (s : I) :
    Nonempty (F.supportFlow.Slice s) ↔ Nonempty (F.Slice s) := by
  constructor
  · rintro ⟨x⟩
    exact ⟨x.val⟩
  · intro h
    change Nonempty (F.sliceSupport s)
    by_cases hf : ∃ t : I, s < t ∧ Nonempty (F.Slice t)
    · obtain ⟨t, hst, ⟨x⟩⟩ := hf
      rw [F.sliceSupport_eq_kernel_support s t hst x]
      exact (F.kernel s t hst.le x).nonempty_support (by
        intro hz
        have := measure_univ (μ := F.kernel s t hst.le x)
        simp [hz] at this) |>.to_subtype
    · rw [F.sliceSupport_eq_univ_of_no_future_point s hf]
      obtain ⟨x⟩ := h
      exact ⟨⟨x, mem_univ x⟩⟩

/-- The constructed support flow has full intrinsic support at every time. -/
theorem supportFlow_sliceSupport (s : I) : F.supportFlow.sliceSupport s = univ :=
  F.restrictClosedSlices_sliceSupport F.sliceSupport F.isClosed_sliceSupport
    (fun _ => Subset.rfl) s rfl

end Bamler.MetricFlow
