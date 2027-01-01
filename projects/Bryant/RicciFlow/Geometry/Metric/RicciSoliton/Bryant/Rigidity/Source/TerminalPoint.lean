/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.ClosedFlow

/-! # Realizing a distinguished conjugate flow at an abstract terminal point

BCDMZ Definition 1.1 uses the negative-time limit pair of pointed blow-ups, writing
its distinguished conjugate probabilities as backward kernels from a terminal point.
This construction justifies that notation without an assumption about geometry
at the terminal time. The closed time domain keeps the original negative slices.
At time zero it uses a copy of the slice at −1, and every point of that copy has
the prescribed backward probabilities. Reproduction is the conjugate heat law.
-/

noncomputable section
open Set MeasureTheory ProbabilityTheory Bamler
open scoped ENNReal NNReal
namespace BryantBlueprint.TerminalPresentation
universe u

/-- Only the carrier of the terminal slice is borrowed from time −1. -/
def index (t : Iic (0 : ℝ)) : Iio (0 : ℝ) :=
  if ht : (t : ℝ) < 0 then ⟨t, ht⟩ else ⟨-1, by norm_num⟩

@[simp] theorem index_coe {t : Iic (0 : ℝ)} (ht : (t : ℝ) < 0) :
    (index t : ℝ) = t := by simp [index, ht]

/-- A strictly negative time in the domain with a terminal endpoint. -/
def pastTime (t : Iio (0 : ℝ)) : Iic (0 : ℝ) := ⟨t, (show (t : ℝ) < 0 from t.2).le⟩

theorem negative_index (t : Iio (0 : ℝ)) : index (pastTime t) = t :=
  Subtype.ext (index_coe (t := pastTime t) t.property)

private theorem index_mono {s t : Iic (0 : ℝ)} (hst : s ≤ t) (ht : (t : ℝ) < 0) :
    index s ≤ index t := by
  have hs : (s : ℝ) < 0 := lt_of_le_of_lt hst ht
  change (index s : ℝ) ≤ (index t : ℝ)
  rwa [index_coe hs, index_coe ht]

variable (F : MetricFlow.{u} (Iio (0 : ℝ))) (μ : F.ConjugateHeatFlow)

/-- Backward transition rows to a negative slice, with the given terminal probability. -/
def kernel (s t : Iic (0 : ℝ)) (hst : s ≤ t) : Kernel (F.Slice (index t)) (F.Slice (index s)) :=
  if ht : (t : ℝ) < 0 then F.kernel (index s) (index t) (index_mono hst ht)
  else if hs : (s : ℝ) < 0 then Kernel.const _ (μ.probability (index s))
  else F.kernel (index s) (index t) (by simp [index, hs, ht])

private theorem kernel_refl (t : Iic (0 : ℝ)) : kernel F μ t t le_rfl = Kernel.id := by
  by_cases ht : (t : ℝ) < 0 <;> simp [kernel, ht, F.kernel_refl]

private theorem kernel_comp (r s t : Iic (0 : ℝ)) (hrs : r ≤ s) (hst : s ≤ t) :
    kernel F μ r s hrs ∘ₖ kernel F μ s t hst = kernel F μ r t (hrs.trans hst) := by
  by_cases ht : (t : ℝ) < 0
  · have hs : (s : ℝ) < 0 := lt_of_le_of_lt hst ht
    simp only [kernel, hs, ht, ↓reduceDIte, F.kernel_comp]
  by_cases hs : (s : ℝ) < 0
  · have hr : (r : ℝ) < 0 := lt_of_le_of_lt hrs hs
    simp only [kernel, hr, hs, ht, ↓reduceDIte, Kernel.comp_const]
    rw [← μ.reproduction]
  · have hst' : s = t := Subtype.ext (le_antisymm hst ((show (t : ℝ) ≤ 0 from t.2).trans
      (not_lt.mp hs)))
    subst t
    rw [kernel_refl, Kernel.comp_id]

/-- The extension has precisely the given metric and transitions in the past, and lives
in the same universe. A transition into time zero is constant as a function of its
starting point, so it satisfies the constant-output clause of Gaussian regularization. -/
def flow : MetricFlow.{u} (Iic (0 : ℝ)) where
  Slice t := F.Slice (index t)
  metric t := F.metric (index t)
  complete t := F.complete (index t)
  separable t := F.separable (index t)
  measurableSpace t := F.measurableSpace (index t)
  borelSpace t := F.borelSpace (index t)
  kernel := kernel F μ
  markov s t hst := by
    unfold kernel
    split
    · infer_instance
    · split <;> infer_instance
  kernel_refl := kernel_refl F μ
  kernel_comp := kernel_comp F μ
  gaussian_regularization s t hst T u hu hb hi := by
    have hs : (s : ℝ) < 0 := lt_of_lt_of_le hst t.2
    by_cases ht : (t : ℝ) < 0
    · have hij : index s < index t := by
        change (index s : ℝ) < (index t : ℝ)
        rwa [index_coe hs, index_coe ht]
      simpa only [kernel, ht, ↓reduceDIte, index_coe hs, index_coe ht] using
        F.gaussian_regularization (index s) (index t) hij T u hu hb hi
    · left
      exact ⟨∫ y, u y ∂(μ.probability (index s)),
        fun _ => by simp [kernel, ht, hs, Kernel.const_apply]⟩

/-- Negative-time slices and both transition kernels use the original metrics. -/
theorem flow_kernel_negative {s t : Iic (0 : ℝ)} (hst : s ≤ t) (ht : (t : ℝ) < 0) :
    (flow F μ).kernel s t hst = F.kernel (index s) (index t) (index_mono hst ht) := by
  change kernel F μ s t hst = _
  simp [kernel, ht]

/-- A single terminal point realizes all the original distinguished probabilities.
A proof of `negative_index` identifies the displayed indices with the original times. -/
theorem exists_terminal_point : ∃ p : (flow F μ).Slice ⟨0, self_mem_Iic⟩,
    ∀ t : Iio (0 : ℝ), (flow F μ).kernel (pastTime t) ⟨0, self_mem_Iic⟩ (pastTime t).2 p =
      (μ.probability (index (pastTime t))).toMeasure := by
  obtain ⟨p⟩ := (μ.probability (index ⟨0, self_mem_Iic⟩)).nonempty
  refine ⟨p, fun t => ?_⟩
  change kernel F μ (pastTime t) ⟨0, self_mem_Iic⟩ (pastTime t).2 p = _
  simp [kernel, show (pastTime t : ℝ) < 0 from t.2, Kernel.const_apply]

/-- The construction applies to the distinguished probabilities of the actual complete
negative-time limit pair in the definition of a singularity model. -/
theorem exists_terminal_point_of_pair (P : MetricFlowPair.{u} (Iio (0 : ℝ)))
    (h : Iio (0 : ℝ) ⊆ P.times) :
    let G := flow (P.flow.restrict h) (P.conjugate.restrict P.flow h)
    ∃ p : G.Slice ⟨0, self_mem_Iic⟩, ∀ t : Iio (0 : ℝ),
      G.kernel (pastTime t) ⟨0, self_mem_Iic⟩ (pastTime t).2 p =
        (P.conjugate.probability ⟨index (pastTime t), h (index (pastTime t)).2⟩).toMeasure :=
  exists_terminal_point (P.flow.restrict h) (P.conjugate.restrict P.flow h)

end BryantBlueprint.TerminalPresentation
