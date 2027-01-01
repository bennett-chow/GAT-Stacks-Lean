/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import ScalarLimit
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Return to the smooth volume on the entire regular locus

The embedding p has full-measure image. The required absolute continuity
is only in the direction from the physical measure to the image measure.
No lower bound on a global Jacobian is required.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace MMPCheck

variable {M V : Type*} [MeasurableSpace M] [TopologicalSpace V] [T2Space V] [MeasurableSpace V]
    [OpensMeasurableSpace V] {μ : Measure V} [IsFiniteMeasureOnCompacts μ]
    {σ : Measure M} {p : M → V}

/-- The initial predicate in the original gauge, with any specified
smooth physical measure μ. Only the constant term of the gauge affects
the limiting representative. -/
theorem scalar_return_to_regular {φ : ℝ → V → ℝ} {u A B : V → ℝ}
    {b T d D c Du DA : ℝ} (hb : 0 < b) (hT : 2 * b < T)
    (hp : MeasurableEmbedding p) (hμ : μ ≪ σ.map p)
    (hc : ∀ y, ConcaveOn ℝ (Ioo 0 T) (fun t => φ t (p y) - d * t * Real.log t))
    (hs : ∀ y, |φ b (p y)| ≤ D ∧ |φ (2 * b) (p y)| ≤ D)
    (ht : ∀ᵐ y ∂σ, Tendsto (fun t => φ t (p y)) (𝓝[>] 0) (𝓝 (u (p y) + c)))
    (hφ : ∀ t ∈ Ioo 0 T, Continuous (φ t))
    (hu : UpperSemicontinuous u) (hu' : ∀ x, |u x| ≤ Du)
    (hA : Continuous A) (hA' : ∀ x, |A x| ≤ DA) (hB : Continuous B) :
    UpperSemicontinuous (fun x => u x + c + A x) ∧
    (∃ K : ℝ, ∀ x, |u x + c + A x| ≤ K) ∧
    ∀ C : Set V, IsCompact C →
      Tendsto (fun t => eLpNorm ((fun x => φ t x + A x + t * B x) -
        (fun x => u x + c + A x)) 1 (μ.restrict C)) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨(hu.add upperSemicontinuous_const).add hA.upperSemicontinuous,
    ⟨Du + |c| + DA, fun x => (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (hu' x) le_rfl)) (hA' x))⟩, ?_⟩
  intro C hC
  let : IsFiniteMeasure (μ.restrict C) :=
    isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  let k := (-D - d * (2 * b) * Real.log (2 * b) - (D - d * b * Real.log b)) / b
  have hm : ∀ᵐ x ∂μ, MonotoneOn (fun t => φ t x - scalarShift d k t) (Ioc 0 b) := by
    refine hμ.ae_le ((hp.ae_map_iff (μ := σ)
      (p := fun x => MonotoneOn (fun t => φ t x - scalarShift d k t) (Ioc 0 b))).mpr ?_)
    exact Eventually.of_forall fun y =>
      scalar_monotone_of_concavity hb hT (hc y) (hs y).1 (hs y).2
  have hl : ∀ᵐ x ∂μ, Tendsto (fun t => φ t x) (𝓝[>] 0) (𝓝 (u x + c)) := by
    exact hμ.ae_le ((hp.ae_map_iff (μ := σ)
      (p := fun x => Tendsto (fun t => φ t x) (𝓝[>] 0) (𝓝 (u x + c)))).mpr ht)
  have hi (t : ℝ) (ht' : t ∈ Ioc 0 b) : Integrable (φ t) (μ.restrict C) :=
    (hφ t ⟨ht'.1, ht'.2.trans_lt (by linarith)⟩).continuousOn.integrableOn_compact hC
  have huC : Integrable u (μ.restrict C) :=
    Integrable.of_bound hu.measurable.aestronglyMeasurable Du
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hu' x)
  exact scalar_trace_gauge hb (ae_restrict_of_ae hm) hi
    (huC.add (integrable_const c)) (ae_restrict_of_ae hl) A B
    (hB.continuousOn.integrableOn_compact hC)

end MMPCheck
