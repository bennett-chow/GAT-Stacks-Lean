/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportedEndpointSystem
import RicciFlow.Bamler.MetricFlow.EndpointContinuity
/-! # Continuity and support of fixed endpoints in larger extensions -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow.SupportedEndpointSystem
variable {I J : Set ℝ} {F : MetricFlow.{u} I} {H : ℝ≥0} {a : ℝ}
/-- An extension preserving the fixed incoming rows has full support at the endpoint. -/
theorem fullSupport_of_incoming_map (A : SupportedEndpointSystem F a H)
    (P : MetricFlow.{u} J) (hIJ : I ⊆ J) (haJ : a ∈ J)
    (f : FlowIsometricEmbedding F P hIJ)
    (j : A.Slice ≃ᵢ P.Slice ⟨a, haJ⟩)
    (hin : ∀ U z, (A.incoming U z).map j =
      P.kernel ⟨a, haJ⟩ ⟨U.1, hIJ U.1.property⟩ U.property.le (f.slice U.1 z)) :
    P.sliceSupport ⟨a, haJ⟩ = univ := by
  rw [P.sliceSupport_eq_kernel_support ⟨a, haJ⟩
    ⟨A.futureTime.1, hIJ A.futureTime.1.property⟩ A.futureTime.property
    (f.slice A.futureTime.1 A.futurePoint), ← hin A.futureTime A.futurePoint]
  have : (A.incoming A.futureTime A.futurePoint).IsOpenPosMeasure :=
    A.incoming_positive A.futureTime A.futurePoint
  have : ((A.incoming A.futureTime A.futurePoint).map j).IsOpenPosMeasure :=
    j.continuous.isOpenPosMeasure_map j.surjective
  exact Measure.support_eq_univ

/-- Any concentrated extension preserving the fixed incoming rows is universally
future continuous at the endpoint. Its concentration constant may differ from the original. -/
theorem futureContinuous_of_incoming_map (A : SupportedEndpointSystem F a H)
    (P : MetricFlow.{u} J) {HP : ℝ≥0} (hP : P.IsHConcentrated HP)
    (hIJ : I ⊆ J) (haJ : a ∈ J) (f : FlowIsometricEmbedding F P hIJ)
    (j₀ : A.Slice ≃ᵢ P.Slice ⟨a, haJ⟩)
    (hin : ∀ U z, (A.incoming U z).map j₀ =
      P.kernel ⟨a, haJ⟩ ⟨U.1, hIJ U.1.property⟩ U.property.le (f.slice U.1 z)) :
    P.IsFutureContinuousAt ⟨a, haJ⟩ := by
  let T := A.futureTime
  let w := A.futurePoint
  let j (t : I) : F.Slice t ≃ᵢ P.Slice ⟨t, hIJ t.property⟩ := f.slice t
  let Q := P.restrict (show J ∩ Ici a ⊆ J from inter_subset_left)
  let a' : ↥(J ∩ Ici a) := ⟨a, haJ, (show a ≤ a from le_rfl)⟩
  let T' : ↥(J ∩ Ici a) := ⟨T.1, hIJ T.1.property, T.property.le⟩
  obtain ⟨N, hN, hlimT⟩ := A.realizes T
  let s (n : ℕ) : ↥(J ∩ Ici a) :=
    ⟨A.approach (n + N), hIJ (A.approach (n + N)).property, (A.above (n + N)).le⟩
  have hsT (n : ℕ) : s n ≤ T' := hN (n + N) (Nat.le_add_left N n)
  change Q.IsTimeContinuousAt a'
  apply Q.isTimeContinuousAt_of_kernel_gromov_sequence_of_least
    (hP.restrict P inter_subset_left) a' (fun t => t.property.2) T' T.property
    (j T.1 w) s (fun n => A.above (n + N)) hsT
    (A.tendsTo.comp (tendsto_add_atTop_nat N))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlimT w)
    (fun _ => bot_le)
  intro n
  let μ := F.kernelProbability (A.approach (n + N)) T.1 (hsT n) w
  let μP := Q.kernelProbability (s n) T' (hsT n) (j T.1 w)
  let ν := (A.incoming T w).toProbabilityMeasure
  let νP := Q.kernelProbability a' T' T.property.le (j T.1 w)
  have hm : μ.map (j (A.approach (n + N))) = μP := by
    apply ProbabilityMeasure.toMeasure_injective
    exact f.map_kernel (A.approach (n + N)) T.1 (hsT n) w
  have hn : ν.map j₀ = νP := by
    apply ProbabilityMeasure.toMeasure_injective
    exact hin T w
  have hg : ν.map Subtype.val = A.ambient.kernelProbability ⟨a, Or.inl rfl⟩
      ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩ T.property.le (A.futureIso T w) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact A.incoming_map T w
  have hm0 := gromovWassersteinOne_eq_zero_of_isometry_map_eq μ μP
    (j (A.approach (n + N))).isometry hm
  have hn0 := gromovWassersteinOne_eq_zero_of_isometry_map_eq ν νP j₀.isometry hn
  change gromovWassersteinOne μP νP ≤ _
  calc
    gromovWassersteinOne μP νP ≤ gromovWassersteinOne μP μ +
        (gromovWassersteinOne μ ν + gromovWassersteinOne ν νP) :=
      (gromovWassersteinOne_triangle μP μ νP).trans
        (add_le_add_right (gromovWassersteinOne_triangle μ ν νP) _)
    _ = gromovWassersteinOne μ ν := by
      rw [gromovWassersteinOne_comm μP μ, hm0, hn0, zero_add, add_zero]
    _ ≤ wassersteinOnePrimal (μ.map (A.realization (n + N))) (ν.map Subtype.val) := by
      let E : Metric.CommonEmbedding (F.Slice (A.approach (n + N))) A.Slice :=
        ⟨A.ambient.Slice ⟨a, Or.inl rfl⟩, inferInstance, inferInstance, inferInstance,
          inferInstance, inferInstance, A.realization (n + N), Subtype.val,
          A.realization_isometry (n + N), isometry_subtype_coe⟩
      exact gromovWassersteinOne_le_cost μ ν E
    _ = _ := by rw [hg]
end Bamler.MetricFlow.SupportedEndpointSystem
