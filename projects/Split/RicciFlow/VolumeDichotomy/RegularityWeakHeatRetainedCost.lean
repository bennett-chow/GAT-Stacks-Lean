/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatRetainedDerivative

/-! # Common time cost and the tested retained identity for the actual spatial family -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- The costs of all actual gaps are summable for one integrable time cost.
The integral is over the endpoints of the same gap, with no multiplicity. -/
theorem timeGapEndpointPairs_summable_integrated_cost
    {S : Set ℝ} (hS : IsCompact S) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hsub : S ⊆ Icc a b)
    {w : ℝ → ℝ} (hw : IntegrableOn w (Icc a b)) :
    Summable (fun p : timeGapEndpointPairs S => ∫ t in p.1.1..p.1.2, w t) := by
  have : Countable (timeGapEndpointPairs S) := (timeGapEndpointPairs_countable hS).to_subtype
  have hUnion : (⋃ p : timeGapEndpointPairs S, Ioo p.1.1 p.1.2) = Icc a b \ S := by
    rw [iUnion_subtype, ← timeGapEndpointPairs_cover_of_subset hS ha hb hsub]
  have hi : IntegrableOn w (⋃ p : timeGapEndpointPairs S, Ioo p.1.1 p.1.2) := by
    rw [hUnion]
    exact hw.mono_set sdiff_subset
  have hp := (timeGapEndpointPairs_pairwiseDisjoint hS).subtype _ _
  have hs := (hasSum_integral_iUnion (fun _ => measurableSet_Ioo) hp hi).summable
  apply hs.congr
  intro p
  rw [intervalIntegral.integral_of_le p.2.2.2.1.le,integral_Ioc_eq_integral_Ioo]

/-- For compactly supported smooth slices and bounded actual derivatives on
the retained times, one integrable time majorant for the spatial absolute
increments gives the weak identity. The source integral on retained slices
can be evaluated separately by the fixed-volume adjoint formula. -/
theorem retained_spatial_pairing_identity_of_common_gap_cost
    {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X]
    (μ : Measure X) [SFinite μ] [IsFiniteMeasureOnCompacts μ] {S : Set ℝ} (hS : IsCompact S)
    {K : Set X} (hK : IsCompact K) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b)
    (hsub : S ⊆ Icc a b) (F : ℝ → X → ℝ) (hs : ∀ t ∈ S, Continuous (F t))
    (hz : ∀ t ∈ S, ∀ x ∉ K, F t x = 0) (ht : ∀ t ∈ S, ∀ x, DifferentiableAt ℝ (fun s => F s x) t)
    (hdc : ∀ t ∈ S, Continuous (fun x => deriv (fun s => F s x) t))
    (hdz : ∀ t ∈ S, ∀ x ∉ K, deriv (fun s => F s x) t = 0)
    {B : ℝ} (hbd : ∀ t ∈ S, ∀ x ∈ K, |deriv (fun s => F s x) t| ≤ B)
    {q w : ℝ → ℝ} (hq : ∀ t ∈ S, q t = ∫ x, deriv (fun s => F s x) t ∂μ)
    (hw : IntegrableOn w (Icc a b))
    (hgap : ∀ p : timeGapEndpointPairs S,
      (∫ x, ‖F p.1.2 x - F p.1.1 x‖ ∂μ) ≤ ∫ t in p.1.1..p.1.2, w t) :
    (∫ t in S, q t) +
      ∑' p : timeGapEndpointPairs S, ((∫ x, F p.1.2 x ∂μ) - ∫ x, F p.1.1 x ∂μ) =
      (∫ x, F b x ∂μ) - ∫ x, F a x ∂μ := by
  let d := fun t x => deriv (fun s => F s x) t
  have hi (t : ℝ) (ht : t ∈ S) : Integrable (F t) μ :=
    (hs t ht).integrable_of_hasCompactSupport (HasCompactSupport.intro hK (hz t ht))
  have hreg (x : X) : ContinuousOn (fun t => F t x) S ∧
      ∀ t ∈ Ioo a b, t ∈ closure (S ∩ Ioi t) → HasDerivWithinAt (fun s => F s x) (d t x) S t := by
    refine ⟨fun t htS => (ht t htS x).continuousAt.continuousWithinAt,?_⟩
    intro t _ h
    exact (ht t (closure_minimal inter_subset_left hS.isClosed h) x).hasDerivAt.hasDerivWithinAt
  have he := (timeGap_integrated_retained_identity_of_spatial_gap_budget hS ha hb hab hsub
    (ae_of_all _ hreg) (integrable_time_derivative_on_compact_retained_set μ hS hK F hdc hdz hbd)
    (fun p => (hi p.1.2 p.2.2.1).sub (hi p.1.1 p.2.1))
    (timeGapEndpointPairs_summable_integrated_cost hS ha hb hsub hw) hgap).2
  rw [integral_sub (hi b hb) (hi a ha)] at he
  rw [← he]
  congr 1
  · exact setIntegral_congr_fun hS.measurableSet hq
  · exact tsum_congr fun p => (integral_sub (hi p.1.2 p.2.2.1) (hi p.1.1 p.2.1)).symm

end RicciFlow.VolumeDichotomy
