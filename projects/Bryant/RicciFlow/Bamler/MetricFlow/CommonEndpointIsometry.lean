/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ExtensionAmbientSequence
import RicciFlow.MeasureTheory.GromovWassersteinOne.UniversalIsometry
import RicciFlow.MeasureTheory.GromovWassersteinOne.CostTriangle
/-! # One endpoint isometry preserving every original incoming kernel -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I J K : Set ℝ}
/-- One actual common ambient sequence compares every original incoming kernel
at two concentrated future-continuous endpoints. -/
theorem exists_common_endpoint_ambient_sequence
    (F : MetricFlow.{u} I) (P : MetricFlow.{u} J) (Q : MetricFlow.{u} K)
    {HP HQ : ℝ≥0} (hP : P.IsHConcentrated HP) (hQ : Q.IsHConcentrated HQ)
    (hIJ : I ⊆ J) (hIK : I ⊆ K)
    (f : FlowIsometricEmbedding F P hIJ) (g : FlowIsometricEmbedding F Q hIK)
    {a : ℝ} (haJ : a ∈ J) (haK : a ∈ K)
    (hcP : P.IsFutureContinuousAt ⟨a, haJ⟩) (hcQ : Q.IsFutureContinuousAt ⟨a, haK⟩)
    (T₀ : I) (haT₀ : a < (T₀ : ℝ)) (w₀ : F.Slice T₀)
    (r : ℕ → I) (hr : ∀ n, a < (r n : ℝ))
    (hrlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 a)) :
    ∃ e : ℕ → Metric.CommonEmbedding (P.Slice ⟨a, haJ⟩) (Q.Slice ⟨a, haK⟩),
      ∀ (T : I) (haT : a < (T : ℝ)) (w : F.Slice T),
        Tendsto (fun n => (e n).cost
          (P.kernelProbability ⟨a, haJ⟩ ⟨T, hIJ T.property⟩ haT.le (f.slice T w))
          (Q.kernelProbability ⟨a, haK⟩ ⟨T, hIK T.property⟩ haT.le (g.slice T w)))
          atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := f.exists_future_kernel_ambient_sequence F P hP hIJ haJ hcP
    T₀ haT₀ w₀ r hr hrlim
  obtain ⟨B, hB⟩ := g.exists_future_kernel_ambient_sequence F Q hQ hIK haK hcQ
    T₀ haT₀ w₀ r hr hrlim
  choose E hE using fun n => Metric.CommonEmbedding.exists_forall_cost_triangle
    (A n) (B n).swap
  refine ⟨E, ?_⟩
  intro T haT w
  obtain ⟨NA, hNA, hAlim⟩ := hA T haT
  obtain ⟨NB, hNB, hBlim⟩ := hB T haT
  let μP := P.kernelProbability ⟨a, haJ⟩ ⟨T, hIJ T.property⟩ haT.le (f.slice T w)
  let μQ := Q.kernelProbability ⟨a, haK⟩ ⟨T, hIK T.property⟩ haT.le (g.slice T w)
  let cA (n : ℕ) : ℝ≥0∞ := if h : r n ≤ T then
    (A n).cost μP (F.kernelProbability (r n) T h w) else 0
  let cB (n : ℕ) : ℝ≥0∞ := if h : r n ≤ T then
    (B n).cost μQ (F.kernelProbability (r n) T h w) else 0
  have hAlim' : Tendsto cA atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat NA).mp
    apply (hAlim w).congr'
    exact Eventually.of_forall fun n => by
      simp only [cA, dite_eq_left (hNA (n + NA) (Nat.le_add_left NA n))]
      rfl
  have hBlim' : Tendsto cB atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat NB).mp
    apply (hBlim w).congr'
    exact Eventually.of_forall fun n => by
      simp only [cB, dite_eq_left (hNB (n + NB) (Nat.le_add_left NB n))]
      rfl
  have hsum : Tendsto (fun n => cA n + cB n) atTop (𝓝 0) := by
    simpa only [add_zero] using hAlim'.add hBlim'
  apply (tendsto_add_atTop_iff_nat NA).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hsum.comp (tendsto_add_atTop_nat NA)) (fun _ => bot_le)
  intro n
  have hn := hNA (n + NA) (Nat.le_add_left NA n)
  have h := hE (n + NA) μP (F.kernelProbability (r (n + NA)) T hn w) μQ
  rw [Metric.CommonEmbedding.cost_swap] at h
  simpa only [Function.comp_def, cA, cB, dite_eq_left hn] using h
private theorem openPos_of_support_univ {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) (h : μ.support = univ) : μ.IsOpenPosMeasure := by
  constructor
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  have hx' : x ∈ μ.support := h ▸ mem_univ x
  exact ne_of_gt ((Measure.mem_support_iff_forall x).mp hx' U (hU.mem_nhds hx))

/-- Full-support continuous endpoints of two extensions of the same original
flow have one isometry preserving every original incoming kernel. -/
theorem exists_endpoint_isometry_of_common_original_slices
    (F : MetricFlow.{u} I) (P : MetricFlow.{u} J) (Q : MetricFlow.{u} K)
    {HP HQ : ℝ≥0} (hP : P.IsHConcentrated HP) (hQ : Q.IsHConcentrated HQ)
    (hIJ : I ⊆ J) (hIK : I ⊆ K)
    (f : FlowIsometricEmbedding F P hIJ) (g : FlowIsometricEmbedding F Q hIK)
    {a : ℝ} (haJ : a ∈ J) (haK : a ∈ K)
    (hcP : P.IsFutureContinuousAt ⟨a, haJ⟩) (hcQ : Q.IsFutureContinuousAt ⟨a, haK⟩)
    (hsP : P.sliceSupport ⟨a, haJ⟩ = univ) (hsQ : Q.sliceSupport ⟨a, haK⟩ = univ)
    (T₀ : I) (haT₀ : a < (T₀ : ℝ)) (w₀ : F.Slice T₀)
    (r : ℕ → I) (hr : ∀ n, a < (r n : ℝ))
    (hrlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 a)) :
    ∃ j : P.Slice ⟨a, haJ⟩ ≃ᵢ Q.Slice ⟨a, haK⟩,
      ∀ (T : I) (haT : a < (T : ℝ)) (w : F.Slice T),
        (P.kernel ⟨a, haJ⟩ ⟨T, hIJ T.property⟩ haT.le (f.slice T w)).map j =
          Q.kernel ⟨a, haK⟩ ⟨T, hIK T.property⟩ haT.le (g.slice T w) := by
  obtain ⟨E, hE⟩ := exists_common_endpoint_ambient_sequence F P Q hP hQ hIJ hIK f g
    haJ haK hcP hcQ T₀ haT₀ w₀ r hr hrlim
  let μ := P.kernelProbability ⟨a, haJ⟩ ⟨T₀, hIJ T₀.property⟩ haT₀.le (f.slice T₀ w₀)
  let ν := Q.kernelProbability ⟨a, haK⟩ ⟨T₀, hIK T₀.property⟩ haT₀.le (g.slice T₀ w₀)
  have : (μ : Measure (P.Slice ⟨a, haJ⟩)).IsOpenPosMeasure := by
    apply openPos_of_support_univ
    exact (P.sliceSupport_eq_kernel_support ⟨a, haJ⟩ ⟨T₀, hIJ T₀.property⟩
      haT₀ (f.slice T₀ w₀)).symm.trans hsP
  have : (ν : Measure (Q.Slice ⟨a, haK⟩)).IsOpenPosMeasure := by
    apply openPos_of_support_univ
    exact (Q.sliceSupport_eq_kernel_support ⟨a, haK⟩ ⟨T₀, hIK T₀.property⟩
      haT₀ (g.slice T₀ w₀)).symm.trans hsQ
  obtain ⟨_, _, j, _, hj⟩ :=
    exists_isometryEquiv_forall_map_eq_of_cost_tendsto_zero μ ν E (hE T₀ haT₀ w₀)
  refine ⟨j, ?_⟩
  intro T haT w
  exact congrArg (fun m : ProbabilityMeasure (Q.Slice ⟨a, haK⟩) =>
    (m : Measure (Q.Slice ⟨a, haK⟩))) (hj _ _ (hE T haT w))
end Bamler.MetricFlow
