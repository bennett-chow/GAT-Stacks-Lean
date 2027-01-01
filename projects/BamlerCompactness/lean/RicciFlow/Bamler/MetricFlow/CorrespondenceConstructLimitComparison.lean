/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceLimitCoupling
import RicciFlow.Bamler.MetricFlow.CorrespondenceRetainedSliceBound
/-! # Actual comparisons to a limiting flow on a common good domain -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v w
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A J : Set ℝ}
/-- Construct an ACTUAL admissible comparison at radius r with exceptional set
EXACTLY E. On its complement, the distinguished probabilities and every actual
pointwise backward row converge to a full-support target flow. An eventual old
within-distance bound D retaining that entire good domain and 3D <= r suffice.
ONE optimal terminal coupling is chosen before ALL earlier times. -/
theorem exists_comparison_of_probability_and_row_limits
    (C : Correspondence.{u, v} F A) (φ : ℕ → ι) (i j : ι)
    (μ : ∀ n, (F n).ConjugateHeatFlow)
    [∀ t : A, CompleteSpace (C.Space t)] [∀ t : A, SeparableSpace (C.Space t)]
    (E : Set ℝ) (hE : NullMeasurableSet E volume) (hEA : E ⊆ A)
    (hJ : J ⊆ A \ E) (r : ℝ) (hr : 0 < r) (hvol : volume E ≤ ENNReal.ofReal (r ^ 2))
    (hi : A \ E ⊆ C.times i) (hj : A \ E ⊆ C.times j)
    (hφ : ∀ n, A \ E ⊆ C.times (φ n))
    (hfull : ∀ t : (A \ E : Set ℝ),
      ((μ j).probability ⟨t, C.subset_domain j (hj t.property)⟩ :
        Measure ((F j).Slice ⟨t, C.subset_domain j (hj t.property)⟩)).support = univ)
    (hp : ∀ t : (A \ E : Set ℝ), Tendsto (fun n => wassersteinOnePrimal
      (((μ (φ n)).probability ⟨t, C.subset_domain (φ n) (hφ n t.property)⟩).map
        (C.embedding (φ n) ⟨t, hφ n t.property⟩))
      (((μ j).probability ⟨t, C.subset_domain j (hj t.property)⟩).map
        (C.embedding j ⟨t, hj t.property⟩))) atTop (𝓝 0))
    (hk : ∀ (s t : (A \ E : Set ℝ)) (hst : s ≤ t)
      (y : (F j).Slice ⟨t, C.subset_domain j (hj t.property)⟩)
      (xn : ∀ n, (F (φ n)).Slice ⟨t, C.subset_domain (φ n) (hφ n t.property)⟩),
      Tendsto (fun n => C.embedding (φ n) ⟨t, hφ n t.property⟩ (xn n)) atTop
        (𝓝 (C.embedding j ⟨t, hj t.property⟩ y)) →
      Tendsto (fun n => C.kernelTransportCost (φ n) j
        ⟨s, hφ n s.property, hj s.property⟩ ⟨t, hφ n t.property, hj t.property⟩
          hst (xn n, y)) atTop (𝓝 0))
    (D : ℝ≥0∞) (h3D : 3 * D ≤ ENNReal.ofReal r)
    (hD : ∀ᶠ n in atTop, C.fDistanceWithin i (φ n) (μ i) (μ (φ n)) (A \ E) ≤ D) :
    ∃ B : C.AdmissibleComparison i j (μ i) (μ j) J r, B.exceptional = E := by
  classical
  choose q hq hcost using fun t : (A \ E : Set ℝ) =>
    exists_isCoupling_lintegral_embedded_edist_eq
      ((μ i).probability ⟨t, C.subset_domain i (hi t.property)⟩)
      ((μ j).probability ⟨t, C.subset_domain j (hj t.property)⟩)
      (C.embedding i ⟨t, hi t.property⟩) (C.embedding j ⟨t, hj t.property⟩)
      (C.isometry_embedding i ⟨t, hi t.property⟩).isClosedEmbedding.measurableEmbedding
      (C.isometry_embedding j ⟨t, hj t.property⟩).isClosedEmbedding.measurableEmbedding
  have hterminal (t : (A \ E : Set ℝ)) :
      (∫⁻ z, edist (C.embedding i ⟨t, hi t.property⟩ z.1)
        (C.embedding j ⟨t, hj t.property⟩ z.2) ∂q t) ≤ D := by
    rw [hcost t]
    have hlim : Tendsto (fun n => D + wassersteinOnePrimal
      (((μ (φ n)).probability ⟨t, C.subset_domain (φ n) (hφ n t.property)⟩).map
        (C.embedding (φ n) ⟨t, hφ n t.property⟩))
      (((μ j).probability ⟨t, C.subset_domain j (hj t.property)⟩).map
        (C.embedding j ⟨t, hj t.property⟩))) atTop (𝓝 D) := by
      simpa only [add_zero] using tendsto_const_nhds.add (hp t)
    apply ge_of_tendsto hlim
    filter_upwards [hD] with n hn
    exact (wassersteinOnePrimal_triangle _
      (((μ (φ n)).probability ⟨t, C.subset_domain (φ n) (hφ n t.property)⟩).map
        (C.embedding (φ n) ⟨t, hφ n t.property⟩)) _).trans
      (add_le_add ((C.wassersteinOnePrimal_le_fDistanceWithin_of_retained i (φ n)
        (μ i) (μ (φ n)) ⟨t, hi t.property, hφ n t.property⟩ t.property).trans hn) le_rfl)
  refine ⟨{
    positive := hr
    exceptional := E
    measurable_exceptional := hE
    exceptional_subset := hEA
    retained := hJ
    defined := fun _ ht => ⟨hi ht, hj ht⟩
    coupling := q
    isCoupling := hq
    volume_le := hvol
    kernel_cost_le := ?_ }, rfl⟩
  intro s t hst
  calc
    _ ≤ (∫⁻ z, edist (C.embedding i ⟨t, hi t.property⟩ z.1)
        (C.embedding j ⟨t, hj t.property⟩ z.2) ∂q t) + 2 * D :=
      C.lintegral_kernelTransportCost_le_of_probability_and_row_limits
        φ i j μ ⟨s, s.property.1⟩ ⟨t, t.property.1⟩
        (fun n => hφ n s.property) (fun n => hφ n t.property)
        (hi s.property) (hi t.property) (hj s.property) (hj t.property)
        hst s.property t.property (hq t) (hfull t) (hp t) (hk s t hst) D hD
    _ ≤ D + 2 * D := add_le_add (hterminal t) le_rfl
    _ = 3 * D := by ring
    _ ≤ _ := h3D
end Bamler.MetricFlow.Correspondence
