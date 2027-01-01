/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Transport
import RicciFlow.Bamler.MetricFlow.CorrespondenceDistance
import RicciFlow.MeasureTheory.Measure.CouplingIntegralBounds
import RicciFlow.MeasureTheory.WassersteinOne.Space
import Mathlib.Order.Filter.Finite
import RicciFlow.MeasureTheory.Measure.CouplingFiniteCosts
/-! # Actual comparisons controlling all earlier finite times -/
universe u v w q a
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
/-- Actual terminal couplings with finitely many vanishing backward costs give
actual comparisons with EMPTY exceptional set, uniformly over the finite ambient
time set. The same coupling at each terminal time controls EVERY earlier time. -/
theorem exists_comparisons_of_finite_kernel_cost_limits
    {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ} [Finite A]
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    [∀ t, CompleteSpace (C.Space t)] [∀ t, SeparableSpace (C.Space t)]
    (hfull : ∀ (t : A) n, (t : ℝ) ∈ C.times n)
    (Y : A → Type w) [∀ t, MetricSpace (Y t)] [∀ t, MeasurableSpace (Y t)]
    [∀ t, BorelSpace (Y t)] [∀ t, SeparableSpace (Y t)]
    (ν : ∀ t, ProbabilityMeasure (Y t))
    (q : ∀ n (t : A), Measure ((F n).Slice ⟨t, C.subset_domain n (hfull t n)⟩ × Y t))
    (hq : ∀ n t, (q n t).IsCoupling ((μ n).probability ⟨t, C.subset_domain n (hfull t n)⟩) (ν t))
    (p : ∀ (s t : A), s ≤ t → Y t → ProbabilityMeasure (C.Space s))
    (hp : ∀ s t hst, LipschitzWith 1
      (fun y => WassersteinOne.ofProbabilityMeasure (p s t hst y)))
    (hlim : ∀ (s t : A) (hst : s ≤ t), Tendsto (fun n => ∫⁻ z, wassersteinOnePrimal
      (((F n).kernelProbability ⟨s, C.subset_domain n (hfull s n)⟩
        ⟨t, C.subset_domain n (hfull t n)⟩ hst z.1).map
          (C.embedding n ⟨s, hfull s n⟩)) (p s t hst z.2) ∂q n t) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      ∃ D : C.AdmissibleComparison i j (μ i) (μ j) A ε, D.exceptional = ∅ := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let a (n : ℕ) (t : A) (s : {s : A // s ≤ t})
      (z : (F n).Slice ⟨t, C.subset_domain n (hfull t n)⟩ × Y t) :=
    wassersteinOnePrimal
      (((F n).kernelProbability ⟨s, C.subset_domain n (hfull s n)⟩
        ⟨t, C.subset_domain n (hfull t n)⟩ s.property z.1).map
          (C.embedding n ⟨s, hfull s n⟩)) (p s t s.property z.2)
  have ha (n : ℕ) (t : A) (s : {s : A // s ≤ t}) : Measurable (a n t s) := by
    let f (x : (F n).Slice ⟨t, C.subset_domain n (hfull t n)⟩) :=
      WassersteinOne.ofProbabilityMeasure (X := C.Space s)
        (((F n).kernelProbability ⟨s, C.subset_domain n (hfull s n)⟩
          ⟨t, C.subset_domain n (hfull t n)⟩ s.property x).map
            (C.embedding n ⟨s, hfull s n⟩))
    have hf : LipschitzWith 1 f := by
      intro x y
      change wassersteinOnePrimal
        (((F n).kernelProbability _ _ s.property x).map (C.embedding n ⟨s, hfull s n⟩))
        (((F n).kernelProbability _ _ s.property y).map (C.embedding n ⟨s, hfull s n⟩)) ≤
        (1 : ℝ≥0∞) * edist x y
      rw [one_mul]
      exact (wassersteinOnePrimal_map_eq_of_complete_source _ _
        (C.isometry_embedding n _)).trans_le
        ((F n).wassersteinOnePrimal_kernel_le_edist _ _ _ _ _)
    exact ((hf.continuous.comp continuous_fst).edist
      ((hp s t s.property).continuous.comp continuous_snd)).measurable
  have hex (t : A) := Measure.exists_isCoupling_cauchy_of_finite_common_marginal_costs
    (fun n => (μ n).probability ⟨t, C.subset_domain n (hfull t n)⟩) (ν t)
    (fun n => q n t) (fun n => hq n t) (fun n => a n t) (fun n => ha n t)
    (fun i j s => C.kernelTransportCost i j ⟨s, hfull s i, hfull s j⟩
      ⟨t, hfull t i, hfull t j⟩ s.property)
    (fun i j s => C.measurable_kernelTransportCost i j _ _ s.property)
    (fun i j s x y z => by
      exact (wassersteinOnePrimal_triangle _ (p s t s.property z) _).trans_eq
        (congrArg (fun a => wassersteinOnePrimal
          (((F i).kernelProbability _ _ s.property x).map (C.embedding i ⟨s, hfull s i⟩))
          (p s t s.property z) + a) (wassersteinOnePrimal_comm _ _)))
    (fun s => hlim s t s.property) hε
  choose N hN using hex
  let N₀ := Finset.univ.sup N
  refine ⟨N₀, ?_⟩
  intro i hi j hj
  have hNi (t : A) : N t ≤ i := (Finset.le_sup (f := N) (Finset.mem_univ t)).trans hi
  have hNj (t : A) : N t ≤ j := (Finset.le_sup (f := N) (Finset.mem_univ t)).trans hj
  choose r hr hc using fun t => hN t i (hNi t) j (hNj t)
  let D : C.AdmissibleComparison i j (μ i) (μ j) A ε := {
    positive := hε
    exceptional := ∅
    measurable_exceptional := nullMeasurableSet_empty
    exceptional_subset := empty_subset A
    retained := by simp
    defined := fun t ht => ⟨hfull ⟨t, ht.1⟩ i, hfull ⟨t, ht.1⟩ j⟩
    coupling := fun t => r ⟨t, t.2.1⟩
    isCoupling := fun t => hr ⟨t, t.2.1⟩
    volume_le := by simp
    kernel_cost_le := fun s t hst => hc ⟨t, t.2.1⟩ ⟨⟨s, s.2.1⟩, hst⟩ }
  exact ⟨D, rfl⟩
end Bamler.MetricFlow.Correspondence
