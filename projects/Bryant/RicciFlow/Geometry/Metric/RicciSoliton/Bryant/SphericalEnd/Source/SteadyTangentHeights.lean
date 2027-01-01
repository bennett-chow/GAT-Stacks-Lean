/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyPhysicalHeight
import RicciFlow.Bamler.MetricFlow.PairTimewiseProbability
import RicciFlow.Bamler.MetricFlow.PairTimewiseSubsequenceCompact
import RicciFlow.Bamler.MetricFlow.TangentFlowConvergence
import RicciFlow.Bamler.MetricFlow.CorrespondenceProbabilityStability

/-! # Scaling limits of the physical steady height on actual tangent flows

Bamler II's time-wise subsequence turns the definition of a tangent into
one correspondence. At almost every time and every basepoint in its limit
slice, the whole-slice height is obtained from one subsequence of the
original centered steady potentials.
-/
noncomputable section
open Set Filter Topology Function MeasureTheory Bamler Bamler.MetricFlow
open MeasureTheory.ProbabilityMeasure Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u v
namespace BryantBlueprint.SphericalEnd

private theorem retained_probability_tail {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}
    (h : ConvergesWithinOnCompacts P C J) {T : ℝ} (hT : T ∈ (P none).times) (hTJ : T ∈ J)
    [∀ t, TopologicalSpace.SeparableSpace (C.Space t)] :
    ∃ (N : ℕ) (ht : ∀ n, T ∈ C.times (some (n + N))) (h₀ : T ∈ C.times none),
      Tendsto (fun n => ((P (some (n + N))).conjugate.probability
        ⟨T,C.subset_domain _ (ht n)⟩).map (C.embedding _ ⟨T,ht n⟩)) atTop
          (𝓝 (((P none).conjugate.probability ⟨T,hT⟩).map (C.embedding none ⟨T,h₀⟩))) := by
  have hw : Icc T T ⊆ (P none).times := by simpa only [Icc_self,singleton_subset_iff]
  have hf := h.conjugateFlowConvergesWithinOnCompacts T T hw
  obtain ⟨hwe,hwc⟩ := hf.eventually_wassersteinOnePrimal_le ⟨hTJ,le_rfl,le_rfl⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hwe
  have ht (n : ℕ) : T ∈ C.times (some (n + N)) :=
    (hN _ (Nat.le_add_left N n)).2.1.1
  have h₀ : T ∈ C.times none := (hN N le_rfl).2.2.1
  refine ⟨N,ht,h₀,?_⟩
  apply tendsto_of_wassersteinOnePrimal_tendsto_zero
  refine tendsto_order.mpr ⟨fun a ha => (not_lt_of_ge bot_le ha).elim,fun ε hε => ?_⟩
  obtain ⟨δ,hδ,hδε⟩ := exists_between hε
  filter_upwards [(tendsto_add_atTop_nat N).eventually (hwc δ hδ)] with n hn
  exact (hn (C.subset_domain _ (ht n)) hT
    ⟨⟨ht n,C.subset_ambient _ (ht n),le_rfl,le_rfl⟩,
      ⟨h₀,C.subset_ambient _ h₀,le_rfl,le_rfl⟩⟩).trans_lt hδε

private theorem mem_support_of_full_isometry {X Z : Type*} [MetricSpace X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (ν : ProbabilityMeasure X) (hν : (ν : Measure X).support = univ)
    (j : X → Z) (hj : Isometry j) (x : X) :
    j x ∈ ((ν.map j : ProbabilityMeasure Z) : Measure Z).support := by
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.support_map_of_isClosedEmbedding _ hj.isClosedEmbedding,hν]
  exact ⟨x,mem_univ _,rfl⟩

variable {I : Set ℝ} {F : MetricFlow.{u} I} {M : Type v} [TopologicalSpace M]

/-- One ambient correspondence for the given tangent and a conull set of slice
times. Every limit basepoint has an anchored one-Lipschitz height. Its values
are obtained from the actual given potential on the physical steady manifold. -/
theorem exists_ae_steady_height_of_tangent_along (e : SliceCoordinates M F)
    (t : I) (p : F.Slice t) (hI : Iic (t : ℝ) ⊆ I)
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (l : ℕ → ℝ≥0) [∀ n, NeZero (l n)]
    (hT : F.IsTangentFlowAlong t p Q l) (f : M → ℝ)
    (hf : ∀ s x y, edist (f x) (f y) ≤ edist (e s x) (e s y)) :
    ∃ (C : Correspondence.{u, u} (fun o => (tangentFamily F t p Q l o).flow) (Iic 0)),
      ConvergesWithinOnCompacts (tangentFamily F t p Q l) C ∅ ∧
      ∀ᵐ a : ℝ, ∀ (ha : a ∈ Q.times) (q : Q.flow.Slice ⟨a,ha⟩),
        ∃ (σ : ℕ → ℕ) (_ : StrictMono σ) (hs : ∀ n, a ∈ C.times (some (σ n)))
          (h₀ : a ∈ C.times none) (o : ∀ n, (F.rescaledPointedPair t p (l (σ n))).flow.Slice
            ⟨a,C.subset_domain (some (σ n)) (hs n)⟩) (u : Q.flow.Slice ⟨a,ha⟩ → ℝ),
          Tendsto (fun n => C.embedding _ ⟨a,hs n⟩ (o n)) atTop (𝓝 (C.embedding none ⟨a,h₀⟩ q)) ∧
          LipschitzWith 1 u ∧ u q = 0 ∧ ∀ y (x : ∀ n,
            (F.rescaledPointedPair t p (l (σ n))).flow.Slice
            ⟨a,C.subset_domain (some (σ n)) (hs n)⟩),
          Tendsto (fun n => C.embedding _ ⟨a,hs n⟩ (x n)) atTop (𝓝 (C.embedding none ⟨a,h₀⟩ y)) →
            Tendsto (fun n => (l (σ n) : ℝ) * (f (steadyPoint e t p _ _ (x n)) -
              f (steadyPoint e t p _ _ (o n)))) atTop (𝓝 (u y)) := by
  classical
  obtain ⟨C,_,hsep,_,hC⟩ := hT.exists_convergesWithinOnCompacts_of_Iic_subset hI
  let P := tangentFamily F t p Q l
  obtain ⟨κ,hκ,E,_,_,_,hnull,_,_,hret⟩ := hC.exists_subsequence_timewise ordConnected_Iic
  let C' := C.reindex (Option.map κ)
  let (_t : Iic (0 : ℝ)) : TopologicalSpace.SeparableSpace (C'.Space _t) := hsep _t
  refine ⟨C,hC,?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with a haE
  intro ha q
  have haI := Q.subset ha
  have hret' := hret a ⟨haI,haE⟩
  obtain ⟨N,hs,h₀,hweak⟩ := retained_probability_tail (C := C') hret' ha (by simp)
  let η := fun n : ℕ => κ (n + N)
  have hη : StrictMono η := hκ.comp fun _ _ h => Nat.add_lt_add_right h N
  have hmem (n : ℕ) : a ∈ C.times (some (η n)) := hs n
  let s := fun n => (⟨a,C.subset_domain (some (η n)) (hmem n)⟩ :
    (F.rescaledPointedPair t p (l (η n))).times)
  have hzero : a ∈ C.times none := h₀
  let j := C.embedding none ⟨a,hzero⟩
  let (n : ℕ) : NeZero ((l ∘ η) n) := inferInstanceAs (NeZero (l (η n)))
  let i : ∀ n, (F.rescaledPointedPair t p ((l ∘ η) n)).flow.Slice (s n) →
      C.Space ⟨a,haI⟩ := fun n => C.embedding (some (η n)) ⟨a,hmem n⟩
  have hj := C.isometry_embedding none ⟨a,hzero⟩
  let ν := (Q.conjugate.probability ⟨a,ha⟩).map j
  have hq : j q ∈ (ν : Measure _).support :=
    mem_support_of_full_isometry _ (Q.fullSupport ⟨a,ha⟩) j hj q
  have hw : Tendsto (fun n => ((F.rescaledPointedPair t p ((l ∘ η) n)).conjugate.probability
      (s n)).map (i n)) atTop (𝓝 ν) := by
    exact hweak
  obtain ⟨o,σ,u,ho,hσ,hu,hz,hh⟩ := exists_steadyHeight_on_measured_slice e t p (l ∘ η) s f hf
    i (fun n => C.isometry_embedding _ _) j hj ν hw q hq
  exact ⟨η ∘ σ,hη.comp hσ,fun n => hmem (σ n),h₀,fun n => o (σ n),u,
    ho.comp hσ.tendsto_atTop,hu,hz,hh⟩

end BryantBlueprint.SphericalEnd
