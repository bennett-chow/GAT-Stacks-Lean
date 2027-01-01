/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalConvergenceChartRadiusLimit
import RicciFlow.Bamler.MetricFlow.OriginalConvergenceChartRadiusTransport
/-! # Gluing actual original-radius limits on a chart union
Each actual chart supplies a continuous original-radius limit. Actual source
approximants identify these limits on overlaps. The open chart embeddings give
one unique continuous function with universal source-radius convergence on
exactly their union; coverage of a larger smooth locus is a separate step.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u v w
namespace Bamler.SmoothFlow
open MetricFlow.SmoothConvergence
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
theorem exists_continuous_original_radius_on_chart_union
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ {A J : Set ℝ} (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
      {ι : Type w} (Q : ι → ConvergenceChart P C J) (E : Set Pinf.flow.SpaceTime)
      (R : Pinf.flow.SpaceTime → ℝ≥0∞),
      Pinf.flow.regularPart ∩ {z | (z.time : ℝ) < T} ⊆ closure E →
      (∀ z ∈ E, ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
        C.PointConvergesWithin (fun o => (extend z xs o).time)
          (fun o => (extend z xs o).point) ∅ →
        Tendsto (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time)
          atTop (𝓝 (R z))) →
      let Ω : ι → Type u := fun a =>
        ↥(interior (Q a).lim.times ∩ Iio T) × (Q a).lim.Carrier
      let e : ∀ a, Ω a → Pinf.flow.SpaceTime := fun a z =>
        (Q a).lim.toSpaceTime (z.2, ⟨z.1, interior_subset z.1.2.1⟩)
      let U : Set Pinf.flow.SpaceTime := ⋃ a, range (e a)
      ∃! g : C(U, ℝ≥0∞),
        (∀ z : U, z.val ∈ E → g z = R z) ∧
        ∀ (z : U) (xs : ∀ k, (P (some k)).flow.SpaceTime),
          C.PointConvergesWithin (fun o => (extend z.val xs o).time)
            (fun o => (extend z.val xs o).point) J →
          Tendsto (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time)
            atTop (𝓝 (g z)) := by
  classical
  intro sources domains P A J C ι Q E R hDense hdata Ω e U
  have hlocal (a : ι) : ∃ g : C(Ω a, ℝ≥0∞),
      (∀ z, e a z ∈ E → g z = R (e a z)) ∧
      (∀ z, ∃ xs : ∀ k, (P (some k)).flow.SpaceTime,
        C.PointConvergesWithin (fun o => (extend (e a z) xs o).time)
          (fun o => (extend (e a z) xs o).point) J) ∧
      ∀ z, ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
        C.PointConvergesWithin (fun o => (extend (e a z) xs o).time)
          (fun o => (extend (e a z) xs o).point) J →
        Tendsto (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time)
          atTop (𝓝 (g z)) := by
    obtain ⟨N, hadm, g, hg, _⟩ :=
      exists_continuous_original_convergence_chart_radius_limit
        S hi hleft hreg hf hK hT pole Pinf C (Q a) E R hDense hdata
    refine ⟨g, (fun z hz => hg.1 hz), ?_, ?_⟩
    · intro z
      let xs : ∀ k, (P (some k)).flow.SpaceTime := fun k =>
        if hk : N ≤ k then
          ((Q a).chart k).toSpaceTime
            ((Q a).toCarrier k z.2, ⟨z.1, (hadm k hk z.1.2.1).1⟩)
        else ⟨⟨T, (hT k).1⟩, Classical.choice ((sources k).nonempty_slice ⟨T, (hT k).1⟩)⟩
      refine ⟨xs, ?_⟩
      apply ((Q a).convergesIff_self z.2 ⟨z.1, interior_subset z.1.2.1⟩ xs).mpr
      refine ⟨fun _ => (z.2, (z.1 : ℝ)), ?_, tendsto_const_nhds⟩
      filter_upwards [eventually_ge_atTop N] with k hk
      exact ⟨(hadm k hk z.1.2.1).1, interior_subset z.1.2.1, by
        simp only [xs, dite_eq_left hk]⟩
    · intro z xs hx
      exact original_radius_tendsto_of_convergenceChart
        S hi hleft hreg hf hK hT pole Pinf C (Q a) N hadm z (g z) (hg.2.1 z) xs hx
  choose g hdense hrep hall using hlocal
  have he (a : ι) : IsOpenEmbedding (e a) := by
    have hsub : interior (Q a).lim.times ∩ Iio T ⊆ (Q a).lim.times :=
      fun _ ht => interior_subset ht.1
    have hopen : IsOpen (((↑) : (Q a).lim.times → ℝ) ⁻¹'
        (interior (Q a).lim.times ∩ Iio T)) :=
      (isOpen_interior.inter isOpen_Iio).preimage continuous_subtype_val
    exact (Q a).lim.isOpenEmbedding_toSpaceTime.comp
      ((IsOpenEmbedding.id.prodMap (IsOpenEmbedding.inclusion hsub hopen)).comp
        (Homeomorph.prodComm _ _).isOpenEmbedding)
  have hU : IsOpen U := isOpen_iUnion fun a => (he a).isOpen_range
  let eu : ∀ a, Ω a → U := fun a z => ⟨e a z, mem_iUnion_of_mem a (mem_range_self z)⟩
  have heu (a : ι) : IsOpenEmbedding (eu a) :=
    hU.isOpenEmbedding_subtypeVal.of_comp (eu a) (he a)
  have hcover (x : U) : ∃ a, ∃ z : Ω a, eu a z = x := by
    obtain ⟨a, z, hz⟩ := mem_iUnion.mp x.2
    exact ⟨a, z, Subtype.ext hz⟩
  choose a z hz using hcover
  let f : U → ℝ≥0∞ := fun x => g (a x) (z x)
  have hcomp (b : ι) (w : Ω b) : f (eu b w) = g b w := by
    obtain ⟨xs, hx⟩ := hrep b w
    have heq : e (a (eu b w)) (z (eu b w)) = e b w :=
      congrArg Subtype.val (hz (eu b w))
    exact tendsto_nhds_unique
      (hall (a (eu b w)) (z (eu b w)) xs (by rw [heq]; exact hx))
      (hall b w xs hx)
  have hfcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [← hz x]
    apply (heu (a x)).continuousAt_iff.mp
    have hh : f ∘ eu (a x) = (g (a x) : Ω (a x) → ℝ≥0∞) := funext (hcomp (a x))
    rw [hh]
    exact (g (a x)).continuous.continuousAt
  refine ⟨⟨f, hfcont⟩, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    have heq : e (a x) (z x) = x.val := congrArg Subtype.val (hz x)
    exact (hdense (a x) (z x) (heq.symm ▸ hx)).trans (congrArg R heq)
  · intro x xs hx
    have heq : e (a x) (z x) = x.val := congrArg Subtype.val (hz x)
    exact hall (a x) (z x) xs (by rw [heq]; exact hx)
  · intro k hk
    apply DFunLike.ext
    intro x
    obtain ⟨xs, hx⟩ := hrep (a x) (z x)
    have heq : e (a x) (z x) = x.val := congrArg Subtype.val (hz x)
    exact tendsto_nhds_unique (hk.2 x xs (by rw [← heq]; exact hx))
      (hall (a x) (z x) xs hx)
end Bamler.SmoothFlow
