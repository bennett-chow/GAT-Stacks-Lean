/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalConvergenceChartEquicontinuity
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq
import RicciFlow.Topology.UniformSpace.DenseConvergence
/-! # Continuous chart limits from dense original-radius data
Actual chart maps pull spacetime density into chart coordinates. Their stage
coordinates, with only finitely many terminal replacements, give actual point
convergence and hence the selected original-radius limits. Equicontinuity then
constructs the unique continuous chart limit and convergence on compact subsets.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u v
namespace Bamler.SmoothFlow
open MetricFlow.SmoothConvergence
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
private theorem pointConvergesWithin_empty
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    {tm : ∀ o, (P o).times} {x : ∀ o, (P o).flow.Slice (tm o)}
    (h : C.PointConvergesWithin tm x J) : C.PointConvergesWithin tm x ∅ := by
  refine ⟨h.1, fun a b hab => ?_⟩
  obtain ⟨_, _, E, hE, hgood, hvol, hW⟩ := h.2 a b hab
  exact ⟨by simp, .of_forall (fun _ => by simp), E, hE,
    hgood.mono (fun _ hn => ⟨by simp, hn.2⟩), hvol, hW⟩
/-- Universal original-radius data on a spacetime-dense set determine one
continuous chart limit and uniform convergence on every compact chart subset. -/
theorem exists_continuous_original_convergence_chart_radius_limit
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
      (Q : ConvergenceChart P C J) (E : Set Pinf.flow.SpaceTime)
      (r : Pinf.flow.SpaceTime → ℝ≥0∞),
      Pinf.flow.regularPart ∩ {z | (z.time : ℝ) < T} ⊆ closure E →
      (∀ z ∈ E, ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
        C.PointConvergesWithin
          (fun o => (MetricFlow.SmoothConvergence.extend z xs o).time)
          (fun o => (MetricFlow.SmoothConvergence.extend z xs o).point) ∅ →
        Tendsto (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time)
          atTop (𝓝 (r z))) →
      ∃ N : ℕ, ∃ hadm : ∀ k, N ≤ k → interior Q.lim.times ⊆ (Q.chart k).openTimes,
        let F : ℕ → (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier) → ℝ≥0∞ :=
          fun k z => if hk : N ≤ k then
            curvatureRadius (S k)
              ((Q.chart k).slice ⟨z.1, (hadm k hk z.1.2.1).1⟩ (Q.toCarrier k z.2)).val z.1
            else 0
        let e : (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier) → Pinf.flow.SpaceTime :=
          fun z => Q.lim.toSpaceTime (z.2, ⟨z.1, interior_subset z.1.2.1⟩)
        let _ : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
        ∃! g : C(↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier, ℝ≥0∞),
          EqOn g (r ∘ e) (e ⁻¹' E) ∧
            (∀ x, Tendsto (fun k => F k x) atTop (𝓝 (g x))) ∧
            ∀ K : Set (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier),
              IsCompact K → TendstoUniformlyOn F g atTop K := by
  classical
  intro sources domains P A J C Q E r hdense hdata
  obtain ⟨N, hadm, _hc, hequi⟩ :=
    exists_equicontinuous_original_convergence_chart_radius S hi hleft hreg hf hK hT pole
      Pinf C Q
  refine ⟨N, hadm, ?_⟩
  intro F e
  let _ : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
  have hsub : interior Q.lim.times ∩ Iio T ⊆ Q.lim.times :=
    fun _ ht => interior_subset ht.1
  have hopen : IsOpen (((↑) : Q.lim.times → ℝ) ⁻¹' (interior Q.lim.times ∩ Iio T)) :=
    (isOpen_interior.inter isOpen_Iio).preimage continuous_subtype_val
  have he : IsOpenEmbedding e :=
    Q.lim.isOpenEmbedding_toSpaceTime.comp
      ((IsOpenEmbedding.id.prodMap (IsOpenEmbedding.inclusion hsub hopen)).comp
        (Homeomorph.prodComm _ _).isOpenEmbedding)
  have hE : Dense (e ⁻¹' E) := by
    intro z
    apply he.isOpenMap.preimage_closure_subset_closure_preimage
    apply hdense
    refine ⟨?_, z.1.2.2⟩
    exact Q.lim.isRegularPoint (z.2, ⟨z.1, interior_subset z.1.2.1⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp z.1.2.1))
  apply hequi.exists_unique_continuous_limit_of_dense hE
  intro z hz
  let xs : ∀ k, (P (some k)).flow.SpaceTime := fun k =>
    if hk : N ≤ k then
      (Q.chart k).toSpaceTime (Q.toCarrier k z.2, ⟨z.1, (hadm k hk z.1.2.1).1⟩)
    else ⟨⟨T, (hT k).1⟩, Classical.choice ((sources k).nonempty_slice ⟨T, (hT k).1⟩)⟩
  have hx : C.PointConvergesWithin
      (fun o => (MetricFlow.SmoothConvergence.extend (e z) xs o).time)
      (fun o => (MetricFlow.SmoothConvergence.extend (e z) xs o).point) J := by
    apply (Q.convergesIff_self z.2 ⟨z.1, interior_subset z.1.2.1⟩ xs).mpr
    refine ⟨fun _ => (z.2, (z.1 : ℝ)), ?_, tendsto_const_nhds⟩
    filter_upwards [eventually_ge_atTop N] with k hk
    exact ⟨(hadm k hk z.1.2.1).1, interior_subset z.1.2.1, by
      simp only [xs, dite_eq_left hk]⟩
  have hr := hdata (e z) hz xs (pointConvergesWithin_empty hx)
  apply hr.congr'
  filter_upwards [eventually_ge_atTop N] with k hk
  change curvatureRadius (S k) (xs k).point.val (xs k).time = F k z
  have hxs : xs k =
      (Q.chart k).toSpaceTime (Q.toCarrier k z.2, ⟨z.1, (hadm k hk z.1.2.1).1⟩) := by
    dsimp only [xs]
    rw [dite_eq_left hk]
  rw [hxs]
  dsimp only [F]
  rw [dite_eq_left hk]
  rfl
end Bamler.SmoothFlow
