/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualDensityOnSuppliedForwardEmbeddings
import RicciFlow.VolumeDichotomy.ClosedMetricJetsAroundPhysicalForwardPoint

/-! # Physical forward embeddings on fixed neighborhoods of compact native sets -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Every compact subset of the native atlas has a fixed smooth forward neighborhood
on the prescribed closed rows. The full metric jets and the actual distinguished densities
converge on these very embeddings, with the same single tail of the given subsequence. -/
theorem original_forward_embeddings_with_metric_and_density (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : (P.originalOpenPairs none).times) :
    let n := Module.finrank ℝ E
    let V := P.originalAtlasSliceDomain σ K t n
    let e (x : V) := SliceManifold.toSlice (F := (P.originalOpenPairs none).flow) t.2 x.val
    ∀ [SigmaCompactSpace V] (C : Set V), IsCompact C → C.Nonempty →
    ∃ (W : Opens V) (off : ℕ) (Φ : ℕ → W → N), C ⊆ W ∧
      ∃ dΦ : ∀ i, IsLocalDiffeomorph (𝓡 n) 𝓘(ℝ, E) ∞ (Φ i),
      (∀ i, Injective (Φ i)) ∧
      (let g := (SliceManifold.metric (P.originalOpenPairs none).flow t n).restrictOpen V
       let g := g.restrictOpen W
       MetricCInfConvergenceOnCompacts (fun i => localPullMetric (P.metric (σ (i+off)) t)
         (Φ i) (dΦ i)) g g) ∧
      ∀ H : Set W, IsCompact H → TendstoUniformlyOn
        (fun i w => P.sliceKernelDensity t (σ (i+off)) (Φ i w))
        (fun w => nonterminalDensity
          ((P.original_strict_past_setting full conc).ordConnected_times none)
          (P.originalOpenPairs none).conjugate ⟨t,e w.val⟩) atTop H := by
  classical
  intro n V e _ C cC occupied
  obtain ⟨Z,j,ht,S,o,a,π,W,b,db,da,cover,cores,compact,limit,metric,gauge,phys,pos,late⟩ :=
    P.original_forward_embedding_with_metric_gauges full conc σ hσ K t C cC occupied
  let W' : Opens V := ⟨(W : Set V) ∩ ⋃ k, b k '' interior (S k),
    W.isOpen.inter (isOpen_iUnion fun k => (db k).isOpenMap _ isOpen_interior)⟩
  let incl (w : W') : W := ⟨w,w.property.1⟩
  have di : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ incl := fun w =>
    isLocalDiffeomorphAt_subtypeCodRestrict (fun x : W' => x.property.1)
      (isLocalDiffeomorph_subtype_val W' w)
  obtain ⟨m,hm⟩ := eventually_atTop.mp late
  choose F dF inj inCore read using fun i : ℕ => hm (max m i) (le_max_left m i)
  let Φ (i : ℕ) := F i ∘ incl
  have dΦ (i : ℕ) : IsLocalDiffeomorph (𝓡 n) 𝓘(ℝ, E) ∞ (Φ i) :=
    isLocalDiffeomorph_comp (dF i) di
  have iΦ (i : ℕ) : Injective (Φ i) :=
    (inj i).comp (fun _ _ eq => Subtype.ext (congrArg (fun v : W => v.val) eq))
  have agree k : ∀ᶠ i in atTop, ∀ y ∈ S k, ∀ w : W', π i (a k i y) = w → Φ i w = a k i y := by
    filter_upwards [eventually_ge_atTop m] with i hi y hy w eq
    have hread := read i k y hy (incl w)
    simpa only [Φ,Function.comp_apply,max_eq_right hi] using
      hread (by simpa only [max_eq_right hi] using eq)
  let g := (SliceManifold.metric (P.originalOpenPairs none).flow t n).restrictOpen V
  have emb : Injective e := (SliceManifold.injective_toSlice t.2).comp Subtype.val_injective
  have charts (w : W') : ∃ (B : Opens (EuclideanSpace ℝ (Fin n))) (u : B → W')
      (J : EuclideanSpace ℝ (Fin n) → W'), IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ u ∧
      Injective u ∧ w ∈ range u ∧ (∀ z : B, J z.val = u z) ∧
      MapCInfConvergenceOnCompacts (B : Set _) (fun i => pullbackMetricCoefficients
        (localPullMetric (P.metric (σ (i+o)) t) (Φ i) (dΦ i)) J)
        (pullbackMetricCoefficients (g.restrictOpen W') J) := by
    obtain ⟨k,y,hy,hit⟩ := mem_iUnion.mp w.property.2
    have dim := P.original_strict_past_chart_dimension σ (K (j k)) (interior_subset (ht k)) y
    have mets := metric k
    rw [← (limit k).2.1] at mets
    exact (gauge k y (interior_subset hy)).exists_metric_chart_at_forward_point dim
      e emb (b k) (db k) π (a k) (da k) (S k) hy W' w hit Φ dΦ (agree k)
      (fun i => P.metric (σ (i+o)) t) g mets
  choose B u J du iu around eq coeff using charts
  have smooth := metricCInfConvergenceOnCompacts_of_pullback_coefficients B u du iu
    (fun w => ⟨w,around w⟩) J eq (fun i => localPullMetric (P.metric (σ (i+o)) t) (Φ i) (dΦ i))
    (g.restrictOpen W') coeff
  refine ⟨W',m+o,fun i => Φ (i+m),fun x hx => ⟨cover hx,cores hx⟩,fun i => dΦ (i+m),
    fun i => iΦ (i+m),?_,?_⟩
  · simpa only [Nat.add_assoc] using smooth.comp_subseq (fun i k hik => Nat.add_lt_add_right hik m)
  · apply P.actual_density_on_supplied_forward_embeddings full conc σ hσ K t j ht S o m a π W'
      (fun i => Φ (i+m)) compact phys pos
    intro i w
    simpa only [Φ,Function.comp_apply,max_eq_right (Nat.le_add_left m i)] using
      inCore (i+m) (incl w)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
