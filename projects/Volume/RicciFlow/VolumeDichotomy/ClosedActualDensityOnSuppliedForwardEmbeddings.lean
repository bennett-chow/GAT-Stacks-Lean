/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalForwardEmbeddingWithMetricGauges
import RicciFlow.VolumeDichotomy.ClosedForwardDensityOnPhysicalCores
import RicciFlow.VolumeDichotomy.ClosedNativeSliceDensityPotential
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientChartDensity
import RicciFlow.VolumeDichotomy.ClosedRegularSliceForwardFromPhysicalCores
import RicciFlow.VolumeDichotomy.ClosedOriginalSubsequenceSmoothLocus

/-! # Density on a prescribed common forward embedding -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Uniform convergence of the physical densities for a supplied inverse on the given
finite cores. The same maps may be chosen for smooth metric comparison. -/
theorem actual_density_on_supplied_forward_embeddings (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : (P.originalOpenPairs none).times) :
    let n := Module.finrank ℝ E
    let V := P.originalAtlasSliceDomain σ K t n
    let e (x : V) := SliceManifold.toSlice (F := (P.originalOpenPairs none).flow) t.2 x.val
    ∀ {Z : Type*} [Finite Z] (j : Z → ι) (ht : ∀ k, t.val ∈ interior (K (j k)).lim.times)
      (S : ∀ k, Set (K (j k)).lim.Carrier) (o m : ℕ) (a : ∀ k, ℕ → (K (j k)).lim.Carrier → N)
      (π : ℕ → N → V) (W : Opens V) (Φ : ℕ → W → N), (∀ k, IsCompact (S k)) →
      (∀ k i, ∃ hi : t.val ∈ ((K (j k)).chart (i+o)).times, ∀ x,
        a k i x = (((K (j k)).chart (i+o)).slice ⟨t,hi⟩ ((K (j k)).toCarrier (i+o) x)).val) →
      (∀ k, TendstoUniformlyOn (fun i x => e (π i (a k i x)))
        ((K (j k)).lim.slice ⟨t,interior_subset (ht k)⟩) atTop (S k)) →
      (∀ i (x : W), Φ i x ∈ ⋃ k, a k (i+m) '' interior (S k) ∧ π (i+m) (Φ i x) = x) →
      ∀ H : Set W, IsCompact H → TendstoUniformlyOn
        (fun i w => P.sliceKernelDensity t (σ (i+(m+o))) (Φ i w))
        (fun w => nonterminalDensity
          ((P.original_strict_past_setting full conc).ordConnected_times none)
          (P.originalOpenPairs none).conjugate ⟨t,e w.val⟩) atTop H := by
  classical
  intro n V e Z _ j ht S o m a π W Φ compact phys positions invers H cH
  let A := P.originalOpenPairs none
  let hI := (P.original_strict_past_setting full conc).ordConnected_times none
  let f (x : A.flow.Slice t) := nonterminalDensity hI A.conjugate ⟨t,x⟩
  let b (k : Z) := (K (j k)).lim.slice ⟨t,interior_subset (ht k)⟩
  let row (i : ℕ) := P.sliceKernelDensity t (σ ((i+m)+o))
  let emb := SliceManifold.toSlice (F := A.flow) (n := n) t.2
  have embedding := (SliceManifold.isOpenEmbedding_toSlice_of_ne_zero
    (F := A.flow) t.2 (NeZero.ne n)).isEmbedding
  have op : IsOpen A.times := (P.originalOpenPairs_times full none).symm ▸ isOpen_Iio
  have it : (t : ℝ) ∈ interior A.times := mem_interior_iff_mem_nhds.mpr (op.mem_nhds t.2)
  have cf : ContinuousOn f (range emb) := by
    rw [← image_univ]
    apply embedding.isInducing.continuousOn_image_iff.mpr
    have same (x : SliceManifold A.flow t n) : f (emb x) =
        nonterminalDensity hI A.conjugate (x : A.flow.regularPart) :=
      congrArg (nonterminalDensity hI A.conjugate) (SliceManifold.mk_toSlice t.2 x)
    exact (show f ∘ emb = _ from funext same).symm ▸
      (nativeSlice_distinguished_density_positive_and_smooth A hI it n).2.1.continuous.continuousOn
  have density (k : Z) : TendstoUniformlyOn (fun i z => row i (a k (i+m) z))
      (f ∘ b k) atTop (S k) := by
    let B := K (j k)
    let pts (x : B.lim.Carrier) := ((t : ℝ),x)
    have cmp := P.original_strict_past_actual_density_converges full conc σ hσ B
    have cB := (compact k).image (continuous_const.prodMk continuous_id :
      Continuous pts)
    have fit : pts '' S k ⊆ {z : ℝ × B.lim.Carrier | z.1 ∈ interior B.lim.times} := by
      rintro _ ⟨z,_,rfl⟩
      exact ht k
    have unif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact cB).mp (cmp.mono fit)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε pos
    have shift : Tendsto (fun i : ℕ => (i+m)+o) atTop atTop :=
      (tendsto_add_atTop_nat o).comp (tendsto_add_atTop_nat m)
    filter_upwards [shift.eventually (Metric.tendstoUniformlyOn_iff.mp unif ε pos)] with i hi z hz
    obtain ⟨atTime,actual⟩ := phys k (i+m)
    have test := hi (pts z) ⟨z,hz,rfl⟩
    change dist (f (b k z)) (row i (a k (i+m) z)) < ε
    simpa only [pts,SmoothConvergence.pullFun,dite_eq_left atTime,
      dite_eq_left (interior_subset (ht k)),Function.comp_apply,id_eq,actual,row,b,B,f,hI,A,
      Option.map_none,RegularChart.toSpaceTime] using test
  have pos k : TendstoUniformlyOn (fun i z => e (π (i+m) (a k (i+m) z))) (b k) atTop (S k) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    exact (tendsto_add_atTop_nat m).eventually (Metric.tendstoUniformlyOn_iff.mp (positions k) ε he)
  have land : (fun x : W => e x.val) '' H ∪ ⋃ k, b k '' S k ⊆ range emb := by
    rintro x (⟨w,_,rfl⟩|hit)
    · exact ⟨w.val.val,rfl⟩
    · obtain ⟨k,y,_,rfl⟩ := mem_iUnion.mp hit
      obtain ⟨v,_,_,_,idv⟩ := P.original_whole_chart_in_native_slice σ K t (j k) (ht k) y
      exact ⟨(v y).val,idv y⟩
  have recover (i : ℕ) (x : W) : Φ i x ∈ ⋃ k, a k (i+m) '' S k ∧ e (π (i+m) (Φ i x)) = e x.val :=
    ⟨iUnion_mono (fun k => image_mono interior_subset) (invers i x).1,
      congrArg e (invers i x).2⟩
  have cv := closedForward_uniform_density_on_compact_of_physical_cores H cH
    (fun x : W => e x.val) ((embedding.continuous.comp continuous_subtype_val).comp
      continuous_subtype_val) S compact b (fun k => ((K (j k)).lim.continuous_slice _).continuousOn)
    (fun k i => a k (i+m)) (fun i => e ∘ π (i+m)) Φ f (cf.mono land) row pos density
    (.of_forall fun i x _ => recover i x)
  change TendstoUniformlyOn (fun i w => P.sliceKernelDensity t (σ (i+(m+o))) (Φ i w))
    (f ∘ fun w : W => e w.val) atTop H
  simpa only [row,Nat.add_assoc] using cv

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
