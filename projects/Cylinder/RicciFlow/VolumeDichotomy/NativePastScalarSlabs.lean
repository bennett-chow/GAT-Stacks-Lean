/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.WholePastNativeGeometry
import RicciFlow.VolumeDichotomy.WorldlineScalarSlab
import RicciFlow.VolumeDichotomy.FlowBoxCurvatureTransfer

/-! # Uniform scalar bounds on compact slabs of the whole native ancient limit -/
noncomputable section
open Set TopologicalSpace Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u

/-- The scalar constants of individual complete slices give a single constant
on every compact slab strictly before the terminal time. The proof uses the
actual common forward flow box and its surjection onto every intermediate slice. -/
theorem native_uniform_scalar_on_past_slab
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (hin : (Iio h).Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (hall : ∀ t : Iio h, ∀ y : F.Slice t, F.HasLocalDimension ⟨t, y⟩ 4)
    (hint : F.IsIntrinsic) (hne : ∀ t : Iio h, Nonempty (F.Slice t))
    (hcone : AmbientRegularCurvatureCone F) {C : ℝ} (hC : 0 ≤ C)
    (htime : ForwardFlowBoxScalarControl F ordConnected_Iio hin hc 4 C)
    {a b : ℝ} (hab : a ≤ b) (hb : b < h)
    (hscalar : ∀ t ∈ Icc a b, ∃ K : ℝ, ∀ y : SliceManifold F t 4,
      metricScalarAt (SliceManifold.metric F t 4) y ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a b, ∀ y : SliceManifold F t 4,
      metricScalarAt (SliceManifold.metric F t 4) y ≤ B := by
  let A : Opens (SliceManifold F a 4) := ⊤
  let G := SliceManifold.flowBoxMetric ordConnected_Iio hin hc A
  let S := fun (x : A) (t : ℝ) => metricScalarAt (G t) x
  have hsub : Icc a b ⊆ Iio h := fun _ ht => ht.2.trans_lt hb
  have hmut {s r : ℝ} (hs : s ∈ Icc a b) (hr : r ∈ Icc a b) (x : SliceManifold F s 4) :=
    slice_survival_on_scalar_bounded_interval hin hc hint hne hall hcone hC htime
      ordConnected_Icc hsub hscalar hs hr x
  have ha' : a ∈ interior (Iio h) := isOpen_Iio.interior_eq.ge (hab.trans_lt hb : a ∈ Iio h)
  have hb' : b ∈ interior (Iio h) := isOpen_Iio.interior_eq.ge (hb : b ∈ Iio h)
  have ha := left_mem_Icc.mpr hab
  have hφ (t : ℝ) (ht : t ∈ Icc a b) (x : A) :=
    (full_flowBox_curvature_at hin hc (hmut ha ht) x).1
  obtain ⟨B,hB,hbound⟩ := scalar_worldlines_bounded_on_compact_slab S hab hC
    (htime.continuous a b ha' hb' hab)
    (fun x t ht => by
      change 0 ≤ metricScalarAt (G t) x
      rw [hφ t ht x]
      exact metricScalarAt_nonnegative_of_curvatureOperator_nonnegative _ _
        (sliceMetric_cone_of_regular_charts F ordConnected_Iio hin t 4
          (fun ψ hs => hcone ψ t hs) _))
    (htime.derivative a b ha' hb' hab)
    (fun t ht => by
      obtain ⟨K,hK⟩ := hscalar t ht
      refine ⟨K,?_⟩
      intro x
      change metricScalarAt (G t) x ≤ K
      rw [hφ t ht x]
      exact hK _)
  refine ⟨B,hB,?_⟩
  intro t ht y
  obtain ⟨e,_,he⟩ := exists_full_slice_diffeomorph_of_mutual_survival hin hc
    (hmut ha ht) (hmut ht ha)
  obtain ⟨x,rfl⟩ := e.surjective y
  have hG : Diffeomorph.pullbackMetricCross (SliceManifold.metric F t 4) e = G t := he
  have hs := hbound x t ht
  change metricScalarAt (G t) x ≤ B at hs
  rwa [← hG,metricScalar_cross] at hs

end RicciFlow.VolumeDichotomy
