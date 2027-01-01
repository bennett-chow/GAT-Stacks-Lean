/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedHomothetyRegularKernelDensity
import RicciFlow.VolumeDichotomy.ClosedNativeSliceDensityPotential
import RicciFlow.VolumeDichotomy.ClosedNativeNonterminalDensityMeasure

/-! # The actual distinguished mass under a partial homothety between native regular slices -/
noncomputable section
open Set Function MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Integral.Measure Bamler Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
private local instance {X : Type*} [TopologicalSpace X] (U : Opens X) : MeasurableSpace U := borel U
private local instance {X : Type*} [TopologicalSpace X] (U : Opens X) : BorelSpace U := ⟨rfl⟩
universe u
variable {I : Set ℝ} (Q : MetricFlowPair.{u} I)


/-- At a single interior time the entire distinguished measure on any open regular
slice domain is the native conjugate density times its Riemannian volume. -/
theorem distinguished_density_on_native_open_slice
    (ord : Q.times.OrdConnected) (non : Q.times.Nontrivial) (t : Q.times)
    (ht : (t : ℝ) ∈ interior Q.times) (n : ℕ)
    (U : Opens (SliceManifold Q.flow t n)) [SigmaCompactSpace U] :
    let e (x : U) := SliceManifold.toSlice (F := Q.flow) t.2 x.val
    let m := riemannianVolumeMeasure (𝓡 n) U ((SliceManifold.metric Q.flow t n).restrictOpen U)
    let k (x : U) := nonterminalDensity ord Q.conjugate (x.val : Q.flow.regularPart)
    Continuous k ∧ (Q.conjugate.probability t : Measure _).comap e =
      m.withDensity (fun x => ENNReal.ofReal (k x)) := by
  intro e m k
  let : SigmaCompactSpace (SliceManifold Q.flow t n) := SliceManifold.sigmaCompactSpace ord non
  let : BorelSpace (SliceManifold Q.flow t n) := borelSpace_borelOf _
  have before : ¬ IsGreatest Q.times (t : ℝ) := by
    obtain ⟨a,b,⟨at',tb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp ht)
    obtain ⟨v,tv,vb⟩ := exists_between tb
    exact fun greatest => tv.not_ge (greatest.2 (sub ⟨at'.trans tv,vb⟩))
  refine ⟨(nativeSlice_distinguished_density_positive_and_smooth Q ord ht n).2.1.continuous.comp
    continuous_subtype_val, ?_⟩
  exact comap_chart_density_on_open (SliceManifold.metric Q.flow t n) U
    (Q.conjugate.probability t : Measure _) (SliceManifold.measurableEmbedding_toSlice ord non t.2)
    _ (comap_toSlice_nonterminal_density ord non Q.conjugate t.2 before n)

/-- A calibrated homothety between two open native slice domains transports the
distinguished mass on those domains in both directions. It can cross any number
of the original convergence charts along a surviving trajectory. -/
theorem distinguished_partial_transport_between_native_slice_domains
    (ord : Q.times.OrdConnected) (non : Q.times.Nontrivial)
    (s t : Q.times) (hs : (s : ℝ) ∈ interior Q.times) (ht : (t : ℝ) ∈ interior Q.times) (n : ℕ)
    (U : Opens (SliceManifold Q.flow s n)) (V : Opens (SliceManifold Q.flow t n))
    [SigmaCompactSpace U] [SigmaCompactSpace V] (D : U ≃ₘ⟮𝓡 n, 𝓡 n⟯ V) {c : ℝ} (hc : 0 < c)
    (metric : Diffeomorph.pullbackMetricCross ((SliceManifold.metric Q.flow t n).restrictOpen V) D =
      scaleMetric (c ^ 2) (sq_pos_of_pos hc) ((SliceManifold.metric Q.flow s n).restrictOpen U))
    (weight : ∀ x : U, nonterminalDensity ord Q.conjugate (x.val : Q.flow.regularPart) =
      c ^ n * nonterminalDensity ord Q.conjugate ((D x).val : Q.flow.regularPart)) :
    let e (x : U) := SliceManifold.toSlice (F := Q.flow) s.2 x.val
    let j (y : V) := SliceManifold.toSlice (F := Q.flow) t.2 y.val
    let μ : Measure _ := Q.conjugate.probability s
    let ν : Measure _ := Q.conjugate.probability t
    (μ.comap e).map D = ν.comap j ∧ (μ.comap e).map (j ∘ D) = ν.restrict (range j) ∧
      (ν.comap j).map (e ∘ D.symm) = μ.restrict (range e) := by
  intro e j μ ν
  let : BorelSpace (SliceManifold Q.flow s n) := borelSpace_borelOf _
  let : BorelSpace (SliceManifold Q.flow t n) := borelSpace_borelOf _
  have me : MeasurableEmbedding e := (SliceManifold.measurableEmbedding_toSlice ord non s.2).comp
    (U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel U))
  have mj : MeasurableEmbedding j := (SliceManifold.measurableEmbedding_toSlice ord non t.2).comp
    (V.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel V))
  obtain ⟨_, left⟩ := distinguished_density_on_native_open_slice Q ord non s hs n U
  obtain ⟨cont, right⟩ := distinguished_density_on_native_open_slice Q ord non t ht n V
  change μ.comap e = _ at left
  change ν.comap j = _ at right
  have eq : (μ.comap e).map D = ν.comap j := by
    rw [left, right]
    exact map_weighted_volume_of_regular_homothety _ _ D hc metric _ _ cont.measurable weight
  refine ⟨eq,?_,?_⟩
  · rw [← Measure.map_map mj.measurable D.continuous.measurable,eq,mj.map_comap]
  · rw [← eq,Measure.map_map (me.measurable.comp D.symm.continuous.measurable)
      D.continuous.measurable]
    have cancel : (e ∘ D.symm) ∘ D = e := funext fun x => congrArg e (D.symm_apply_apply x)
    rw [cancel, me.map_comap]

end RicciFlow.VolumeDichotomy
