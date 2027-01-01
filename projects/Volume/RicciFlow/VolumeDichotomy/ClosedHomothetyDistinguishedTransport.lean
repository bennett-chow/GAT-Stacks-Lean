/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedHomothetyRegularKernelDensity
import RicciFlow.VolumeDichotomy.ClosedNativeSliceDensityPotential
import RicciFlow.VolumeDichotomy.RegularSliceDistinguishedVolume

/-! # Transport of the distinguished probability along regular characteristics -/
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

private theorem native_open_distinguished_density
    (ord : Q.times.OrdConnected) (non : Q.times.Nontrivial)
    (later : ∀ t ∈ Q.times, ∃ s ∈ Q.times, t < s) (t : Q.times) (ht : (t : ℝ) ∈ interior Q.times)
    (n : ℕ) (U : Opens (SliceManifold Q.flow t n)) [SigmaCompactSpace U] :
    let e (x : U) := SliceManifold.toSlice (F := Q.flow) t.2 x.val
    let m := riemannianVolumeMeasure (𝓡 n) U ((SliceManifold.metric Q.flow t n).restrictOpen U)
    let k (x : U) := nonterminalDensity ord Q.conjugate (x.val : Q.flow.regularPart)
    Continuous k ∧ (Q.conjugate.probability t : Measure _).comap e =
      m.withDensity (fun x => ENNReal.ofReal (k x)) := by
  intro e m k
  let : SigmaCompactSpace (SliceManifold Q.flow t n) := SliceManifold.sigmaCompactSpace ord non
  let : BorelSpace (SliceManifold Q.flow t n) := borelSpace_borelOf _
  refine ⟨(nativeSlice_distinguished_density_positive_and_smooth Q ord ht n).2.1.continuous.comp
    continuous_subtype_val,?_⟩
  have all : nonterminalTimes Q.times = Q.times := by
    refine Subset.antisymm nonterminalTimes_subset (fun s hs =>
      mem_nonterminalTimes_iff.mpr ⟨hs,?_⟩)
    obtain ⟨r,hr,sr⟩ := later s hs
    exact fun greatest => sr.not_ge (greatest.2 hr)
  have identify (J : Set ℝ) (sub : J ⊆ Q.times) (hJ : J.OrdConnected) (eqJ : J = Q.times) :
      regularPartConjugateDensity sub hJ (Q.conjugate.restrict Q.flow sub) =
        regularPartConjugateDensity (Subset.rfl : Q.times ⊆ Q.times) ord
          (Q.conjugate.restrict Q.flow Subset.rfl) := by subst J; rfl
  have actual := comap_toSlice_distinguished_density ord non later Q.conjugate t.2 n
  rw [← identify _ nonterminalTimes_subset (ordConnected_nonterminalTimes ord) all] at actual
  exact comap_chart_density_on_open (SliceManifold.metric Q.flow t n) U
    (Q.conjugate.probability t : Measure _) (SliceManifold.measurableEmbedding_toSlice ord non t.2)
    (fun z => ENNReal.ofReal (nonterminalDensity ord Q.conjugate (z : Q.flow.regularPart))) actual

/-- A regular homothety carrying the calibrated density by its exact volume weight pushes
the distinguished probability on the complete source slice to the original target probability. -/
theorem distinguished_transport_of_regular_homothety_density
    (ord : Q.times.OrdConnected) (non : Q.times.Nontrivial)
    (later : ∀ t ∈ Q.times, ∃ s ∈ Q.times, t < s)
    (s t : Q.times) (hs : (s : ℝ) ∈ interior Q.times) (ht : (t : ℝ) ∈ interior Q.times) (n : ℕ)
    (U : Opens (SliceManifold Q.flow s n)) (V : Opens (SliceManifold Q.flow t n))
    [SigmaCompactSpace U] [SigmaCompactSpace V] (D : U ≃ₘ⟮𝓡 n, 𝓡 n⟯ V) {c : ℝ} (hc : 0 < c)
    (metric : Diffeomorph.pullbackMetricCross ((SliceManifold.metric Q.flow t n).restrictOpen V) D =
      scaleMetric (c ^ 2) (sq_pos_of_pos hc) ((SliceManifold.metric Q.flow s n).restrictOpen U))
    (φ : Q.flow.Slice s → Q.flow.Slice t) (meas : Measurable φ) :
    let e (x : U) := SliceManifold.toSlice (F := Q.flow) s.2 x.val
    let j (y : V) := SliceManifold.toSlice (F := Q.flow) t.2 y.val
    φ ∘ e = j ∘ D → (Q.conjugate.probability s : Measure _) (range e) = 1 →
    (Q.conjugate.probability t : Measure _) (range j) = 1 →
    (∀ x : U, nonterminalDensity ord Q.conjugate (x.val : Q.flow.regularPart) =
      c^n * nonterminalDensity ord Q.conjugate ((D x).val : Q.flow.regularPart)) →
    (Q.conjugate.probability s : Measure _).map φ = Q.conjugate.probability t := by
  intro e j agree full full' weight
  let : BorelSpace (SliceManifold Q.flow s n) := borelSpace_borelOf _
  let : BorelSpace (SliceManifold Q.flow t n) := borelSpace_borelOf _
  have emb : MeasurableEmbedding e := (SliceManifold.measurableEmbedding_toSlice ord non s.2).comp
    (U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel U))
  have emb' : MeasurableEmbedding j := (SliceManifold.measurableEmbedding_toSlice ord non t.2).comp
    (V.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel V))
  apply measure_transport_of_full_mass_chart_maps _ _ emb emb' full full' meas
    D.continuous.measurable agree
  have left := (native_open_distinguished_density Q ord non later s hs n U).2
  obtain ⟨cont,right⟩ := native_open_distinguished_density Q ord non later t ht n V
  change (Q.conjugate.probability s : Measure _).comap e = _ at left
  change (Q.conjugate.probability t : Measure _).comap j = _ at right
  rw [left,right]
  exact map_weighted_volume_of_regular_homothety _ _ D hc metric _ _ cont.measurable weight

end RicciFlow.VolumeDichotomy
