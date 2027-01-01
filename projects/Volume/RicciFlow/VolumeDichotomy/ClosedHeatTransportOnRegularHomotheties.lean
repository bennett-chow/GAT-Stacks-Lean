/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedHomothetyRegularKernelDensity

/-! # Heat transport on the metric completion of the original regular slice -/
noncomputable section
open Set Function MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Integral.Measure Bamler Bamler.MetricFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
private local instance {A : Type*} [TopologicalSpace A] (U : Opens A) : MeasurableSpace U := borel U
private local instance {A : Type*} [TopologicalSpace A] (U : Opens A) : BorelSpace U := ⟨rfl⟩
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

private theorem native_open_kernel_density (ord : I.OrdConnected) (non : I.Nontrivial)
    (past : ∀ t ∈ I, ∃ s ∈ I, s < t) (s t : I) (st : s < t) (n : ℕ)
    (V : Opens (SliceManifold F s n)) [SigmaCompactSpace V] (p : F.Slice t) :
    let e (x : V) := SliceManifold.toSlice (F := F) s.2 x.val
    let m := riemannianVolumeMeasure (𝓡 n) V ((SliceManifold.metric F s n).restrictOpen V)
    let k (x : V) := F.regularPartHeatKernel ⟨t,p⟩ (x.val : F.regularPart)
    Continuous k ∧ (F.kernel s t st.le p).comap e =
      m.withDensity (fun x => ENNReal.ofReal (k x)) := by
  intro e m k
  let : SigmaCompactSpace (SliceManifold F s n) := SliceManifold.sigmaCompactSpace ord non
  let : BorelSpace (SliceManifold F s n) := borelSpace_borelOf _
  obtain ⟨cont,_,actual⟩ := closedRegularSlice_actual_kernel_density ord non past ⟨t,p⟩ s st n
  refine ⟨cont.comp continuous_subtype_val,?_⟩
  have meas := comap_chart_density_on_open (SliceManifold.metric F s n) V (F.kernel s t st.le p)
    (SliceManifold.measurableEmbedding_toSlice ord non s.2)
    (fun z => ENNReal.ofReal (F.regularPartHeatKernel ⟨t,p⟩ (z : F.regularPart))) actual
  exact meas

/-- The two-point scaling law on two regular charts at a dense set of poles suffices for
covariance of the ambient transition kernel at every pole, including singular ones. All
densities and chart inclusion maps are those of the given flow. -/
theorem kernel_transport_of_regular_homothety_density
    (ord : I.OrdConnected) (non : I.Nontrivial) (past : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (s t s' t' : I) (st : s < t) (st' : s' < t') (n : ℕ)
    (U : Opens (SliceManifold F s n)) (V : Opens (SliceManifold F s' n))
    [SigmaCompactSpace U] [SigmaCompactSpace V] (D : U ≃ₘ⟮𝓡 n, 𝓡 n⟯ V)
    {c : ℝ} (hc : 0 < c)
    (metric : Diffeomorph.pullbackMetricCross ((SliceManifold.metric F s' n).restrictOpen V) D =
      scaleMetric (c ^ 2) (sq_pos_of_pos hc) ((SliceManifold.metric F s n).restrictOpen U))
    (φ : F.Slice s → F.Slice s') (ψ : F.Slice t → F.Slice t') (cφ : Continuous φ)
    (cψ : Continuous ψ) {A : Type*} (k : A → F.Slice t) (dense : DenseRange k) :
    let e (x : U) := SliceManifold.toSlice (F := F) s.2 x.val
    let j (x : V) := SliceManifold.toSlice (F := F) s'.2 x.val
    φ ∘ e = j ∘ D → (∀ p, F.kernel s t st.le (k p) (range e) = 1) →
      (∀ p, F.kernel s' t' st'.le (ψ (k p)) (range j) = 1) →
      (∀ p (x : U), F.regularPartHeatKernel ⟨t,k p⟩ (x.val : F.regularPart) =
        c ^ n * F.regularPartHeatKernel ⟨t',ψ (k p)⟩ ((D x).val : F.regularPart)) →
      ∀ x, (F.kernel s t st.le x).map φ = F.kernel s' t' st'.le (ψ x) := by
  intro e j agree mass mass' density
  let : BorelSpace (SliceManifold F s n) := borelSpace_borelOf _
  let : BorelSpace (SliceManifold F s' n) := borelSpace_borelOf _
  have emb : MeasurableEmbedding e := (SliceManifold.measurableEmbedding_toSlice ord non s.2).comp
    (U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel U))
  have emb' : MeasurableEmbedding j := (SliceManifold.measurableEmbedding_toSlice ord non s'.2).comp
    (V.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel V))
  apply kernel_transport_of_dense_regular_poles F F st.le st'.le emb emb' k dense
    cφ cψ D.continuous.measurable agree mass mass'
  intro p
  obtain ⟨_,left⟩ := native_open_kernel_density ord non past s t st n U (k p)
  obtain ⟨rightCont,right⟩ := native_open_kernel_density ord non past s' t' st' n V (ψ (k p))
  change (F.kernel s t st.le (k p)).comap e = _ at left
  change (F.kernel s' t' st'.le (ψ (k p))).comap j = _ at right
  rw [left,right]
  exact map_weighted_volume_of_regular_homothety _ _ D hc metric _ _ rightCont.measurable
    (density p)

end RicciFlow.VolumeDichotomy
