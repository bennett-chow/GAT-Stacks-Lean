/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularVolumeOnNativeSlice
import RicciFlow.VolumeDichotomy.ClosedRegularSliceKernelPotential
import RicciFlow.VolumeDichotomy.RegularSliceDistinguishedDensity

/-! # The actual transition kernel on an entire native regular slice

Bamler II, Theorem 9.12(f) supplies the chart density of the transition
from a specified later pole. The local isometries agree on the native
slice metric, so these measure identities extend over the entire regular
slice of each dimension and over its arbitrary open submanifolds.
-/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure
open Bamler Bamler.MetricFlow RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] borelOf
private local instance {X : Type*} [TopologicalSpace X] (V : Opens X) :
    MeasurableSpace V := borel V
private local instance {X : Type*} [TopologicalSpace X] (V : Opens X) : BorelSpace V := ⟨rfl⟩

variable {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (p : F.SpaceTime) (t : I) (before : (t : ℝ) < p.time) (n : ℕ)

include hI hIn hIl

/-- Pulling the actual kernel back to the native regular slice gives its
ordinary Riemannian volume weighted by the original two-point heat density. -/
theorem closedRegularSlice_actual_kernel_density :
    let := SliceManifold.sigmaCompactSpace (F := F) (t := (t : ℝ)) (n := n) hI hIn
    let e := SliceManifold.toSlice (F := F) (n := n) t.2
    let μ := F.kernel t p.time before.le p.point
    let g := SliceManifold.metric F t n
    let k (z : SliceManifold F t n) := F.regularPartHeatKernel p (z : F.regularPart)
    Continuous k ∧ (∀ z, 0 ≤ k z) ∧ μ.comap e =
      (riemannianVolumeMeasure (𝓡 n) (SliceManifold F t n) g).withDensity
        (fun z => ENNReal.ofReal (k z)) := by
  let S := SliceManifold F t n
  let : SigmaCompactSpace S := SliceManifold.sigmaCompactSpace hI hIn
  let : BorelSpace S := borelSpace_borelOf S
  let e := SliceManifold.toSlice (F := F) (n := n) t.2
  let μ := F.kernel t p.time before.le p.point
  let g := SliceManifold.metric F t n
  let k (z : S) := F.regularPartHeatKernel p (z : F.regularPart)
  let ν := (riemannianVolumeMeasure (𝓡 n) S g).withDensity (fun z => ENNReal.ofReal (k z))
  have he : MeasurableEmbedding e := SliceManifold.measurableEmbedding_toSlice hI hIn t.2
  change Continuous k ∧ (∀ z, 0 ≤ k z) ∧ μ.comap e = ν
  refine ⟨continuous_iff_continuousAt.mpr ?_, ?_, ?_⟩
  · intro z
    obtain ⟨φ,⟨ht,hn⟩,a,rfl⟩ := z.exists_eq_toSliceManifold
    let i := φ.toSliceManifold ht hn
    have hi : Topology.IsOpenEmbedding i := φ.isOpenEmbedding_toSliceManifold ht hn
    have eqn (b : φ.Carrier) : k (i b) = φ.kernelDensity p t b :=
      regularPartHeatKernel_toSpaceTime_eq hI hIl φ p ht before b
    have hτ := φ.mem_kernelTimes_of_mem_nhdsWithin hI ht.2 t.2 p.time.2 before
    change Tendsto k (𝓝 (i a)) (𝓝 (k (i a)))
    rw [← hi.map_nhds_eq, tendsto_map'_iff, eqn a]
    exact ((φ.continuous_kernelDensity p hτ).tendsto a).congr fun b => (eqn b).symm
  · intro z
    exact regularPartHeatKernel_nonneg hI hIl (z : F.regularPart).property
      (z.time_val.trans_lt before)
  · have localEq (z : S) : ∃ U ∈ 𝓝 z, (μ.comap e).restrict U = ν.restrict U := by
      obtain ⟨φ,⟨ht,hn⟩,a,rfl⟩ := z.exists_eq_toSliceManifold
      let i := φ.toSliceManifold ht hn
      let : BorelSpace φ.Carrier := borelSpace_borelOf _
      have hi : Topology.IsOpenEmbedding i := φ.isOpenEmbedding_toSliceManifold ht hn
      have hm : MeasurableEmbedding i := hi.measurableEmbedding
      have emb := φ.measurableEmbedding_slice_of_sigmaCompact ht.1
      have density := comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl φ p ht before
      refine ⟨range i, hi.isOpen_range.mem_nhds (mem_range_self a), ?_⟩
      have inner : (μ.comap e).comap i = ν.comap i := by
        ext A hA
        rw [hm.comap_apply, he.comap_apply, ← image_comp, hm.comap_apply]
        change μ (φ.slice ⟨t,ht.1⟩ '' A) = ν (i '' A)
        rw [← emb.comap_apply μ, density, withDensity_apply _ hA]
        change _ = ((riemannianVolumeMeasure (𝓡 n) S g).withDensity
          (fun z => ENNReal.ofReal (k z))) (i '' A)
        rw [withDensity_apply _ (hm.measurableSet_image.mpr hA)]
        exact (setLIntegral_image_of_injective_local_isometry (φ.metric t) g i
          (φ.isLocalDiffeomorph_toSliceManifold ht hn) hi.injective
          (fun b v w => (φ.inner_sliceMetric_toSliceManifold ht hn b v w).symm) A
          (fun z => ENNReal.ofReal (k z))).symm
      simpa only [hm.map_comap] using congrArg (Measure.map i) inner
    choose U hU eq using localEq
    obtain ⟨D,hD,cover⟩ := countable_cover_nhds_of_sigmaCompact hU
    exact Measure.ext_of_biUnion_eq_univ hD cover fun z _ => eq z

/-- Integration and integrability of any moving-pole observable on an open
part of the regular slice use exactly the same kernel and comparison map. -/
theorem closedRegularSlice_open_kernel_integral (V : Opens (SliceManifold F t n))
    [SigmaCompactSpace V] (f : V → ℝ) :
    let e := SliceManifold.toSlice (F := F) (n := n) t.2 ∘ (Subtype.val : V → _)
    let μ := (F.kernel t p.time before.le p.point).comap e
    let m := riemannianVolumeMeasure (𝓡 n) V ((SliceManifold.metric F t n).restrictOpen V)
    let k (z : V) := F.regularPartHeatKernel p (z.val : F.regularPart)
    (Integrable f μ ↔ Integrable (fun z => k z * f z) m) ∧
      (∫ z, f z ∂μ) = ∫ z, k z * f z ∂m := by
  intro e μ m k
  let S := SliceManifold F t n
  let : SigmaCompactSpace S := SliceManifold.sigmaCompactSpace hI hIn
  let : BorelSpace S := borelSpace_borelOf _
  have ⟨cont,nonneg,density⟩ := closedRegularSlice_actual_kernel_density hI hIn hIl p t before n
  have meas : Measurable (fun z : V => ENNReal.ofReal (k z)) :=
    (cont.comp continuous_subtype_val).measurable.ennreal_ofReal
  have pulled := comap_chart_density_on_open (SliceManifold.metric F t n) V
    (F.kernel t p.time before.le p.point) (SliceManifold.measurableEmbedding_toSlice hI hIn t.2)
    (fun z => ENNReal.ofReal (F.regularPartHeatKernel p (z : F.regularPart))) density
  change μ = m.withDensity (fun z => ENNReal.ofReal (k z)) at pulled
  have finite : ∀ᵐ x ∂m, ENNReal.ofReal (k x) < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  rw [pulled, integrable_withDensity_iff_integrable_smul' meas finite,
    integral_withDensity_eq_integral_toReal_smul meas finite]
  have realValue (x : V) : (ENNReal.ofReal (k x)).toReal = k x :=
    ENNReal.toReal_ofReal (nonneg x.val)
  constructor <;> simp only [realValue, smul_eq_mul]

end RicciFlow.VolumeDichotomy
