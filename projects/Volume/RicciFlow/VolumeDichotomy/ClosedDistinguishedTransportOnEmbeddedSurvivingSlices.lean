/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedDistinguishedPartialTransportOfNativeSliceDomains

/-! # Transport on the actual embedded survivor domains in the two clock fibers -/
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


/-- On an open portion of the embedded regular fiber, the spacetime slice measure
pulls back to the same actual density and twice-restricted native metric. -/
theorem embedded_regular_slice_patch_density (ord : Q.times.OrdConnected) (non : Q.times.Nontrivial)
    (s : Q.times) (hs : (s : ℝ) ∈ interior Q.times) (n : ℕ)
    (V : Opens (SliceManifold Q.flow s n)) [SigmaCompactSpace V] (U : Opens V) [SigmaCompactSpace U]
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (e : V → X) (me : MeasurableEmbedding e)
    (pull : μ.comap e = (Q.conjugate.probability s : Measure _).comap
      (fun y : V => SliceManifold.toSlice (F := Q.flow) s.2 y.val)) :
    let g := ((SliceManifold.metric Q.flow s n).restrictOpen V).restrictOpen U
    let k (x : U) := nonterminalDensity ord Q.conjugate (x.val.val : Q.flow.regularPart)
    Continuous k ∧ μ.comap (e ∘ (Subtype.val : U → V)) =
      (riemannianVolumeMeasure (𝓡 n) U g).withDensity (fun x => ENNReal.ofReal (k x)) := by
  intro g k
  obtain ⟨cont, law⟩ := distinguished_density_on_native_open_slice Q ord non s hs n V
  let gV := (SliceManifold.metric Q.flow s n).restrictOpen V
  let kV (y : V) := nonterminalDensity ord Q.conjugate (y.val : Q.flow.regularPart)
  change Continuous kV at cont
  refine ⟨cont.comp continuous_subtype_val,?_⟩
  have restricted := comap_chart_density_on_open (d := n) (D := V) gV U μ (φ := e) me
    (fun y => ENNReal.ofReal (kV y)) (pull.trans law)
  exact restricted

/-- A calibrated homothety on the actual open survivor domains transports the
spacetime slice measure restricted to the source image onto the measure on the target
image. The endpoint map and the density use the same prescribed fiber embeddings. -/
theorem embedded_survivor_transport_of_calibrated_homothety
    (ord : Q.times.OrdConnected) (non : Q.times.Nontrivial)
    (s t : Q.times) (hs : (s : ℝ) ∈ interior Q.times) (ht : (t : ℝ) ∈ interior Q.times) (n : ℕ)
    (V : Opens (SliceManifold Q.flow s n)) (V' : Opens (SliceManifold Q.flow t n))
    [SigmaCompactSpace V] [SigmaCompactSpace V'] (U : Opens V) (W : Opens V')
    [SigmaCompactSpace U] [SigmaCompactSpace W] (D : U ≃ₘ⟮𝓡 n, 𝓡 n⟯ W)
    {X : Type*} [MeasurableSpace X] (μ ν : Measure X) (e : V → X) (j : V' → X)
    (me : MeasurableEmbedding e) (mj : MeasurableEmbedding j)
    (source : μ.comap e = (Q.conjugate.probability s : Measure _).comap
      (fun y : V => SliceManifold.toSlice (F := Q.flow) s.2 y.val))
    (target : ν.comap j = (Q.conjugate.probability t : Measure _).comap
      (fun y : V' => SliceManifold.toSlice (F := Q.flow) t.2 y.val))
    (Φ : X → X) (meas : Measurable Φ) (endpoint : ∀ x : U, Φ (e x.val) = j (D x).val)
    {c : ℝ} (hc : 0 < c) :
    let gs := ((SliceManifold.metric Q.flow s n).restrictOpen V).restrictOpen U
    let gt := ((SliceManifold.metric Q.flow t n).restrictOpen V').restrictOpen W
    Diffeomorph.pullbackMetricCross gt D = scaleMetric (c ^ 2) (sq_pos_of_pos hc) gs →
      (∀ x : U, nonterminalDensity ord Q.conjugate (x.val.val : Q.flow.regularPart) =
        c ^ n * nonterminalDensity ord Q.conjugate ((D x).val.val : Q.flow.regularPart)) →
      (μ.restrict (range (e ∘ (Subtype.val : U → V)))).map Φ =
        ν.restrict (range (j ∘ (Subtype.val : W → V'))) := by
  intro gs gt metric weight
  let i := e ∘ (Subtype.val : U → V)
  let k := j ∘ (Subtype.val : W → V')
  have mi : MeasurableEmbedding i := me.comp
    (U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel U))
  have mk : MeasurableEmbedding k := mj.comp
    (W.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel W))
  obtain ⟨_, left⟩ := embedded_regular_slice_patch_density Q ord non s hs n V U μ e me source
  obtain ⟨cont, right⟩ := embedded_regular_slice_patch_density Q ord non t ht n V' W ν j mj target
  change μ.comap i = _ at left
  change ν.comap k = _ at right
  have law : (μ.comap i).map D = ν.comap k := by
    rw [left,right]
    exact map_weighted_volume_of_regular_homothety gs gt D hc metric _ _ cont.measurable weight
  have same : Φ ∘ i = k ∘ D := funext endpoint
  rw [← mi.map_comap,Measure.map_map meas mi.measurable,same,
    ← Measure.map_map mk.measurable D.continuous.measurable,law,mk.map_comap]

end RicciFlow.VolumeDichotomy
