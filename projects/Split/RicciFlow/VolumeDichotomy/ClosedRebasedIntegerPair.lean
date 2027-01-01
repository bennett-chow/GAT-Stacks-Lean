/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRebasedKernelCoordinates
import RicciFlow.Bamler.MetricFlow.PairIsometry

/-! # Identification of a based closed rescaling on an integer-depth slab

A native based past omits its pole time. The closed-pole row has the extra
Dirac slice at zero. The isometry respects the distinguished measure and
every transition on the entire common strict past, whose complement has
zero time measure on both sides.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance {I : Set ℝ} (F : MetricFlow.{u} I) (s : I) :
    BorelSpace (F.Slice s) := F.borelSpace s
variable {h : ℝ} (hh : 0 ≤ h) (n : ℕ) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
  (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier) (p : N)
private abbrev row := closedPoleHeatPair hh n g hg p
variable (b : (row hh n g hg p).times) (z : (row hh n g hg p).flow.Slice b)
  (c : ℝ≥0) [NeZero c] (k : ℕ)
private abbrev based := (row hh n g hg p).flow.rescaledPointedPair b z c
private abbrev window (k : ℕ) := (closedPoleSlab k 0 (le_refl 0)).carrier
variable (hw : MapsTo (fun t : ℝ => (b : ℝ) + t / (c : ℝ) ^ 2)
  (window k) (closedPoleSlab n h hh).carrier)

private theorem preclock (t : ℝ) :
    (t - (-((c : ℝ)^2*(b : ℝ))))/(c : ℝ)^2 = (b : ℝ) + t / (c : ℝ)^2 := by
  rw [sub_neg_eq_add,add_div,mul_div_cancel_left₀ _ (sq_scale_pos (c := c)).ne',add_comm]

include hw in
/-- The admitted normalized source domain, including its terminal time. -/
theorem rebasedClosed_integerWindow_subset :
    window k ⊆ parabolicTimes ((closedPoleSlab n h hh).carrier ∩ Iic (b : ℝ))
      c (-((c : ℝ)^2*b)) := by
  intro t ht
  change (t-(-((c : ℝ)^2*(b : ℝ))))/(c : ℝ)^2 ∈ _ ∩ Iic (b : ℝ)
  rw [preclock hh n g hg p b c]
  exact ⟨hw ht,add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg ht.2 (sq_nonneg _))⟩

/-- One genuine integer-depth closed flow presents the based parabolic row
on its normalized window, up to the null terminal slice. -/
def rebasedClosed_integerPairIsometry (hb : (b : ℝ) < h) :
    let G := rescaledMetricFamily g ((c : ℝ)^2) (sq_scale_pos (c := c)) b
    let hG := closed_rescaled_ricciFlowOn g hg ((c : ℝ)^2) (sq_scale_pos (c := c)) b k hw
    AEIsometry ((based hh n g hg p b z c).restrict
      (rebasedClosed_integerWindow_subset hh n g hg p b c k hw))
      (closedPoleHeatPair (le_refl 0) k G hG z.val) := by
  intro G hG
  let P := based hh n g hg p b z c
  let Q := closedPoleHeatPair (le_refl 0) k G hG z.val
  let : ∀ t : Q.times, MeasurableSpace (Q.flow.Slice t) := Q.flow.measurableSpace
  let : ∀ t : Q.times, BorelSpace (Q.flow.Slice t) := Q.flow.borelSpace
  let U := window k ∩ Iio (0 : ℝ)
  have hold {t : ℝ} (ht : t ∈ U) : t ∈ P.times := by
    change (t-(-((c : ℝ)^2*(b : ℝ))))/(c : ℝ)^2 ∈ _ ∩ Iio (b : ℝ)
    rw [preclock hh n g hg p b c]
    exact ⟨hw ht.1,add_lt_of_neg_right _ (div_neg_of_neg_of_pos ht.2 (sq_scale_pos (c := c)))⟩
  let os := fun t : U => (⟨t,hold t.property⟩ : P.times)
  let ns := fun t : U => (⟨t,t.property.1⟩ : Q.times)
  let e := fun t : U =>
    (rebasedClosedFullSliceIsometry hh n g hg p b hb z c (os t)).trans
      (closedPoleFullSliceIsometry (le_refl 0) k G hG z.val (ns t) t.property.2).symm
  have ecoord (t : U) (x : P.flow.Slice (os t)) :
      ((e t x).val : N) = x.val.val.val := by
    let iso := closedPoleFullSliceIsometry (le_refl 0) k G hG z.val (ns t) t.property.2
    exact (closedPoleFullSliceIsometry_coordinates (le_refl 0) k G hG z.val (ns t)
      t.property.2 (e t x)).symm.trans (by
        change (RiemannianSlice.ofManifold (G t)).symm
          (iso (iso.symm (rebasedClosedFullSliceIsometry hh n g hg p b hb z c (os t) x))) = _
        rw [iso.apply_symm_apply]
        rfl)
  have emb (t : U) : MeasurableEmbedding (fun y : Q.flow.Slice (ns t) => (y.val : N)) := by
    let iso := closedPoleFullSliceIsometry (le_refl 0) k G hG z.val (ns t) t.property.2
    exact (((RiemannianSlice.homeomorph (G t)).symm.trans
      (Homeomorph.refl N)).measurableEmbedding).comp iso.toHomeomorph.measurableEmbedding
  let nullTop : volume (window k \ U) = 0 := by
    apply measure_mono_null (t := {(0 : ℝ)}) _ (measure_singleton _)
    intro s hs
    exact le_antisymm hs.1.2 (not_lt.mp (fun h => hs.2 ⟨hs.1,h⟩))
  refine {
    times := U
    subset_left := fun _ ht => ⟨ht.1,hold ht⟩
    subset_right := inter_subset_left
    null_left := by
      apply measure_mono_null (t := window k \ U) ?_ nullTop
      intro t ht
      exact ⟨ht.1.1,ht.2⟩
    null_right := nullTop
    iso := { slice := e, map_kernel := ?_ }
    map_probability := ?_ }
  · intro s t hst x
    apply (emb s).map_injective
    change ((P.flow.kernel (os s) (os t) hst x).map (e s)).map
      (fun y : Q.flow.Slice (ns s) => (y.val : N)) =
      (Q.flow.kernel (ns s) (ns t) hst (e t x)).map (fun y => (y.val : N))
    rw [Measure.map_map (emb s).measurable (e s).continuous.measurable]
    change ((P.flow.kernel (os s) (os t) hst x).map
      ((fun y : Q.flow.Slice (ns s) => (y.val : N)) ∘ e s)) = _
    rw [show ((fun y : Q.flow.Slice (ns s) => (y.val : N)) ∘ e s) = (fun y => y.val.val.val)
      from funext (ecoord s)]
    rw [rebasedClosed_map_transition_to_manifold (N := N),
      closedPoleHeatPair_map_transition (N := N) (le_refl 0) k G hG z.val (ns s) (ns t) hst,
      closed_rescaled_conjugateKernelMeasure_eq g hg ((c : ℝ)^2) (sq_scale_pos (c := c))
        b k hw s.property.1 t.property.1 hst,ecoord]
  · intro s
    apply (emb s).map_injective
    change (((P.conjugate.probability (os s)).toMeasure).map (e s)).map
      (fun y : Q.flow.Slice (ns s) => (y.val : N)) =
      ((Q.conjugate.probability (ns s)).toMeasure).map (fun y => (y.val : N))
    rw [Measure.map_map (emb s).measurable (e s).continuous.measurable]
    change (P.conjugate.probability (os s)).toMeasure.map
      ((fun y : Q.flow.Slice (ns s) => (y.val : N)) ∘ e s) = _
    rw [show ((fun y : Q.flow.Slice (ns s) => (y.val : N)) ∘ e s) = (fun y => y.val.val.val)
      from funext (ecoord s),rebasedClosed_map_probability_to_manifold (N := N)]
    let H := heatKernelOverOfLocallySmooth G ordConnected_Icc hG.locallySmooth
    have htop : IsGreatest (window k) 0 :=
      isGreatest_Icc (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
    have hprob : (Q.conjugate.probability (ns s)).toMeasure.map (fun y => (y.val : N)) =
        conjugateKernelMeasure G H 0 z.val s := by
      rw [conjugateKernelMeasure_of_lt G H s.property.2]
      ext A hA
      rw [withDensity_apply _ hA]
      exact superRicciFlowHeatKernelPair_map_probability (M := N) ordConnected_Icc
        (metricFamilySmoothOn_of_forall_locallySmooth hG.locallySmooth)
        (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth G ordConnected_Icc
          hG.locallySmooth)
        (hG.isSuperRicciFlowOn.mono interior_subset) htop z.val (ns s) s.property.2 A
    rw [hprob,closed_rescaled_conjugateKernelMeasure_eq g hg ((c : ℝ)^2) (sq_scale_pos (c := c))
      b k hw s.property.1 htop.1 s.property.2.le]
    simp only [zero_div,add_zero]; rfl

end RicciFlow.VolumeDichotomy
