/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorL2LocalizationBound
public import Mathlib.MeasureTheory.Function.Holder

/-! # Actual density-weighted native coordinates in original L2 charts -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory Set
open scoped Manifold ContDiff Topology ENNReal
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (s : TangentSpinLift I M)
local instance weightedCoordinateAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance weightedCoordinateSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance weightedCoordinateBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance weightedCoordinateVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance weightedCoordinateSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance weightedCoordinateMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- On any subset of a true compact chart overlap, the ORIGINAL metric density
 times actual native coordinates is L2 for the ORIGINAL basis Haar measure.
 This uses no derivative, interior point, test support or replacement spinor norm. -/
theorem memLp_two_density_spinorCoordinates (a b : M) (K : Set M)
    (hK : IsCompact K) (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (U : Set F)
    (hU : U ⊆ (extChartAt I a) '' K) (ψ : s.SmoothSpinorL2) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    MemLp (fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y) •
      (s.spinorConnectionChart b).continuousLinearMapAt ℝ ((extChartAt I a).symm y)
        (s.toSpinorSection ψ ((extChartAt I a).symm y))) 2
      ((Module.finBasis ℝ F).addHaar.restrict U) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle F (TangentSpace I : M → Type) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let χ := extChartAt I a
  let δ := fun y => chartVolumeDensity (I := I) a (χ.symm y)
  let ν := (Module.finBasis ℝ F).addHaar.restrict (χ '' K)
  have hs : K ⊆ χ.source := by
    simpa only [χ, extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha
  have himage : IsCompact (χ '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt (I := I) a).mono hs)
  have hi : MapsTo χ.symm (χ '' K) K := by
    rintro _ ⟨x, hx, rfl⟩
    rw [χ.left_inv (hs hx)]
    exact hx
  have ht : χ '' K ⊆ χ.target := image_subset_iff.mpr (χ.mapsTo.mono_left hs)
  let _ : IsManifold I (0 + 1) M := by
    simpa using (inferInstance : IsManifold I 1 M)
  let _ : IsContMDiffRiemannianBundle I 0 F (TangentSpace I : M → Type) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have hd : ContinuousOn (chartVolumeDensity (I := I) a) K :=
    (contMDiffOn_chartVolumeDensity (I := I) (n := 0) a).continuousOn.mono ha
  have hδ : ContinuousOn δ (χ '' K) :=
    hd.comp ((continuousOn_extChartAt_symm (I := I) a).mono ht) hi
  obtain ⟨_, B, _, _, hB⟩ := exists_compact_chartVolumeDensity_bounds a hK ha
  have hδLp : MemLp δ ∞ ν := by
    apply memLp_top_of_bound (hδ.aestronglyMeasurable himage.isClosed.measurableSet) B
    filter_upwards [ae_restrict_mem himage.isClosed.measurableSet] with y hy
    rw [Real.norm_of_nonneg (chartVolumeDensity_nonneg (I := I) a (χ.symm y))]
    exact (hB _ (hi hy)).2
  obtain ⟨_, _, hq⟩ := s.exists_compact_chart_spinorL2_coordinate_bound a b K hK ha hb
  exact (hδLp.smul (hq ψ).1).mono_measure (Measure.restrict_mono hU le_rfl)

end Smoothability.TangentSpinLift
