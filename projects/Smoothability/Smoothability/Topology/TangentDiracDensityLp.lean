/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorWeightedCoordinateLp

/-! # The actual chart density times arbitrary original locally L2 coordinates -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory Set
open scoped Manifold ContDiff ENNReal
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

/-- The ORIGINAL density preserves local L2 on any subset of a true compact
chart image. The input is arbitrary L2 data, with no native-section or weak
regularity premise. All bounds come from the actual original metric. -/
theorem memLp_two_originalDiracChartDensity_smul (a : M) (K : Set M)
    (hK : IsCompact K) (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (U : Set F) (hU : U ⊆ (extChartAt I a) '' K) (q : F → S) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    MemLp q 2 ((Module.finBasis ℝ F).addHaar.restrict U) →
      MemLp (fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y) • q y)
        2 ((Module.finBasis ℝ F).addHaar.restrict U) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle F (TangentSpace I : M → Type) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  change MemLp q 2 ((Module.finBasis ℝ F).addHaar.restrict U) → _
  intro hq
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
  exact (hδLp.mono_measure (Measure.restrict_mono hU le_rfl)).smul hq

end Smoothability.TangentSpinLift
