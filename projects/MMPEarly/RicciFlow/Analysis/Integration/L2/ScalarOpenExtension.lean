/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Scalar L² zero extension from an open Riemannian submanifold

The inherited Riemannian volume on an open subtype transports to the restricted
ambient volume. Zero extension therefore defines a canonical linear isometry
on scalar L² classes, without finite volume or boundary regularity assumptions.
-/

noncomputable section

open Manifold MeasureTheory Set Function
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

omit [T2Space M] [SigmaCompactSpace M] in
private theorem rawExtension_not_mem (U : TopologicalSpace.Opens M) (f : U → ℝ)
    {x : M} (hx : x ∉ U) : (Subtype.val : U → M).extend f 0 x = 0 := by
  apply Function.extend_apply'
  rintro ⟨y, rfl⟩
  exact hx y.property

private def rawExtensionLinear (U : TopologicalSpace.Opens M) : (U → ℝ) →ₗ[ℝ] (M → ℝ) where
  toFun f := (Subtype.val : U → M).extend f 0
  map_add' f h := by
    funext x
    by_cases hx : x ∈ U
    · rw [show x = (↑(⟨x, hx⟩ : U) : M) from rfl]
      exact (Subtype.val_injective.extend_apply (f + h) 0 ⟨x, hx⟩).trans
        (congrArg₂ (· + ·) (Subtype.val_injective.extend_apply f 0 ⟨x, hx⟩).symm
          (Subtype.val_injective.extend_apply h 0 ⟨x, hx⟩).symm)
    · simp only [Pi.add_apply, rawExtension_not_mem U _ hx, add_zero]
  map_smul' c f := by
    funext x
    by_cases hx : x ∈ U
    · exact (Subtype.val_injective.extend_apply (c • f) 0 ⟨x, hx⟩).trans
        (congrArg (c • ·) (Subtype.val_injective.extend_apply f 0 ⟨x, hx⟩).symm)
    · simp only [Pi.smul_apply, rawExtension_not_mem U _ hx, smul_zero, RingHom.id_apply]

private theorem rawExtension_congr_ae (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) {f h : U → ℝ}
    (hfh : f =ᵐ[letI : SigmaCompactSpace U :=
      (isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen));
      riemannianVolumeMeasure I U (g.restrictOpen U)] h) :
    (Subtype.val : U → M).extend f 0 =ᵐ[riemannianVolumeMeasure I M g]
      (Subtype.val : U → M).extend h 0 := by
  have he : MeasurableEmbedding (Subtype.val : U → M) :=
    U.isOpenEmbedding'.measurableEmbedding
  have hr : (Subtype.val : U → M).extend f 0 =ᵐ[
      (riemannianVolumeMeasure I M g).restrict U] (Subtype.val : U → M).extend h 0 := by
    rw [← map_riemannianVolumeMeasure_restrictOpen g U]
    apply he.ae_map_iff.mpr
    filter_upwards [hfh] with x hx
    exact (Subtype.val_injective.extend_apply f 0 x).trans
      (hx.trans (Subtype.val_injective.extend_apply h 0 x).symm)
  have hh := (ae_restrict_iff' U.isOpen.measurableSet).mp hr
  filter_upwards [hh] with x hx
  by_cases hxu : x ∈ U
  · exact hx hxu
  · rw [rawExtension_not_mem U f hxu, rawExtension_not_mem U h hxu]

private theorem eLpNorm_rawExtension (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (f : U → ℝ) (hf : StronglyMeasurable f) :
    eLpNorm ((Subtype.val : U → M).extend f 0) 2 (riemannianVolumeMeasure I M g) =
      eLpNorm f 2 (letI : SigmaCompactSpace U :=
      (isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen));
      riemannianVolumeMeasure I U (g.restrictOpen U)) := by
  have he : MeasurableEmbedding (Subtype.val : U → M) :=
    U.isOpenEmbedding'.measurableEmbedding
  have hz : StronglyMeasurable ((Subtype.val : U → M).extend f 0) :=
    he.stronglyMeasurable_extend hf stronglyMeasurable_const
  have hs : support ((Subtype.val : U → M).extend f 0) ⊆ (U : Set M) := by
    intro x hx
    by_contra hn
    exact hx (rawExtension_not_mem U f hn)
  calc
    _ = eLpNorm ((Subtype.val : U → M).extend f 0) 2
        ((riemannianVolumeMeasure I M g).restrict U) :=
      (eLpNorm_restrict_eq_of_support_subset hz.aestronglyMeasurable hs).symm
    _ = _ := by
      rw [← map_riemannianVolumeMeasure_restrictOpen g U]
      simpa only [Function.extend_comp Subtype.val_injective] using
        eLpNorm_map_measure (p := 2) hz.aestronglyMeasurable he.measurable.aemeasurable

private theorem memLp_rawExtension (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (v : Lp ℝ 2 (letI : SigmaCompactSpace U :=
      (isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen));
      riemannianVolumeMeasure I U (g.restrictOpen U))) :
    MemLp ((Subtype.val : U → M).extend (v : U → ℝ) 0) 2
      (riemannianVolumeMeasure I M g) := by
  change eLpNorm ((Subtype.val : U → M).extend (v : U → ℝ) 0) 2
    (riemannianVolumeMeasure I M g) < (∞ : ℝ≥0∞)
  rw [eLpNorm_rawExtension g U v (Lp.stronglyMeasurable v)]
  exact Lp.eLpNorm_lt_top v

private def scalarOpenExtensionFun (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (v : Lp ℝ 2 (letI : SigmaCompactSpace U :=
      (isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen));
      riemannianVolumeMeasure I U (g.restrictOpen U))) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  (memLp_rawExtension g U v).toLp _

private theorem coe_scalarOpenExtensionFun (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (v : Lp ℝ 2 (letI : SigmaCompactSpace U :=
      (isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen));
      riemannianVolumeMeasure I U (g.restrictOpen U))) :
    (scalarOpenExtensionFun g U v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      (Subtype.val : U → M).extend (v : U → ℝ) 0 :=
  MemLp.coeFn_toLp _

/-- Canonical scalar L² zero extension for the actual inherited Riemannian volume. -/
def scalarOpenL2Isometry (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    Lp ℝ 2 (letI : SigmaCompactSpace U :=
      (isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen));
      riemannianVolumeMeasure I U (g.restrictOpen U)) →ₗᵢ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g) where
  toFun := scalarOpenExtensionFun g U
  map_add' v w := by
    apply Lp.ext
    have hh := rawExtension_congr_ae g U (Lp.coeFn_add v w)
    have he := (rawExtensionLinear U).map_add (v : U → ℝ) (w : U → ℝ)
    filter_upwards [coe_scalarOpenExtensionFun g U (v + w),
      coe_scalarOpenExtensionFun g U v, coe_scalarOpenExtensionFun g U w,
      Lp.coeFn_add (scalarOpenExtensionFun g U v) (scalarOpenExtensionFun g U w), hh]
      with x ha hv hw hs hx
    change (Subtype.val : U → M).extend ((v : U → ℝ) + (w : U → ℝ)) 0 =
      (Subtype.val : U → M).extend (v : U → ℝ) 0 +
      (Subtype.val : U → M).extend (w : U → ℝ) 0 at he
    rw [ha, hx, congrFun he x, hs]
    simp only [Pi.add_apply, hv, hw]
  map_smul' c v := by
    apply Lp.ext
    have hh := rawExtension_congr_ae g U (Lp.coeFn_smul c v)
    have he := (rawExtensionLinear U).map_smul c (v : U → ℝ)
    filter_upwards [coe_scalarOpenExtensionFun g U (c • v),
      coe_scalarOpenExtensionFun g U v, Lp.coeFn_smul c (scalarOpenExtensionFun g U v), hh]
      with x ha hv hs hx
    change (Subtype.val : U → M).extend (c • (v : U → ℝ)) 0 =
      c • (Subtype.val : U → M).extend (v : U → ℝ) 0 at he
    change scalarOpenExtensionFun g U (c • v) x = (c • scalarOpenExtensionFun g U v) x
    rw [ha, hx, congrFun he x, hs]
    simp only [Pi.smul_apply, hv]
  norm_map' v := by
    change ‖(memLp_rawExtension g U v).toLp _‖ = ‖v‖
    rw [Lp.norm_toLp, eLpNorm_rawExtension g U v (Lp.stronglyMeasurable v), Lp.norm_def]

/-- The isometry is represented almost everywhere by raw zero extension. -/
theorem scalarOpenL2Isometry_coe (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (v : Lp ℝ 2 (letI : SigmaCompactSpace U :=
      (isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen));
      riemannianVolumeMeasure I U (g.restrictOpen U))) :
    (scalarOpenL2Isometry g U v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      (Subtype.val : U → M).extend (v : U → ℝ) 0 :=
  coe_scalarOpenExtensionFun g U v

/-- Any representative of the input class gives the same ambient a.e. extension. -/
theorem scalarOpenL2Isometry_coe_of_ae (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (v : Lp ℝ 2 (letI : SigmaCompactSpace U :=
      (isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen));
      riemannianVolumeMeasure I U (g.restrictOpen U))) (f : U → ℝ)
    (hf : (v : U → ℝ) =ᵐ[letI : SigmaCompactSpace U :=
      (isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen));
      riemannianVolumeMeasure I U (g.restrictOpen U)] f) :
    (scalarOpenL2Isometry g U v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      (Subtype.val : U → M).extend f 0 :=
  (scalarOpenL2Isometry_coe g U v).trans (rawExtension_congr_ae g U hf)

/-- Zero extension vanishes almost everywhere off the open set. -/
theorem scalarOpenL2Isometry_zero_off (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (v : Lp ℝ 2 (letI : SigmaCompactSpace U :=
      (isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen));
      riemannianVolumeMeasure I U (g.restrictOpen U))) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∉ U → scalarOpenL2Isometry g U v x = 0 := by
  filter_upwards [scalarOpenL2Isometry_coe g U v] with x hx hn
  exact hx.trans (rawExtension_not_mem U v hn)

/-- The representative formula determines the canonical linear isometry uniquely. -/
theorem exists_unique_scalarOpenL2Isometry (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    ∃! Z : Lp ℝ 2 (letI : SigmaCompactSpace U :=
      (isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen));
      riemannianVolumeMeasure I U (g.restrictOpen U)) →ₗᵢ[ℝ]
        Lp ℝ 2 (riemannianVolumeMeasure I M g),
      ∀ v, (Z v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
        (Subtype.val : U → M).extend (v : U → ℝ) 0 := by
  refine ⟨scalarOpenL2Isometry g U, scalarOpenL2Isometry_coe g U, ?_⟩
  intro Z hZ
  ext v
  exact (hZ v).trans (scalarOpenL2Isometry_coe g U v).symm

/-- On the empty open set every scalar class extends to zero. -/
theorem scalarOpenL2Isometry_bot (g : SmoothRiemannianMetric I M)
    (v : Lp ℝ 2 (letI : SigmaCompactSpace (⊥ : TopologicalSpace.Opens M) :=
      (isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I (⊥ : TopologicalSpace.Opens M).isOpen));
      riemannianVolumeMeasure I (⊥ : TopologicalSpace.Opens M) (g.restrictOpen ⊥))) :
    scalarOpenL2Isometry g ⊥ v = 0 := by
  apply Lp.ext
  filter_upwards [scalarOpenL2Isometry_zero_off g ⊥ v,
    Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g)] with x hx hz
  exact (hx (by simp)).trans hz.symm

/-- For the full open subtype, zero extension is onto the ambient scalar L² space. -/
theorem scalarOpenL2Isometry_top_surjective (g : SmoothRiemannianMetric I M) :
    Function.Surjective (scalarOpenL2Isometry g ⊤) := by
  let U : TopologicalSpace.Opens M := ⊤
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  have hm : MeasurePreserving (Subtype.val : U → M)
      (riemannianVolumeMeasure I U (g.restrictOpen U))
      (riemannianVolumeMeasure I M g) :=
    ⟨U.isOpenEmbedding'.measurableEmbedding.measurable, by
      simpa [U] using map_riemannianVolumeMeasure_restrictOpen g U⟩
  intro w
  refine ⟨Lp.compMeasurePreserving (Subtype.val : U → M) hm w, ?_⟩
  apply Lp.ext
  have hv := scalarOpenL2Isometry_coe_of_ae g U
    (Lp.compMeasurePreserving (Subtype.val : U → M) hm w)
    ((w : M → ℝ) ∘ Subtype.val) (Lp.coeFn_compMeasurePreserving w hm)
  filter_upwards [hv] with x hx
  exact hx.trans (Subtype.val_injective.extend_apply
    ((w : M → ℝ) ∘ (Subtype.val : U → M)) 0 (⟨x, by simp [U]⟩ : U))

end DifferentialGeometry.Integral.L2
