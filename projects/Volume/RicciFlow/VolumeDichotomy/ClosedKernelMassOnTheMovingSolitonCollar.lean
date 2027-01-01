/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPointedLocalSolitonCoordinates
import RicciFlow.VolumeDichotomy.RegularSliceDistinguishedDensity

/-! # The original slice measure in moving soliton coordinates -/

noncomputable section
open Set TopologicalSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Measure DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy.LocalSoliton.LocalGradientPatch
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
private local instance {Z : Type*} [TopologicalSpace Z] (U : Opens Z) : MeasurableSpace U := borel U
private local instance {Z : Type*} [TopologicalSpace Z] (U : Opens Z) : BorelSpace U := ⟨rfl⟩
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
  [SigmaCompactSpace M] {g : SmoothRiemannianMetric (𝓡 n) M} {f : C^∞⟮𝓡 n, M; ℝ⟯} {p : M}

private local instance (P : LocalGradientPatch g f p) : SigmaCompactSpace P.U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_of_isOpen (𝓡 n) P.U.isOpen)

/-- The same physical probability pulls back to the density in the moving
chart. The metric on the fixed model carries its full physical age factor.
This identity holds on every measurable subset of the actual collar. -/
theorem comap_original_slice_density (P : LocalGradientPatch g f p)
    {t : ℝ} (ht : t ∈ Metric.ball (-1 : ℝ) P.δ) {X : Type*} [MeasurableSpace X]
    (law : Measure X) {j : M → X} (emb : MeasurableEmbedding j) (v : M → ℝ≥0∞)
    (density : law.comap j = (riemannianVolumeMeasure (𝓡 n) M
      (scaleMetric (-t) (neg_pos.mpr (P.time_negative t ht)) g)).withDensity v) :
    law.comap (fun y : P.U => j (P.flow t y)) =
      (riemannianVolumeMeasure (𝓡 n) P.U (P.metric t)).withDensity
        (fun y => v (P.flow t y)) := by
  let : BorelSpace M := ⟨rfl⟩
  let k : P.U → M := (P.flow t : M → M) ∘ Subtype.val
  let scaled := scaleMetric (-t) (neg_pos.mpr (P.time_negative t ht)) g
  have loc : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ k :=
    isLocalDiffeomorph_comp (P.flow t).isLocalDiffeomorph (isLocalDiffeomorph_subtype_val P.U)
  have mk : MeasurableEmbedding k :=
    (P.flow t).toHomeomorph.isOpenEmbedding.measurableEmbedding.comp
      (P.U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel P.U))
  change law.comap (j ∘ k) = _
  ext S hS
  rw [(emb.comp mk).comap_apply,Set.image_comp,← emb.comap_apply law,density,
    withDensity_apply _ (mk.measurableSet_image' hS),withDensity_apply _ hS]
  apply setLIntegral_image_of_injective_local_isometry (P.metric t) scaled k loc mk.injective
  intro y a b
  rw [P.metric_inner ht,scaleMetric_inner]
  rw [show mfderiv (𝓡 n) (𝓡 n) k y =
    (mfderiv (𝓡 n) (𝓡 n) (P.flow t : M → M) y.val).comp
      (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : P.U → M) y) from
    mfderiv_comp y ((P.flow t).contMDiff.mdifferentiableAt (by simp))
      (hasMFDerivAt_subtype_val P.U y).mdifferentiableAt]
  rfl

end RicciFlow.VolumeDichotomy.LocalSoliton.LocalGradientPatch
