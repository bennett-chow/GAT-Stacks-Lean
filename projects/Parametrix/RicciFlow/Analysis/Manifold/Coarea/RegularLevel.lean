/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.SubmersionFiber
import RicciFlow.Analysis.Integration.Measure.RiemannianImmersionArea
import RicciFlow.Geometry.Manifold.RegularSuperlevel

/-! # Actual regular levels, induced metric and ambient area -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Integration.Measure
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlow.Analysis.Manifold.Coarea
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (f : M → ℝ) (s : ℝ) : MeasurableSpace {x : M // f x = s} := borel _
private local instance (f : M → ℝ) (s : ℝ) : BorelSpace {x : M // f x = s} := ⟨rfl⟩

/-- A noncritical scalar point has an actual Euclidean n-dimensional submersion
complement, in the ambient manifold's original universe. -/
theorem regular_scalar_submersion {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {x : M} (hreg : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    IsSubmersionAtOfComplement (EuclideanSpace ℝ (Fin n)) I 𝓘(ℝ, ℝ) ∞ f x := by
  have hs : Function.Surjective (mfderiv I 𝓘(ℝ, ℝ) f x) := by
    apply LinearMap.range_eq_top.mp
    exact Module.Dual.range_eq_top_of_ne_zero (by
      intro hh
      apply hreg
      exact ContinuousLinearMap.coe_injective hh)
  have h := isSubmersionAtOfComplement_of_surjective_mfderiv f hf x hs
  exact h.trans_F (ContinuousLinearEquiv.ofFinrankEq (by
    simp only [Module.finrank_fin_fun, finrank_euclideanSpace_fin,
      Module.finrank_self, Nat.add_sub_cancel]))

/-- The smooth atlas is constructed on the actual fiber of the actual scalar
function; its complement has the required Euclidean dimension. -/
@[reducible]
def regularLevelChartedSpace {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (s : ℝ) (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) {x : M // f x = s} :=
  submersionFiberChartedSpace f s (fun x hx => regular_scalar_submersion hf (hreg x hx))

/-- The actual regular fiber with this atlas is a smooth manifold. -/
theorem regularLevelIsManifold {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (s : ℝ) (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    let _ := regularLevelChartedSpace hf s hreg
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ {x : M // f x = s} :=
  submersionFiberIsManifold f s _

/-- The inclusion of the actual regular level is smooth. -/
theorem contMDiff_regularLevelInclusion {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (s : ℝ) (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    let _ := regularLevelChartedSpace hf s hreg
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞
      (Subtype.val : {x : M // f x = s} → M) :=
  contMDiff_submersionFiberInclusion f s _

/-- The differential of the actual level inclusion is injective. -/
theorem mfderiv_regularLevelInclusion_injective {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (s : ℝ)
    (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) (x : {x : M // f x = s}) :
    let _ := regularLevelChartedSpace hf s hreg
    Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
      (Subtype.val : {x : M // f x = s} → M) x) :=
  mfderiv_submersionFiberInclusion_injective f s _ x

/-- The regular level metric is the actual pullback of g along its inclusion. -/
def regularLevelMetric [T2Space M] (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (s : ℝ)
    (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    let _ := regularLevelChartedSpace hf s hreg
    let _ := regularLevelIsManifold hf s hreg
    SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) {x : M // f x = s} := by
  let _ := regularLevelChartedSpace hf s hreg
  let _ := regularLevelIsManifold hf s hreg
  exact g.pullback Subtype.val (contMDiff_regularLevelInclusion hf s hreg)
    (mfderiv_regularLevelInclusion_injective hf s hreg)

/-- The actual induced regular-level volume pushes forward to ambient
normalized codimension-one Hausdorff measure on that same level. -/
theorem map_regularLevel_volume_eq_hausdorff [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (s : ℝ)
    (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    let _ := regularLevelChartedSpace hf s hreg
    let _ := regularLevelIsManifold hf s hreg
    let _ : SigmaCompactSpace {x : M // f x = s} :=
      (isClosed_eq hf.continuous continuous_const).sigmaCompactSpace
    (riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (M := {x : M // f x = s}) (regularLevelMetric g hf s hreg)).map Subtype.val =
        (riemannianHausdorffMeasure g n).restrict {x | f x = s} := by
  let _ := regularLevelChartedSpace hf s hreg
  let _ := regularLevelIsManifold hf s hreg
  let : SigmaCompactSpace {x : M // f x = s} :=
    (isClosed_eq hf.continuous continuous_const).sigmaCompactSpace
  have h := measurePreserving_pullback_embedding g
    (contMDiff_regularLevelInclusion hf s hreg) Topology.IsEmbedding.subtypeVal
    (mfderiv_regularLevelInclusion_injective hf s hreg)
  have he := h.map_eq
  have hr : range (Subtype.val : {x : M // f x = s} → M) = {x | f x = s} := by
    ext x
    simp
  rw [hr] at he
  exact he

/-- A compact regular level has finite actual ambient hypersurface area. -/
theorem regularLevel_area_lt_top [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (s : ℝ)
    (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    (hcompact : IsCompact {x : M | f x = s}) :
    riemannianHausdorffMeasure g n {x | f x = s} < (⊤ : ℝ≥0∞) := by
  let _ := regularLevelChartedSpace hf s hreg
  let _ := regularLevelIsManifold hf s hreg
  let : CompactSpace {x : M // f x = s} := isCompact_iff_compactSpace.mp hcompact
  let gS := regularLevelMetric g hf s hreg
  let : IsFiniteMeasure (riemannianVolumeMeasure
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := {x : M // f x = s}) gS) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace gS
  have hm := congrArg (fun μ : Measure M => μ univ)
    (map_regularLevel_volume_eq_hausdorff g hf s hreg)
  rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ] at hm
  rw [← hm]
  exact measure_lt_top _ univ

/-- Every nonzero regular level of a compactly supported smooth scalar function
has finite actual ambient area; the ambient manifold need not be compact. -/
theorem compact_support_regularLevel_area_lt_top [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) {s : ℝ} (hs : s ≠ 0)
    (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    riemannianHausdorffMeasure g n {x | f x = s} < (⊤ : ℝ≥0∞) := by
  apply regularLevel_area_lt_top g hf s hreg
  apply hc.of_isClosed_subset (isClosed_eq hf.continuous continuous_const)
  intro x hx
  apply subset_tsupport f
  change f x ≠ 0
  rwa [hx]

/-- The exact boundary-area measure used in the source isoperimetric hypothesis
is finite on a positive regular superlevel of a compactly supported smooth test. -/
theorem boundaryArea_regular_superlevel_lt_top [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) {s : ℝ} (hs : 0 < s)
    (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    boundaryArea g {x | s < f x} < (⊤ : ℝ≥0∞) := by
  rw [boundaryArea, RicciFlow.Geometry.Manifold.frontier_strict_superlevel_eq hf.continuous hreg]
  simpa only [finrank_euclideanSpace_fin, Nat.add_sub_cancel] using
    compact_support_regularLevel_area_lt_top g hf hc hs.ne' hreg

end RicciFlow.Analysis.Manifold.Coarea
