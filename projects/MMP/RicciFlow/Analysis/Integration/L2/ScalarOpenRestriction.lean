/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.ScalarOpenExtension
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space

/-! # Canonical scalar L2 restriction for the actual open Riemannian metric -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Integral.L2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

private lemma ae_open (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] (P : M → Prop)
    (h : ∀ᵐ x ∂riemannianVolumeMeasure I M g, P x) :
    ∀ᵐ (x : U) ∂riemannianVolumeMeasure I U (g.restrictOpen U), P (x : M) := by
  have hr := ae_restrict_of_ae (s := (U : Set M)) h
  rw [← map_riemannianVolumeMeasure_restrictOpen g U] at hr
  exact U.isOpenEmbedding'.measurableEmbedding.ae_map_iff.mp hr

private lemma restrict_memLp (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (k : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    MemLp (fun x : U => k (x : M)) 2 (riemannianVolumeMeasure I U (g.restrictOpen U)) := by
  have hm : MeasurePreserving (Subtype.val : U → M)
      (riemannianVolumeMeasure I U (g.restrictOpen U))
      ((riemannianVolumeMeasure I M g).restrict U) :=
    ⟨continuous_subtype_val.measurable, map_riemannianVolumeMeasure_restrictOpen g U⟩
  exact ((Lp.memLp k).restrict U).comp_measurePreserving hm

private def restrictionFun (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (k : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)) :=
  (restrict_memLp g U k).toLp _

private lemma restriction_coe (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (k : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    (restrictionFun g U k : U → ℝ) =ᵐ[riemannianVolumeMeasure I U (g.restrictOpen U)]
      (fun x : U => k (x : M)) := MemLp.coeFn_toLp _

private lemma extension_indicator (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (k : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    (scalarOpenL2Isometry g U (restrictionFun g U k) : M → ℝ) =ᵐ[
      riemannianVolumeMeasure I M g] (U : Set M).indicator (k : M → ℝ) := by
  classical
  filter_upwards [scalarOpenL2Isometry_coe_of_ae g U (restrictionFun g U k)
    (fun x : U => k (x : M)) (restriction_coe g U k)] with x hx
  rw [hx]
  by_cases hxu : x ∈ U
  · rw [indicator_of_mem hxu]
    exact Subtype.val_injective.extend_apply (fun x : U => k (x : M)) 0 ⟨x, hxu⟩
  · rw [indicator_of_notMem hxu]
    apply Function.extend_apply'
    rintro ⟨y, rfl⟩
    exact hxu y.property

private lemma restriction_norm (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (k : Lp ℝ 2 (riemannianVolumeMeasure I M g)) : ‖restrictionFun g U k‖ ≤ ‖k‖ := by
  rw [← (scalarOpenL2Isometry g U).norm_map]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [extension_indicator g U k] with x hx
  rw [hx]
  by_cases hxu : x ∈ U
  · rw [indicator_of_mem hxu]
  · rw [indicator_of_notMem hxu, norm_zero]
    exact norm_nonneg _

private def restrictionLinear (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)) where
  toFun := restrictionFun g U
  map_add' k l := by
    apply Lp.ext
    filter_upwards [restriction_coe g U (k + l), restriction_coe g U k,
      restriction_coe g U l, ae_open g U _ (Lp.coeFn_add k l),
      Lp.coeFn_add (restrictionFun g U k) (restrictionFun g U l)] with x ha hk hl hs ht
    simpa only [Pi.add_apply, hk, hl, ha, hs] using ht.symm
  map_smul' a k := by
    apply Lp.ext
    filter_upwards [restriction_coe g U (a • k), restriction_coe g U k,
      ae_open g U _ (Lp.coeFn_smul a k),
      Lp.coeFn_smul a (restrictionFun g U k)] with x ha hk hs ht
    simpa only [Pi.smul_apply, hk, ha, hs, RingHom.id_apply] using ht.symm

private def restrictionMap (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)) :=
  (restrictionLinear g U).mkContinuous 1 (by
    intro k
    change ‖restrictionFun g U k‖ ≤ 1 * ‖k‖
    simpa only [one_mul] using restriction_norm g U k)

private lemma restriction_inner (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (k : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (v : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))) :
    ⟪restrictionMap g U k, v⟫_ℝ = ⟪k, scalarOpenL2Isometry g U v⟫_ℝ := by
  have hF := L2.integrable_inner (𝕜 := ℝ) k (scalarOpenL2Isometry g U v)
  have hz : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∉ U → ⟪k x, scalarOpenL2Isometry g U v x⟫_ℝ = 0 := by
    filter_upwards [scalarOpenL2Isometry_zero_off g U v] with x hx hn
    rw [hx hn, inner_zero_right]
  have hFr := hF.restrict (s := (U : Set M))
  rw [← map_riemannianVolumeMeasure_restrictOpen g U] at hFr
  rw [L2.inner_def, L2.inner_def, ← setIntegral_eq_integral_of_ae_compl_eq_zero hz,
    ← map_riemannianVolumeMeasure_restrictOpen g U,
    integral_map continuous_subtype_val.measurable.aemeasurable hFr.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [restriction_coe g U k,
    ae_open g U _ (scalarOpenL2Isometry_coe g U v)] with x hr hv
  change ⟪restrictionFun g U k x, v x⟫_ℝ = _
  rw [hr, hv, Subtype.val_injective.extend_apply]

private lemma restriction_adjoint (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] :
    restrictionMap g U = (scalarOpenL2Isometry g U).toContinuousLinearMap.adjoint := by
  apply ContinuousLinearMap.ext
  intro k
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact restriction_inner g U k v

theorem exists_unique_scalar_open_L2_restriction (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∃! R : Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ]
        Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)),
      (∀ k, (R k : U → ℝ) =ᵐ[riemannianVolumeMeasure I U (g.restrictOpen U)]
        (fun x : U => k (x : M))) ∧
      ‖R‖ ≤ 1 ∧
      R = (scalarOpenL2Isometry g U).toContinuousLinearMap.adjoint ∧
      (∀ v, R (scalarOpenL2Isometry g U v) = v) ∧
      (∀ k, (scalarOpenL2Isometry g U (R k) : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
        (U : Set M).indicator (k : M → ℝ)) ∧
      ∀ k, (∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ k x) →
        (∀ᵐ x ∂riemannianVolumeMeasure I U (g.restrictOpen U), 0 ≤ R k x) ∧
        (∀ᵐ x ∂riemannianVolumeMeasure I M g,
          0 ≤ scalarOpenL2Isometry g U (R k) x ∧ scalarOpenL2Isometry g U (R k) x ≤ k x) := by
  intro _σ
  refine ⟨restrictionMap g U, ⟨restriction_coe g U, ?_, restriction_adjoint g U,
    ?_, extension_indicator g U, ?_⟩, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro k
    change ‖restrictionFun g U k‖ ≤ 1 * ‖k‖
    simpa only [one_mul] using restriction_norm g U k
  · intro v
    rw [restriction_adjoint g U]
    exact congrArg (fun A : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)) => A v)
      (scalarOpenL2Isometry g U).adjoint_comp_self
  · intro k hk
    constructor
    · filter_upwards [restriction_coe g U k, ae_open g U _ hk] with x he hx
      change 0 ≤ restrictionFun g U k x
      rwa [he]
    · filter_upwards [extension_indicator g U k, hk] with x he hx
      change 0 ≤ scalarOpenL2Isometry g U (restrictionFun g U k) x ∧
        scalarOpenL2Isometry g U (restrictionFun g U k) x ≤ k x
      rw [he]
      by_cases hxu : x ∈ U
      · simpa only [indicator_of_mem hxu, le_refl, and_true] using hx
      · simpa only [indicator_of_notMem hxu, le_refl, true_and] using hx
  · intro R hR
    apply ContinuousLinearMap.ext
    intro k
    exact Lp.ext ((hR.1 k).trans (restriction_coe g U k).symm)

end DifferentialGeometry.Integral.L2
