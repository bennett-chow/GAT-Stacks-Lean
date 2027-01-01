/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorRelativeForm
import RicciFlow.Analysis.Integration.L2.VectorOpenRestriction

/-! # Supported native H1 cutoff localization -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.VectorField DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- A cutoff supported in an open has one continuous native H1 localization,
with actual extension, L2 restriction and exact H1 norm identities. -/
def nativeVectorH1CutoffLocalizationContract
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B) : Prop :=
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let q := g.restrictOpen U
  let P := vectorH1Mul g φ hφ A B hA hB ha hb
  let R := (exists_unique_native_vector_open_L2_restriction g U).choose
  ∃! L : TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl q 1 0,
    (∀ a, vectorOpenH1Isometry g U (L a) = P a) ∧
    (∀ a, TensorH1ComplToTensorL2 q 1 0 (L a) =
      R (vectorL2Mul g φ hφ A hA ha (TensorH1ComplToTensorL2 g 1 0 a))) ∧
    (∀ a, ‖L a‖ = ‖P a‖)

/-- A supported cutoff has a unique native continuous H1 localization with exact identities. -/
theorem exists_unique_vectorH1_cutoff_localization
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (hsupp : tsupport φ ⊆ (U : Set M)) :
    nativeVectorH1CutoffLocalizationContract g U φ hφ A B hA hB ha hb := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let P := vectorH1Mul g φ hφ A B hA hB ha hb
  let J := vectorOpenH1Isometry g U
  have hP (a : TensorH1Compl g 1 0) : P a ∈ LinearMap.range J.toLinearMap := by
    rw [vectorOpenH1Isometry_range]
    obtain ⟨X, hX, ht⟩ := vectorH1Mul_exists_supported_core g φ hφ A B hA hB ha hb a
    apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto ht
    apply Eventually.of_forall
    intro n
    apply (Submodule.span ℝ (vectorRelativeCore g (U : Set M))).le_topologicalClosure
    exact Submodule.subset_span ⟨X n, (hX n).trans hsupp, rfl⟩
  let L := J.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (P.codRestrict (LinearMap.range J.toLinearMap) hP)
  have hL (a : TensorH1Compl g 1 0) : J (L a) = P a := by
    exact congrArg Subtype.val (J.equivRange.apply_symm_apply ⟨P a, hP a⟩)
  let E₂ := (exists_unique_native_vector_open_extension g U).choose
  let R := (exists_unique_native_vector_open_L2_restriction g U).choose
  have hforget := ((exists_unique_native_vector_open_H1_extension g U).choose_spec.1.2
    E₂ (exists_unique_native_vector_open_extension g U).choose_spec.1.1).1
  have hrestrict := (exists_unique_native_vector_open_L2_restriction g U).choose_spec.1.2.2.2.1
  refine ⟨L, ⟨hL, ?_, ?_⟩, ?_⟩
  · intro a
    calc
      TensorH1ComplToTensorL2 (g.restrictOpen U) 1 0 (L a) =
          R (E₂ (TensorH1ComplToTensorL2 (g.restrictOpen U) 1 0 (L a))) :=
        (hrestrict _).symm
      _ = R (TensorH1ComplToTensorL2 g 1 0 (J (L a))) :=
        congrArg R (hforget _).symm
      _ = R (TensorH1ComplToTensorL2 g 1 0 (P a)) :=
        congrArg (fun v => R (TensorH1ComplToTensorL2 g 1 0 v)) (hL a)
      _ = R (vectorL2Mul g φ hφ A hA ha (TensorH1ComplToTensorL2 g 1 0 a)) :=
        congrArg R (DFunLike.congr_fun
          (vectorH1Mul_toL2 g φ hφ A B hA hB ha hb) a)
  · intro a
    exact (J.norm_map (L a)).symm.trans (congrArg norm (hL a))
  · intro L' hL'
    apply ContinuousLinearMap.ext
    intro a
    exact J.injective ((hL'.1 a).trans (hL a).symm)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
