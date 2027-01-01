/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorCovectorMetricDuality
import RicciFlow.Analysis.Sobolev.VectorAdjointForm

/-! # Exact native vector/minimal-Hodge energy equivalence -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
private lemma bilinear_eq_of_diagonal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B : V →L[ℝ] V →L[ℝ] ℝ)
    (hA : ∀ a b, A a b = A b a) (hB : ∀ a b, B a b = B b a)
    (hdiag : ∀ a, A a a = B a a) (a b : V) : A a b = B a b := by
  have hh := hdiag (a + b)
  simp only [map_add, add_apply] at hh
  rw [hA b a, hB b a] at hh
  linarith only [hh, hdiag a, hdiag b]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def connectionHodgeEquiv (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hK : 0 ≤ K) (hRic : ScalarComparison.RicciLower g K) :
    TensorH1Compl g 0 1 ≃L[ℝ] ScalarComparison.HodgeDomain g where
  toFun := ScalarComparison.connectionH1ToHodge g
  invFun := ScalarComparison.hodgeToConnectionH1 g
  left_inv := ScalarComparison.connectionH1ToHodge_rightInverse g K hK hRic
  right_inv := ScalarComparison.connectionH1ToHodge_leftInverse g K hK hRic
  map_add' := (ScalarComparison.connectionH1ToHodge g).map_add
  map_smul' := (ScalarComparison.connectionH1ToHodge g).map_smul
  continuous_toFun := (ScalarComparison.connectionH1ToHodge g).continuous
  continuous_invFun := (ScalarComparison.hodgeToConnectionH1 g).continuous

private abbrev vectorLift (g : SmoothRiemannianMetric I M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M)) :=
  smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support X)

omit [SigmaCompactSpace M] in
private lemma flat_ricci (g : SmoothRiemannianMetric I M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (α : compactForms (I := I) (M := M) 1)
    (hα : asCovector α.val = metricFlat g X.val) (x : M) :
    ScalarComparison.ricciPair g α.val α.val x = ricciTensor g x (X.val x) (X.val x) := by
  have hs : metricSharp g x (asCovector α.val x).toLinearMap = X.val x := by
    rw [hα]
    apply (metricFlatMap g x).injective
    exact (metricFlatMap g x).apply_symm_apply ((metricFlatMap g x) (X.val x))
  simp only [ScalarComparison.ricciPair, hs]

private lemma core_energy (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ K * g.inner x v v)
    (F₀ : TensorL2 1 0 g ≃ₗᵢ[ℝ] CovectorL2 g)
    (F₁ : TensorH1Compl g 1 0 ≃ₗᵢ[ℝ] TensorH1Compl g 0 1)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (α : compactForms (I := I) (M := M) 1)
    (hα : asCovector α.val = metricFlat g X.val)
    (h₀ : F₀ (compactTangentTensorEquiv g X) = oneL2 (ScalarComparison.baseCore g) α)
    (h₁ : F₁ (vectorLift g X) = ScalarComparison.connectionLift g α) :
    energy (ScalarComparison.baseCore g)
        (coreInclusion (ScalarComparison.baseCore g) α)
        (coreInclusion (ScalarComparison.baseCore g) α) =
      vectorH1Energy g (vectorLift g X) (vectorLift g X) +
        vectorL2RicciForm g hR (TensorH1ComplToTensorL2 g 1 0 (vectorLift g X))
          (TensorH1ComplToTensorL2 g 1 0 (vectorLift g X)) := by
  have he := (ScalarComparison.baseCore_spec g).2.2.1.2.2.2.2.2.2.2.2.2.2.1 α α
  rw [he, ScalarComparison.coreEnergy_eq_connection_add_ricci]
  have hn := ScalarComparison.connectionLift_norm_sq g α
  rw [← h₁, F₁.norm_map, ← h₀, F₀.norm_map] at hn
  have hv := (vectorH1Energy_self g (vectorLift g X)).2
  have hj : TensorH1ComplToTensorL2 g 1 0 (vectorLift g X) =
      (compactTangentTensorEquiv g X : TensorL2 1 0 g) :=
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g 1 0 _
  rw [hj] at hv ⊢
  rw [(vectorL2RicciForm_core g hR X X).2]
  have hr : (∫ x, ScalarComparison.ricciPair g α.val α.val x ∂riemannianVolumeMeasure I M g) =
      ∫ x, ricciTensor g x (X.val x) (X.val x) ∂riemannianVolumeMeasure I M g :=
    integral_congr_ae (ae_of_all _ (flat_ricci g X α hα))
  rw [hr]
  linarith only [hn, hv]

/-- Exact Weitzenbock energy transfer between the original native vector and Hodge domains. -/
theorem exists_vector_hodge_energy_equiv (g : SmoothRiemannianMetric I M)
    {K : ℝ} (hK : 0 ≤ K)
    (hR : ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor g x v v| ≤ K * g.inner x v v) :
    ∃ F : TensorL2 1 0 g ≃ₗᵢ[ℝ] CovectorL2 g,
      ∃ H : TensorH1Compl g 1 0 ≃L[ℝ] ScalarComparison.HodgeDomain g,
        (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := M),
          ∃ α : compactForms (I := I) (M := M) 1,
            asCovector α.val = metricFlat g X.val ∧
            F (compactTangentTensorEquiv g X : TensorL2 1 0 g) =
              oneL2 (ScalarComparison.baseCore g) α ∧
            H (smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g
              (compactlySupportedSmoothTangentSections I M).subtype
              compactlySupportedSmoothTangentSections_support X)) =
                coreInclusion (ScalarComparison.baseCore g) α) ∧
        (∀ a : TensorH1Compl g 1 0,
          realize (ScalarComparison.baseCore g) (H a) = F (TensorH1ComplToTensorL2 g 1 0 a)) ∧
        (∀ a b : TensorH1Compl g 1 0,
          energy (ScalarComparison.baseCore g) (H a) (H b) = vectorH1Energy g a b +
            vectorL2RicciForm g hR (TensorH1ComplToTensorL2 g 1 0 a)
              (TensorH1ComplToTensorL2 g 1 0 b)) := by
  have hRic : ScalarComparison.RicciLower g K := by
    intro x v
    rw [neg_mul]
    exact neg_le_of_abs_le (hR x v)
  obtain ⟨F₀, F₁, hcore, hcomm, _⟩ := exists_vector_covector_metric_duality g
  let H := F₁.toContinuousLinearEquiv.trans (connectionHodgeEquiv g hK hRic)
  have hH (a : TensorH1Compl g 1 0) : H a = ScalarComparison.connectionH1ToHodge g (F₁ a) := rfl
  have hreal (a : TensorH1Compl g 1 0) :
      realize (ScalarComparison.baseCore g) (H a) = F₀ (TensorH1ComplToTensorL2 g 1 0 a) := by
    rw [hH, ← ScalarComparison.hodgeToConnectionH1_realize g K hK hRic,
      ScalarComparison.connectionH1ToHodge_rightInverse g K hK hRic, hcomm]
  have hdiag (a : TensorH1Compl g 1 0) :
      energy (ScalarComparison.baseCore g) (H a) (H a) = vectorH1Energy g a a +
        vectorL2RicciForm g hR (TensorH1ComplToTensorL2 g 1 0 a)
          (TensorH1ComplToTensorL2 g 1 0 a) := by
    refine (denseRange_compactTangentTensorH1 g).induction_on a
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro X
    obtain ⟨α, hα, h₀, h₁⟩ := hcore X
    change energy (ScalarComparison.baseCore g) (H (vectorLift g X)) (H (vectorLift g X)) = _
    rw [hH, h₁, ScalarComparison.connectionH1ToHodge_core]
    exact core_energy g hR F₀ F₁ X α hα h₀ h₁
  refine ⟨F₀, H, ?_, hreal, ?_⟩
  · intro X
    obtain ⟨α, hα, h₀, h₁⟩ := hcore X
    refine ⟨α, hα, h₀, ?_⟩
    rw [hH, h₁, ScalarComparison.connectionH1ToHodge_core]
  · intro a b
    let A := (energy (ScalarComparison.baseCore g)).bilinearComp H.toContinuousLinearMap
      H.toContinuousLinearMap
    let j := TensorH1ComplToTensorL2 g 1 0
    let B := vectorH1Energy g + (vectorL2RicciForm g hR).bilinearComp j j
    have hsA (v w : TensorH1Compl g 1 0) : A v w = A w v := by
      change ⟪derivatives (ScalarComparison.baseCore g) (H v),
        derivatives (ScalarComparison.baseCore g) (H w)⟫_ℝ =
        ⟪derivatives (ScalarComparison.baseCore g) (H w),
          derivatives (ScalarComparison.baseCore g) (H v)⟫_ℝ
      exact real_inner_comm _ _
    have hsB (v w : TensorH1Compl g 1 0) : B v w = B w v := by
      change vectorH1Energy g v w + vectorL2RicciForm g hR (j v) (j w) =
        vectorH1Energy g w v + vectorL2RicciForm g hR (j w) (j v)
      rw [vectorH1Energy_symm g v w, vectorL2RicciForm_symm g hR (j v) (j w)]
    exact bilinear_eq_of_diagonal A B hsA hsB hdiag a b

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
