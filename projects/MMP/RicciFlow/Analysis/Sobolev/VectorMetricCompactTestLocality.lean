/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorMetricFamilyFlux
import RicciFlow.Analysis.Sobolev.VectorQuotientEnergy

/-! # Actual moving vector forms against compact tests -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private abbrev tangentLift (g : SmoothRiemannianMetric I M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M)) :=
  smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g X⟩

open private coreEnergy from RicciFlow.Analysis.Sobolev.VectorQuotientEnergy in
omit [SigmaCompactSpace M] in
private lemma compact_pair_locality (g : SmoothRiemannianMetric I M)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (U X : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hnear : ∀ x ∈ tsupport X.val, ∀ᶠ y in 𝓝 x, χ y = 1) (x : M) :
    g.inner x ((compactTangentMul χ hχ U).val x) (X.val x) =
      g.inner x (U.val x) (X.val x) ∧
    coreEnergy g (compactTangentMul χ hχ U) X x = coreEnergy g U X x ∧
    ricciTensor g x ((compactTangentMul χ hχ U).val x) (X.val x) =
      ricciTensor g x (U.val x) (X.val x) := by
  by_cases hx : x ∈ tsupport X.val
  · have he : (compactTangentMul χ hχ U).val =ᶠ[𝓝 x] U.val := by
      filter_upwards [hnear x hx] with y hy
      change χ y • U.val y = U.val y
      rw [hy, one_smul]
    have hd := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (compactTangentMul χ hχ U).val.mdifferentiableAt U.val.mdifferentiableAt univ_mem he
    refine ⟨?_, ?_, ?_⟩
    · rw [he.self_of_nhds]
    · dsimp only [coreEnergy]
      rw [hd]
    · rw [he.self_of_nhds]
  · have hz : X.val x = 0 := image_eq_zero_of_notMem_tsupport hx
    have he : ∀ᶠ y in 𝓝 x, X.val y = (0 : ∀ y, TangentSpace I y) y := by
      filter_upwards [(isClosed_tsupport X.val).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hd : (LeviCivita g).toFun X.val x = 0 :=
      ((LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        X.val.mdifferentiableAt (mdifferentiableAt_zeroSection ..) univ_mem he).trans
          (LeviCivita g).isCovariantDerivativeOnUniv.zero
    refine ⟨by simp only [hz, map_zero], ?_, by simp only [hz, map_zero]⟩
    dsimp only [coreEnergy]
    rw [hd]
    simp only [ContinuousLinearMap.toLinearMap_zero, MetricFiberData.inner, map_zero]

open private coreEnergy from RicciFlow.Analysis.Sobolev.VectorQuotientEnergy in
private lemma family_pair_core
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B R : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ R * (g t).inner x v v)
    (t : K) (U X : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    vectorMetricFamilyMass q g hb hA t (tangentLift q U) (tangentLift q X) =
      ∫ x, (g t).inner x (U.val x) (X.val x) ∂riemannianVolumeMeasure I M (g t) ∧
    vectorMetricFamilyEnergy q g hb hA t (tangentLift q U) (tangentLift q X) =
      ∫ x, coreEnergy (g t) U X x ∂riemannianVolumeMeasure I M (g t) ∧
    vectorMetricFamilyRicci q g hb hA hR t (tangentLift q U) (tangentLift q X) =
      ∫ x, ricciTensor (g t) x (U.val x) (X.val x) ∂riemannianVolumeMeasure I M (g t) := by
  let F := vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property)
  have hF (Y : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
      F (tangentLift q Y) = tangentLift (g t) Y :=
    vectorH1MetricEquiv_tangent q (g t) (hb t t.property) (hA t t.property) Y
  have hj (Y : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
      TensorH1ComplToTensorL2 (g t) 1 0 (tangentLift (g t) Y) =
        (compactTangentTensorEquiv (g t) Y : TensorL2 1 0 (g t)) :=
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe (g t) 1 0 _
  refine ⟨?_, ?_, ?_⟩
  · change ⟪TensorH1ComplToTensorL2 (g t) 1 0 (F (tangentLift q U)),
      TensorH1ComplToTensorL2 (g t) 1 0 (F (tangentLift q X))⟫_ℝ = _
    rw [hF, hF, hj, hj]
    exact inner_vectorCoreToTensor (g t) (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support U X
  · change vectorH1Energy (g t) (F (tangentLift q U)) (F (tangentLift q X)) = _
    rw [hF, hF]
    exact (vectorH1Energy_core (g t) (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support U X).2
  · change vectorL2RicciForm (g t) (hR t t.property)
      (TensorH1ComplToTensorL2 (g t) 1 0 (F (tangentLift q U)))
      (TensorH1ComplToTensorL2 (g t) 1 0 (F (tangentLift q X))) = _
    rw [hF, hF, hj, hj]
    exact (vectorL2RicciForm_core (g t) (hR t t.property) U X).2

/-- Localizing the first factor near a compact test preserves all actual moving pairings. -/
theorem vectorMetricFamily_compact_test_locality
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B R : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ R * (g t).inner x v v)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (Aχ Bχ : ℝ) (hAχ : 0 ≤ Aχ) (hBχ : 0 ≤ Bχ)
    (haχ : ∀ x, |χ x| ≤ Aχ)
    (hbχ : ∀ x, Real.sqrt (q.inner x (gradFun q χ x) (gradFun q χ x)) ≤ Bχ)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hnear : ∀ x ∈ tsupport X.val, ∀ᶠ y in 𝓝 x, χ y = 1) :
    let W := vectorH1Mul q χ hχ Aχ Bχ hAχ hBχ haχ hbχ
    let z := smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q X⟩
    ∀ (t : K) (a : TensorH1Compl q 1 0),
      vectorMetricFamilyMass q g hb hA t (W a) z =
        vectorMetricFamilyMass q g hb hA t a z ∧
      vectorMetricFamilyEnergy q g hb hA t (W a) z =
        vectorMetricFamilyEnergy q g hb hA t a z ∧
      vectorMetricFamilyRicci q g hb hA hR t (W a) z =
        vectorMetricFamilyRicci q g hb hA hR t a z ∧
      vectorMetricFamilyFlux q g hb hA hR t (W a) z =
        vectorMetricFamilyFlux q g hb hA hR t a z := by
  intro W z t a
  have hm (a : TensorH1Compl q 1 0) :
      vectorMetricFamilyMass q g hb hA t (W a) z =
        vectorMetricFamilyMass q g hb hA t a z := by
    refine (denseRange_compactTangentTensorH1 q).induction_on a
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro U
    change vectorMetricFamilyMass q g hb hA t
      (vectorH1Mul q χ hχ Aχ Bχ hAχ hBχ haχ hbχ (tangentLift q U)) (tangentLift q X) =
        vectorMetricFamilyMass q g hb hA t (tangentLift q U) (tangentLift q X)
    rw [vectorH1Mul_core, (family_pair_core q g hb hA hR t _ X).1,
      (family_pair_core q g hb hA hR t U X).1]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      (compact_pair_locality (g t) χ hχ U X hnear x).1)
  have he (a : TensorH1Compl q 1 0) :
      vectorMetricFamilyEnergy q g hb hA t (W a) z =
        vectorMetricFamilyEnergy q g hb hA t a z := by
    refine (denseRange_compactTangentTensorH1 q).induction_on a
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro U
    change vectorMetricFamilyEnergy q g hb hA t
      (vectorH1Mul q χ hχ Aχ Bχ hAχ hBχ haχ hbχ (tangentLift q U)) (tangentLift q X) =
        vectorMetricFamilyEnergy q g hb hA t (tangentLift q U) (tangentLift q X)
    rw [vectorH1Mul_core, (family_pair_core q g hb hA hR t _ X).2.1,
      (family_pair_core q g hb hA hR t U X).2.1]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      (compact_pair_locality (g t) χ hχ U X hnear x).2.1)
  have hr (a : TensorH1Compl q 1 0) :
      vectorMetricFamilyRicci q g hb hA hR t (W a) z =
        vectorMetricFamilyRicci q g hb hA hR t a z := by
    refine (denseRange_compactTangentTensorH1 q).induction_on a
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro U
    change vectorMetricFamilyRicci q g hb hA hR t
      (vectorH1Mul q χ hχ Aχ Bχ hAχ hBχ haχ hbχ (tangentLift q U)) (tangentLift q X) =
        vectorMetricFamilyRicci q g hb hA hR t (tangentLift q U) (tangentLift q X)
    rw [vectorH1Mul_core, (family_pair_core q g hb hA hR t _ X).2.2,
      (family_pair_core q g hb hA hR t U X).2.2]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      (compact_pair_locality (g t) χ hχ U X hnear x).2.2)
  refine ⟨hm a, he a, hr a, ?_⟩
  change vectorMetricFamilyRicci q g hb hA hR t (W a) z -
    vectorMetricFamilyEnergy q g hb hA t (W a) z =
      vectorMetricFamilyRicci q g hb hA hR t a z - vectorMetricFamilyEnergy q g hb hA t a z
  rw [hr, he]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
