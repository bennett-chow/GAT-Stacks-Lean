import SpinCIndex.evidence.ProActualResidualL2BoundConsumer
noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProMetricCoframeFamilyConsumer
open IndexTheory.SpinCIndex.ProFramedBranchConsumer
open IndexTheory.SpinCIndex.ProFramedDensityConsumer
open IndexTheory.SpinCIndex.ProFramedParameterConsumer
open IndexTheory.SpinCIndex.ProOriginalCoordinateFamilyConsumer
open scoped Manifold ContDiff Topology
open IndexTheory.SpinCIndex.ProOriginalFramedFamilyConsumer
open IndexTheory.SpinCIndex.ProOpenParameterCutoffConsumer
open IndexTheory.SpinCIndex.ProOriginalLocalFamilyConsumer
open IndexTheory.SpinCIndex.ProLocalFamilyDataConsumer
open IndexTheory.SpinCIndex.ProLocalFrameDataConsumer
open IndexTheory.SpinCIndex.ProOpenCoefficientConsumer
open IndexTheory.SpinCIndex.ProJointSmoothL2Consumer
open IndexTheory.Index.HermitianSectionL2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.HeatEquation MeasureTheory
open Filter DifferentialGeometry.Geometry.Connection
open IndexTheory.SpinCIndex.ProLocalCoefficientDataConsumer
open IndexTheory.SpinCIndex.ProLocalSourceParameterConsumer
open IndexTheory.SpinCIndex.ProLocalCompactGeometryConsumer
open IndexTheory.SpinCIndex.ProFramedPhaseConsumer
open IndexTheory.SpinCIndex.ProCutoffPhaseGapConsumer
open IndexTheory.SpinCIndex.ProSupportedSectionConsumer
open IndexTheory.SpinCIndex.FamilyCutoffProbe
open IndexTheory.SpinCIndex.ProLocalGaussianSmoothConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixTimeConsumer
open IndexTheory.SpinCIndex.ProJointL2ContinuityConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixDerivativeConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixResidualConsumer
open IndexTheory.SpinCIndex.ProLocalNativeTransportConsumer
open IndexTheory.SpinCIndex.ProLocalNativeCoefficientConsumer
open IndexTheory.SpinCIndex.ProLocalChartConsumer
open DifferentialGeometry.Geometry.Operator
open IndexTheory.SpinCIndex.ProLocalResidualIdentityConsumer
open IndexTheory.SpinCIndex.ProLocalResidualSupportConsumer
open IndexTheory.SpinCIndex.ProLocalTerminalAmplitudeConsumer
open IndexTheory.SpinCIndex.ProLocalCommutatorAmplitudeConsumer
open IndexTheory.SpinCIndex.ProLocalPhaseAmplitudeConsumer
open IndexTheory.SpinCIndex.ProGaussianCommutatorAssemblyConsumer
open IndexTheory.SpinCIndex.ProLocalResidualAssemblyConsumer
open IndexTheory.SpinCIndex.ProIteratedOperatorAssemblyConsumer
open IndexTheory.SpinCIndex.ProLocalResidualIterateAssemblyConsumer
open IndexTheory.SpinCIndex.ProResidualAmplitudeWeightConsumer
open IndexTheory.SpinCIndex.ProResidualFiniteNormConsumer
open IndexTheory.SpinCIndex.ProActualResidualBoundConsumer
open IndexTheory.SpinCIndex.ProSmoothL2NormConsumer
open IndexTheory.SpinCIndex.ProActualResidualL2BoundConsumer
namespace IndexTheory.SpinCIndex.ProRawResidualGraphPolynomialConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
private local instance : NeZero (Module.finrank ℝ Model4) := ⟨by simp [Model4]⟩
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle Model4 (fun p : M => TangentSpace I p)]
  (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  (q : ∀ p, MetricTangentCoframe g p) {c : M}
  (B : DiagonalInverseBranch g hEnorm c)
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)


variable {g hEnorm q B A} {i : ι}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors






/-- An actual original smooth-L² family representing F_6-2 L F_6+L² F_6
is jointly continuous and uniformly bounded. This is a RAW polynomial identity;
no comparison with the domain of the closed (1+P)² operator is asserted. -/
theorem localPositiveActualResidual_six_rawGraphPolynomial [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) :
    let L := fun σ x => rawBundleConnLap g A.positiveCovariantDerivative σ x - K x (σ x)
    ∃ Cb ≥ 0, ∃ v : ((d.centerDomain × positiveSpinors) × positiveTimeDomain) → PositiveSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (v p) y =
        localPositiveParametrixResidual d K 6 p y -
        (2 : ℝ) • L (localPositiveParametrixResidual d K 6 p) y +
        ((L^[2]) (localPositiveParametrixResidual d K 6 p)) y) ∧
      Continuous (fun p => positiveSmoothEmbedding C g (v p)) ∧
      ∀ p ∈ Kc, ∀ ξ : positiveSpinors, ‖ξ‖ ≤ 1 →
        ∀ t : positiveTimeDomain, (t : ℝ) ≤ 1 →
        ‖positiveSmoothEmbedding C g (v ((p, ξ), t))‖ ≤ Cb := by
  obtain ⟨Cb, hCb, s, hs, hc, hb⟩ := localPositiveActualResidual_six_L2_family_bound d hcov hK hKc
  let D := Cb * Real.sqrt ((riemannianVolumeMeasure I M g) Set.univ).toReal
  have hD : 0 ≤ D := mul_nonneg hCb (Real.sqrt_nonneg _)
  let v := fun p => s 0 p - (2 : ℂ) • s 1 p + s 2 p
  have hv p : positiveSmoothEmbedding C g (v p) = positiveSmoothEmbedding C g (s 0 p) -
      (2 : ℂ) • positiveSmoothEmbedding C g (s 1 p) + positiveSmoothEmbedding C g (s 2 p) := by
    dsimp only [v]
    rw [( positiveSmoothEmbedding C g).map_add,
      (positiveSmoothEmbedding C g).map_sub, (positiveSmoothEmbedding C g).map_smul]
  refine ⟨4 * D, by positivity, v, ?_, ?_, ?_⟩
  · intro p y
    change toSection I (riemannianVolumeMeasure I M g) (s 0 p) y -
      (2 : ℂ) • toSection I (riemannianVolumeMeasure I M g) (s 1 p) y +
      toSection I (riemannianVolumeMeasure I M g) (s 2 p) y = _
    rw [hs, hs, hs]
    simp only [Function.iterate_zero, Function.iterate_one, id_eq]
    norm_cast
  · simp only [hv]
    apply Continuous.add
    · apply Continuous.sub (hc 0)
      exact (hc 1).const_smul (2 : ℂ)
    · exact hc 2
  · intro p hp ξ hξ t ht1
    have hnorm (j : ℕ) (hj : j ≤ 2) : ‖positiveSmoothEmbedding C g (s j ((p, ξ), t))‖ ≤ D := by
      exact (hb p hp ξ hξ t ht1 j hj).trans
        (mul_le_of_le_one_right hD (pow_le_one₀ t.property.le ht1))
    rw [hv]
    calc
      _ ≤ ‖positiveSmoothEmbedding C g (s 0 ((p, ξ), t)) -
          (2 : ℂ) • positiveSmoothEmbedding C g (s 1 ((p, ξ), t))‖ +
          ‖positiveSmoothEmbedding C g (s 2 ((p, ξ), t))‖ := norm_add_le _ _
      _ ≤ (‖positiveSmoothEmbedding C g (s 0 ((p, ξ), t))‖ +
          ‖(2 : ℂ) • positiveSmoothEmbedding C g (s 1 ((p, ξ), t))‖) +
          ‖positiveSmoothEmbedding C g (s 2 ((p, ξ), t))‖ :=
        add_le_add (norm_sub_le _ _) (le_refl _)
      _ ≤ (D + 2 * D) + D := by
        rw [norm_smul, RCLike.norm_ofNat]
        exact add_le_add (add_le_add (hnorm 0 (by norm_num))
          (mul_le_mul_of_nonneg_left (hnorm 1 (by norm_num)) (by norm_num))) (hnorm 2 le_rfl)
      _ = 4 * D := by ring

#check @localPositiveActualResidual_six_rawGraphPolynomial
#print axioms localPositiveActualResidual_six_rawGraphPolynomial

/-- An actual original smooth-L² family representing F_6-2 L F_6+L² F_6
is jointly continuous and uniformly bounded. This is a RAW polynomial identity;
no comparison with the domain of the closed (1+P)² operator is asserted. -/
theorem localNegativeActualResidual_six_rawGraphPolynomial [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) :
    let L := fun σ x => rawBundleConnLap g A.negativeCovariantDerivative σ x - K x (σ x)
    ∃ Cb ≥ 0, ∃ v : ((d.centerDomain × negativeSpinors) × positiveTimeDomain) → NegativeSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (v p) y =
        localNegativeParametrixResidual d K 6 p y -
        (2 : ℝ) • L (localNegativeParametrixResidual d K 6 p) y +
        ((L^[2]) (localNegativeParametrixResidual d K 6 p)) y) ∧
      Continuous (fun p => negativeSmoothEmbedding C g (v p)) ∧
      ∀ p ∈ Kc, ∀ ξ : negativeSpinors, ‖ξ‖ ≤ 1 →
        ∀ t : positiveTimeDomain, (t : ℝ) ≤ 1 →
        ‖negativeSmoothEmbedding C g (v ((p, ξ), t))‖ ≤ Cb := by
  obtain ⟨Cb, hCb, s, hs, hc, hb⟩ := localNegativeActualResidual_six_L2_family_bound d hcov hK hKc
  let D := Cb * Real.sqrt ((riemannianVolumeMeasure I M g) Set.univ).toReal
  have hD : 0 ≤ D := mul_nonneg hCb (Real.sqrt_nonneg _)
  let v := fun p => s 0 p - (2 : ℂ) • s 1 p + s 2 p
  have hv p : negativeSmoothEmbedding C g (v p) = negativeSmoothEmbedding C g (s 0 p) -
      (2 : ℂ) • negativeSmoothEmbedding C g (s 1 p) + negativeSmoothEmbedding C g (s 2 p) := by
    dsimp only [v]
    rw [( negativeSmoothEmbedding C g).map_add,
      (negativeSmoothEmbedding C g).map_sub, (negativeSmoothEmbedding C g).map_smul]
  refine ⟨4 * D, by positivity, v, ?_, ?_, ?_⟩
  · intro p y
    change toSection I (riemannianVolumeMeasure I M g) (s 0 p) y -
      (2 : ℂ) • toSection I (riemannianVolumeMeasure I M g) (s 1 p) y +
      toSection I (riemannianVolumeMeasure I M g) (s 2 p) y = _
    rw [hs, hs, hs]
    simp only [Function.iterate_zero, Function.iterate_one, id_eq]
    norm_cast
  · simp only [hv]
    apply Continuous.add
    · apply Continuous.sub (hc 0)
      exact (hc 1).const_smul (2 : ℂ)
    · exact hc 2
  · intro p hp ξ hξ t ht1
    have hnorm (j : ℕ) (hj : j ≤ 2) : ‖negativeSmoothEmbedding C g (s j ((p, ξ), t))‖ ≤ D := by
      exact (hb p hp ξ hξ t ht1 j hj).trans
        (mul_le_of_le_one_right hD (pow_le_one₀ t.property.le ht1))
    rw [hv]
    calc
      _ ≤ ‖negativeSmoothEmbedding C g (s 0 ((p, ξ), t)) -
          (2 : ℂ) • negativeSmoothEmbedding C g (s 1 ((p, ξ), t))‖ +
          ‖negativeSmoothEmbedding C g (s 2 ((p, ξ), t))‖ := norm_add_le _ _
      _ ≤ (‖negativeSmoothEmbedding C g (s 0 ((p, ξ), t))‖ +
          ‖(2 : ℂ) • negativeSmoothEmbedding C g (s 1 ((p, ξ), t))‖) +
          ‖negativeSmoothEmbedding C g (s 2 ((p, ξ), t))‖ :=
        add_le_add (norm_sub_le _ _) (le_refl _)
      _ ≤ (D + 2 * D) + D := by
        rw [norm_smul, RCLike.norm_ofNat]
        exact add_le_add (add_le_add (hnorm 0 (by norm_num))
          (mul_le_mul_of_nonneg_left (hnorm 1 (by norm_num)) (by norm_num))) (hnorm 2 le_rfl)
      _ = 4 * D := by ring

#check @localNegativeActualResidual_six_rawGraphPolynomial
#print axioms localNegativeActualResidual_six_rawGraphPolynomial

end IndexTheory.SpinCIndex.ProRawResidualGraphPolynomialConsumer
