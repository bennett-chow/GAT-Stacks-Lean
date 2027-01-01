import SpinCIndex.evidence.ProRawResidualGraphPolynomialConsumer
import SpinCIndex.evidence.ProRawParametrixGraphConsumer
import SpinCIndex.evidence.ProRawDiracSquareConsumer
noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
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
open IndexTheory.SpinCIndex.ProJointL2ContinuityConsumer
open IndexTheory.SpinCIndex.ProRawParametrixGraphConsumer
open IndexTheory.SpinCIndex.ProRawDiracSquareConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixResidualConsumer
open IndexTheory.SpinCIndex.ProRawResidualGraphPolynomialConsumer
open IndexTheory.SpinCIndex.ProActualResidualL2BoundConsumer
namespace IndexTheory.SpinCIndex.ProOriginalResidualGraphConsumer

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

omit [RiemannianBundle (fun p : M => TangentSpace I p)] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle Model4 (fun p : M => TangentSpace I p)] in
private theorem positive_resolvent_rawFamily [CompactSpace M]
    (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, IndexTheory.Index.MetricTangentCoframe g x)
    (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)
    (hSquare : ∀ s : PositiveSmoothL2 C g, ∀ y,
      toSection I (riemannianVolumeMeasure I M g)
        (smoothBundleDiracMinus A g q hmatch R (smoothBundleDiracPlus A g q hmatch R s)) y =
      -(rawBundleConnLap g A.positiveCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s y)))
    (F : ∀ y, C.positiveCore.Fiber y) (s : ℕ → PositiveSmoothL2 C g)
    (hs : ∀ j y, toSection I (riemannianVolumeMeasure I M g) (s j) y =
      ((fun σ x => rawBundleConnLap g A.positiveCovariantDerivative σ x - K x (σ x))^[j]) F y)
    (v : PositiveSmoothL2 C g)
    (hv : ∀ y, toSection I (riemannianVolumeMeasure I M g) v y = F y -
      (2 : ℝ) • (rawBundleConnLap g A.positiveCovariantDerivative F y - K y (F y)) +
      ((fun σ x => rawBundleConnLap g A.positiveCovariantDerivative σ x - K x (σ x))^[2]) F y)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (inc : V →L[ℂ] PositiveL2Space C g) (D : V →L[ℂ] NegativeL2Space C g)
    (core : SmoothEnergyCore (E := PositiveSmoothL2 C g) (E' := NegativeSmoothL2 C g)
      inc D
      (show PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g from smoothBundleDiracPlus A g q hmatch R)
      (show NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g from smoothBundleDiracMinus A g q hmatch R))
    (hsource : core.sourceEmbedding = positiveSmoothEmbedding C g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖^2 ≤ ‖inc v‖^2 + ‖D v‖^2) :
    (energyResolvent inc D h ^ 2) (positiveSmoothEmbedding C g v) =
      positiveSmoothEmbedding C g (s 0) := by
  have hs0 : toSection I (riemannianVolumeMeasure I M g) (s 0) = F := funext (hs 0)
  have hs1 : toSection I (riemannianVolumeMeasure I M g) (s 1) =
      fun x => rawBundleConnLap g A.positiveCovariantDerivative F x - K x (F x) := funext (hs 1)
  have he : v = s 0 - (2 : ℂ) • s 1 + s 2 := by
    apply ContMDiffSection.ext
    intro y
    change toSection I (riemannianVolumeMeasure I M g) v y =
      toSection I (riemannianVolumeMeasure I M g) (s 0) y -
      (2 : ℂ) • toSection I (riemannianVolumeMeasure I M g) (s 1) y +
      toSection I (riemannianVolumeMeasure I M g) (s 2) y
    rw [hv, hs, hs, hs]
    simp only [Function.iterate_zero, Function.iterate_one, id_eq]
    norm_cast
  rw [he]
  apply originalPositive_resolventSquared_rawIterates A g q hmatch R K hSquare
    (s 0) (s 1) (s 2) ?_ ?_ inc D core hsource h
  · intro y
    rw [hs0]
    exact hs 1 y
  · intro y
    rw [hs1]
    exact hs 2 y

omit [RiemannianBundle (fun p : M => TangentSpace I p)] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle Model4 (fun p : M => TangentSpace I p)] in
private theorem negative_resolvent_rawFamily [CompactSpace M]
    (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, IndexTheory.Index.MetricTangentCoframe g x)
    (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)
    (hSquare : ∀ s : NegativeSmoothL2 C g, ∀ y,
      toSection I (riemannianVolumeMeasure I M g)
        (smoothBundleDiracPlus A g q hmatch R (smoothBundleDiracMinus A g q hmatch R s)) y =
      -(rawBundleConnLap g A.negativeCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s y)))
    (F : ∀ y, C.negativeCore.Fiber y) (s : ℕ → NegativeSmoothL2 C g)
    (hs : ∀ j y, toSection I (riemannianVolumeMeasure I M g) (s j) y =
      ((fun σ x => rawBundleConnLap g A.negativeCovariantDerivative σ x - K x (σ x))^[j]) F y)
    (v : NegativeSmoothL2 C g)
    (hv : ∀ y, toSection I (riemannianVolumeMeasure I M g) v y = F y -
      (2 : ℝ) • (rawBundleConnLap g A.negativeCovariantDerivative F y - K y (F y)) +
      ((fun σ x => rawBundleConnLap g A.negativeCovariantDerivative σ x - K x (σ x))^[2]) F y)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (inc : V →L[ℂ] NegativeL2Space C g) (D : V →L[ℂ] PositiveL2Space C g)
    (core : SmoothEnergyCore (E := NegativeSmoothL2 C g) (E' := PositiveSmoothL2 C g)
      inc D
      (show NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g from smoothBundleDiracMinus A g q hmatch R)
      (show PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g from smoothBundleDiracPlus A g q hmatch R))
    (hsource : core.sourceEmbedding = negativeSmoothEmbedding C g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖^2 ≤ ‖inc v‖^2 + ‖D v‖^2) :
    (energyResolvent inc D h ^ 2) (negativeSmoothEmbedding C g v) =
      negativeSmoothEmbedding C g (s 0) := by
  have hs0 : toSection I (riemannianVolumeMeasure I M g) (s 0) = F := funext (hs 0)
  have hs1 : toSection I (riemannianVolumeMeasure I M g) (s 1) =
      fun x => rawBundleConnLap g A.negativeCovariantDerivative F x - K x (F x) := funext (hs 1)
  have he : v = s 0 - (2 : ℂ) • s 1 + s 2 := by
    apply ContMDiffSection.ext
    intro y
    change toSection I (riemannianVolumeMeasure I M g) v y =
      toSection I (riemannianVolumeMeasure I M g) (s 0) y -
      (2 : ℂ) • toSection I (riemannianVolumeMeasure I M g) (s 1) y +
      toSection I (riemannianVolumeMeasure I M g) (s 2) y
    rw [hv, hs, hs, hs]
    simp only [Function.iterate_zero, Function.iterate_one, id_eq]
    norm_cast
  rw [he]
  apply originalNegative_resolventSquared_rawIterates A g q hmatch R K hSquare
    (s 0) (s 1) (s 2) ?_ ?_ inc D core hsource h
  · intro y
    rw [hs0]
    exact hs 1 y
  · intro y
    rw [hs1]
    exact hs 2 y

/-- Actual F_6 and its original resolvent graph vector are jointly continuous.
The latter is uniformly bounded on compact center/source sets, while the former
is O(t^4). These estimates and R²(v)=u are proved for the SAME objects from
natural original Green/core/coercivity and global square inputs. -/
theorem localPositiveResidual_originalResolventGraph [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc)
    (qGlobal : ι → ∀ x : M, IndexTheory.Index.MetricTangentCoframe g x)
    (hmatch : MatchesMetricCoframes (C := C) g qGlobal) (R : SpinCFrameRegularity4 A g qGlobal)
    (hSquare : ∀ s : PositiveSmoothL2 C g, ∀ y,
      toSection I (riemannianVolumeMeasure I M g)
        (smoothBundleDiracMinus A g qGlobal hmatch R (smoothBundleDiracPlus A g qGlobal hmatch R s)) y =
      -(rawBundleConnLap g A.positiveCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s y)))
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (inc : V →L[ℂ] PositiveL2Space C g) (D : V →L[ℂ] NegativeL2Space C g)
    (core : SmoothEnergyCore (E := PositiveSmoothL2 C g) (E' := NegativeSmoothL2 C g)
      inc D
      (show PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g from smoothBundleDiracPlus A g qGlobal hmatch R)
      (show NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g from smoothBundleDiracMinus A g qGlobal hmatch R))
    (hsource : core.sourceEmbedding = positiveSmoothEmbedding C g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖^2 ≤ ‖inc v‖^2 + ‖D v‖^2) :
    let L := fun σ x => rawBundleConnLap g A.positiveCovariantDerivative σ x - K x (σ x)
    ∃ Cb ≥ 0, ∃ Cu ≥ 0, ∃ u v : ((d.centerDomain × positiveSpinors) × positiveTimeDomain) → PositiveSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (u p) y =
        localPositiveParametrixResidual d K 6 p y) ∧
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (v p) y =
        localPositiveParametrixResidual d K 6 p y - (2 : ℝ) • L (localPositiveParametrixResidual d K 6 p) y +
          ((L^[2]) (localPositiveParametrixResidual d K 6 p)) y) ∧
      Continuous (fun p => positiveSmoothEmbedding C g (u p)) ∧
      Continuous (fun p => positiveSmoothEmbedding C g (v p)) ∧
      (∀ p, (energyResolvent inc D h ^ 2) (positiveSmoothEmbedding C g (v p)) =
        positiveSmoothEmbedding C g (u p)) ∧
      ∀ p ∈ Kc, ∀ ξ : positiveSpinors, ‖ξ‖ ≤ 1 →
        ∀ t : positiveTimeDomain, (t : ℝ) ≤ 1 →
        ‖positiveSmoothEmbedding C g (u ((p, ξ), t))‖ ≤ Cu * (t : ℝ)^4 ∧
        ‖positiveSmoothEmbedding C g (v ((p, ξ), t))‖ ≤ Cb := by
  obtain ⟨C₀, hC₀, s, hs, hc, hb⟩ := localPositiveActualResidual_six_L2_family_bound d hcov hK hKc
  obtain ⟨Cb, hCb, v, hv, hvc, hvb⟩ := localPositiveActualResidual_six_rawGraphPolynomial d hcov hK hKc
  let Cu := C₀ * Real.sqrt ((riemannianVolumeMeasure I M g) Set.univ).toReal
  have hCu : 0 ≤ Cu := mul_nonneg hC₀ (Real.sqrt_nonneg _)
  refine ⟨Cb, hCb, Cu, hCu, s 0, v, hs 0, hv, hc 0, hvc, ?_, ?_⟩
  · intro p
    exact positive_resolvent_rawFamily A g qGlobal hmatch R K hSquare
      (localPositiveParametrixResidual d K 6 p) (fun j => s j p) (fun j => hs j p)
      (v p) (hv p) inc D core hsource h
  · intro p hp ξ hξ t ht
    constructor
    · simpa only [Nat.mul_zero, Nat.sub_zero] using hb p hp ξ hξ t ht 0 (by omega)
    · exact hvb p hp ξ hξ t ht

#check @localPositiveResidual_originalResolventGraph
#print axioms localPositiveResidual_originalResolventGraph

/-- Actual F_6 and its original resolvent graph vector are jointly continuous.
The latter is uniformly bounded on compact center/source sets, while the former
is O(t^4). These estimates and R²(v)=u are proved for the SAME objects from
natural original Green/core/coercivity and global square inputs. -/
theorem localNegativeResidual_originalResolventGraph [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc)
    (qGlobal : ι → ∀ x : M, IndexTheory.Index.MetricTangentCoframe g x)
    (hmatch : MatchesMetricCoframes (C := C) g qGlobal) (R : SpinCFrameRegularity4 A g qGlobal)
    (hSquare : ∀ s : NegativeSmoothL2 C g, ∀ y,
      toSection I (riemannianVolumeMeasure I M g)
        (smoothBundleDiracPlus A g qGlobal hmatch R (smoothBundleDiracMinus A g qGlobal hmatch R s)) y =
      -(rawBundleConnLap g A.negativeCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s y)))
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (inc : V →L[ℂ] NegativeL2Space C g) (D : V →L[ℂ] PositiveL2Space C g)
    (core : SmoothEnergyCore (E := NegativeSmoothL2 C g) (E' := PositiveSmoothL2 C g)
      inc D
      (show NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g from smoothBundleDiracMinus A g qGlobal hmatch R)
      (show PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g from smoothBundleDiracPlus A g qGlobal hmatch R))
    (hsource : core.sourceEmbedding = negativeSmoothEmbedding C g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖^2 ≤ ‖inc v‖^2 + ‖D v‖^2) :
    let L := fun σ x => rawBundleConnLap g A.negativeCovariantDerivative σ x - K x (σ x)
    ∃ Cb ≥ 0, ∃ Cu ≥ 0, ∃ u v : ((d.centerDomain × negativeSpinors) × positiveTimeDomain) → NegativeSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (u p) y =
        localNegativeParametrixResidual d K 6 p y) ∧
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (v p) y =
        localNegativeParametrixResidual d K 6 p y - (2 : ℝ) • L (localNegativeParametrixResidual d K 6 p) y +
          ((L^[2]) (localNegativeParametrixResidual d K 6 p)) y) ∧
      Continuous (fun p => negativeSmoothEmbedding C g (u p)) ∧
      Continuous (fun p => negativeSmoothEmbedding C g (v p)) ∧
      (∀ p, (energyResolvent inc D h ^ 2) (negativeSmoothEmbedding C g (v p)) =
        negativeSmoothEmbedding C g (u p)) ∧
      ∀ p ∈ Kc, ∀ ξ : negativeSpinors, ‖ξ‖ ≤ 1 →
        ∀ t : positiveTimeDomain, (t : ℝ) ≤ 1 →
        ‖negativeSmoothEmbedding C g (u ((p, ξ), t))‖ ≤ Cu * (t : ℝ)^4 ∧
        ‖negativeSmoothEmbedding C g (v ((p, ξ), t))‖ ≤ Cb := by
  obtain ⟨C₀, hC₀, s, hs, hc, hb⟩ := localNegativeActualResidual_six_L2_family_bound d hcov hK hKc
  obtain ⟨Cb, hCb, v, hv, hvc, hvb⟩ := localNegativeActualResidual_six_rawGraphPolynomial d hcov hK hKc
  let Cu := C₀ * Real.sqrt ((riemannianVolumeMeasure I M g) Set.univ).toReal
  have hCu : 0 ≤ Cu := mul_nonneg hC₀ (Real.sqrt_nonneg _)
  refine ⟨Cb, hCb, Cu, hCu, s 0, v, hs 0, hv, hc 0, hvc, ?_, ?_⟩
  · intro p
    exact negative_resolvent_rawFamily A g qGlobal hmatch R K hSquare
      (localNegativeParametrixResidual d K 6 p) (fun j => s j p) (fun j => hs j p)
      (v p) (hv p) inc D core hsource h
  · intro p hp ξ hξ t ht
    constructor
    · simpa only [Nat.mul_zero, Nat.sub_zero] using hb p hp ξ hξ t ht 0 (by omega)
    · exact hvb p hp ξ hξ t ht

#check @localNegativeResidual_originalResolventGraph
#print axioms localNegativeResidual_originalResolventGraph

end IndexTheory.SpinCIndex.ProOriginalResidualGraphConsumer
