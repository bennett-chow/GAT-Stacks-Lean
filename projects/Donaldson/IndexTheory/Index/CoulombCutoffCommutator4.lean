import IndexTheory.Index.ActualCoulombPhysicalNeighborhood4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CoulombCutoffCommutator4
open DifferentialGeometry.Geometry.Connection
open ActualCoulombLocalCoercivity4 FrozenGradientComparison4
open ActualFrozenCoulomb4 LocalDirectionalCoulomb4 SplitCoulombOperator4
open CoulombCenterNormalization4 CoulombFrozenFrameAlgebra4
open ActualCoulombCoefficientRegularity4 ActualCoulombChartFormula4
open FixedFrameCoulomb4 MetricCovectorFiniteFrame4 MetricCovectorFrameCoordinates4
  CoulombBilinearCoordinates4 FlatCoulombEnergy4 ScalarFrameVector4
  ActualCoulombDirectionalFormula4 Spin4.ChartCoefficients4 Spin4.CutoffPrincipal4
  FirstOrderGraphMollification
open MeasureTheory
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent
  SmoothRealCodifferential4 SmoothDPlus4 SmoothCoulombSymbol4 CoulombPrincipalSymbol4
  MetricComplexTwoForm4 Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology BigOperators
local notation "R4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {κ : Type*} (Q : MetricCoframeCover g κ)

open CovectorChartZeroExtension4 HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
open ActualCoulombZeroChart4
variable [CompactSpace M]
open CoulombCutoffSupport4 SupportedChartIndicator4 PushedPhysicalEnergy4
open CovectorCoordinateNorm4 MetricCotangentL2Real ActualCoulombFrameFormula4
open DifferentialGeometry.Integral.Measure
variable [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open HermitianSectionL2 HermitianSectionLocalL2 Spin4.ConnectionH1Comparison4
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumePositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
/-- The exact physical Coulomb symbol has operator norm at most the norm of
its differential covector, in the original max product target. -/
theorem symbol_norm_le (ξ a : R4) : ‖coulombSymbol ξ a‖ ≤ ‖ξ‖*‖a‖ := by
  have h := symbol_norm_sq ξ a
  rw [coulombSymbol_apply,Prod.norm_def]
  apply max_le
  · rw [norm_neg,Real.norm_eq_abs]
    nlinarith [sq_nonneg ‖plusSymbol ξ a‖,abs_nonneg (inner ℝ ξ a),mul_nonneg (norm_nonneg ξ) (norm_nonneg a)]
  · nlinarith [sq_nonneg (inner ℝ ξ a),sq_abs (inner ℝ ξ a),norm_nonneg (plusSymbol ξ a),
      mul_nonneg (norm_nonneg ξ) (norm_nonneg a)]

omit [I.Boundaryless] [BoundarylessManifold I M] [CompactSpace M] [T2Space M] in
/-- Any actual metric-frame covector coordinates retain the original physical
Hermitian covector norm; the original cover Q remains arbitrary. -/
theorem metric_coordinates_norm (α : SmoothRealOneForm (I := I) (M := M))
    (x : M) (p : MetricTangentCoframe g x) :
    ‖covectorCoordinates g x p (α x)‖ = ‖Q.fromRealForm α x‖ := by
  have h := metricCovectorSharp_norm_sq g x p (α x)
  have hQ := Q.fromRealForm_norm_sq α x
  change ‖covectorCoordinates g x p (α x)‖^2=_ at h
  nlinarith [norm_nonneg (covectorCoordinates g x p (α x)),norm_nonneg (Q.fromRealForm α x)]

omit [I.Boundaryless] [BoundarylessManifold I M] [CompactSpace M] [T2Space M] in
/-- Real scalar multiplication commutes with the genuine covector embedding. -/
theorem fromRealForm_scalar_product (ρ : C^∞⟮I,M;ℝ⟯)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    Q.fromRealForm (ρ • α) = ρ • Q.fromRealForm α := by
  apply ContMDiffSection.ext
  intro x
  change MetricComplexCotangent.coordinates (Q.coframe (Q.indexAt x) x) (Complex.ofRealCLM.comp (ρ x • α x)) =
    ρ x • MetricComplexCotangent.coordinates (Q.coframe (Q.indexAt x) x) (Complex.ofRealCLM.comp (α x))
  ext r
  simp [MetricComplexCotangent.coordinates,Complex.real_smul]

omit [T2Space M] in
/-- The actual commutator is bounded by one cutoff/geometry constant before
all original covectors and points; it does not use any covector Sobolev bound. -/
theorem exists_cutoff_pointwise_bound (ρ : C^∞⟮I,M;ℝ⟯) :
    ∃ R : ℝ, 0≤R ∧ ∀ (α : SmoothRealOneForm (I := I) (M := M)) (x : M),
      ‖coulombValue C g q hm hq Q (ρ • α) x‖ ≤
        R*(‖coulombValue C g q hm hq Q α x‖+‖Q.fromRealForm α x‖) ∧
      ‖Q.fromRealForm (ρ • α) x‖ ≤ R*‖Q.fromRealForm α x‖ := by
  obtain ⟨R₀,hR₀⟩ := (HasCompactSupport.of_compactSpace (ρ : M → ℝ)).exists_bound_of_continuous
    ρ.contMDiff.continuous
  have hc : Continuous (fun x => ‖Q.fromRealForm (cutoffDifferential ρ.contMDiff) x‖) :=
    continuous_norm_section (Q.fromRealForm (cutoffDifferential ρ.contMDiff)).contMDiff.continuous
  obtain ⟨R₁,hR₁⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous hc
  let R := |R₀|+|R₁|+1
  have hR : 0≤R := by dsimp [R]; positivity
  have hb₀ : R₀≤R := by dsimp [R]; linarith [le_abs_self R₀,abs_nonneg R₁]
  have hb₁ : R₁≤R := by dsimp [R]; linarith [le_abs_self R₁,abs_nonneg R₀]
  refine ⟨R,hR,?_⟩
  intro α x
  have hρ : ‖ρ x‖≤R := (hR₀ x).trans hb₀
  have hd : ‖Q.fromRealForm (cutoffDifferential ρ.contMDiff) x‖≤R :=
    (by simpa only [norm_norm] using hR₁ x : ‖Q.fromRealForm (cutoffDifferential ρ.contMDiff) x‖≤R₁).trans hb₁
  have hs := symbol_norm_le
    (covectorCoordinates g x (q (C.indexAt x) x) (cutoffDifferential ρ.contMDiff x))
    (covectorCoordinates g x (q (C.indexAt x) x) (α x))
  rw [metric_coordinates_norm g Q,metric_coordinates_norm g Q] at hs
  constructor
  · rw [coulombValue_scalar_product]
    calc
      _ ≤ ‖ρ x • coulombValue C g q hm hq Q α x‖ +
          ‖coulombSymbol (covectorCoordinates g x (q (C.indexAt x) x) (cutoffDifferential ρ.contMDiff x))
            (covectorCoordinates g x (q (C.indexAt x) x) (α x))‖ := norm_add_le _ _
      _ ≤ R*‖coulombValue C g q hm hq Q α x‖+R*‖Q.fromRealForm α x‖ := by
        rw [norm_smul]
        exact add_le_add (mul_le_mul_of_nonneg_right hρ (norm_nonneg _))
          (hs.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _)))
      _ = _ := (mul_add _ _ _).symm
  · rw [fromRealForm_scalar_product]
    change ‖ρ x • Q.fromRealForm α x‖≤_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hρ (norm_nonneg _)

end IndexTheory.Index.CoulombCutoffCommutator4
#print axioms IndexTheory.Index.CoulombCutoffCommutator4.exists_cutoff_pointwise_bound
#lint- only unusedArguments simpNF synTaut
