import IndexTheory.Index.ActualRealH1ScalarMultiplier4
import IndexTheory.Index.ActualNativeCutoffDerivativeL24
import IndexTheory.Index.ActualNativeCutoffExterior4
import IndexTheory.Index.ActualPhysicalNativeSmooth4
import IndexTheory.Index.HermitianSectionScalarMultiplier
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualNativeAntisymmetryL24
private theorem lp_sub_eq_add_sub_of_ae {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X)
    (f₁ f₂ g h₁ h₂ : MeasureTheory.Lp ℝ 2 μ) (F₁ F₂ G H₁ H₂ : X → ℝ)
    (hf₁ : f₁ =ᵐ[μ] F₁) (hf₂ : f₂ =ᵐ[μ] F₂) (hg : g =ᵐ[μ] G)
    (hh₁ : h₁ =ᵐ[μ] H₁) (hh₂ : h₂ =ᵐ[μ] H₂)
    (h : ∀ x, F₁ x-F₂ x=G x+H₁ x-H₂ x) : f₁-f₂=g+h₁-h₂ := by
  apply MeasureTheory.Lp.ext
  filter_upwards [MeasureTheory.Lp.coeFn_sub f₁ f₂,
    MeasureTheory.Lp.coeFn_sub (g+h₁) h₂,MeasureTheory.Lp.coeFn_add g h₁,
    hf₁,hf₂,hg,hh₁,hh₂] with x hs₁ hs₂ ha h₁' h₂' hg' h₃' h₄'
  simp only [Pi.sub_apply,Pi.add_apply] at hs₁ hs₂ ha
  rw [hs₁,hs₂,ha,h₁',h₂',hg',h₃',h₄']
  exact h x

private theorem dense_equality {S X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (e : S → X) (he : DenseRange e) (f g : X → Y)
    (hf : Continuous f) (hg : Continuous g) (h : ∀ s, f (e s)=g (e s)) (x : X) :
    f x=g x := congrFun (he.equalizer hf hg (funext h)) x

open ActualRealH1CutoffBound4 ActualRealH1ScalarMultiplier4
open ActualNativeCutoffDerivativeL24 ActualOriginalNativeSmooth4 ActualOriginalH1NativeL24
open ActualOriginalNativeConvergence4 ActualNativeCutoffExterior4 ActualPhysicalNativeSmooth4 ActualPhysicalNativeL24
open ActualExteriorChart4
open ActualCoulombH1WeakClosure4
open DPlusOnOriginalH1 ActualCoulombH1LowerBound4 CoulombCutoffEnergy4
open FullExteriorH1StokesClosure4 ActualCoulombH1Kernel4 ActualExteriorSquarePrimitive4
open FullExteriorOnOriginalH1 PhysicalHodgeStarL2 DPlusOnOriginalH1 MetricTwoFormRange4
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open Manifold Spin4.WeakLocalization4
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent
  SmoothRealCodifferential4 SmoothDPlus4 SmoothCoulombSymbol4 CoulombPrincipalSymbol4
  MetricComplexTwoForm4 Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology BigOperators
local notation "R4" => EuclideanSpace ℝ (Fin 4)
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


open CovectorFirstDerivativeFrame4 MetricCovectorFiniteFrame4 ActualCoulombFrameFormula4
  CoulombCutoffCommutator4 HermitianSectionChartL2 HermitianSectionLocalL2
open Spin4.DiracChartEstimate4
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))


open MeasureTheory FullExteriorChartUpper4 CoulombCutoffSupport4
open DifferentialGeometry.Integral.Measure HermitianSectionL2
open scoped ENNReal
variable [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumePositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g


open MetricCotangentH1Real MetricCotangentL2Real MetricCotangentCodifferentialH1
  FullExteriorH1Upper4 FullExteriorFrame4
variable {J : Type*} [Fintype J]
  (σ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (σ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : IsBoundedSMul ℝ (realH1Subspace Q σ a b ha hb) :=
  IsBoundedSMul.of_norm_smul_le (fun c u => by
    change ‖(c : ℂ) • u.1‖ ≤ ‖c‖ * ‖u.1‖
    simpa only [Complex.norm_real] using norm_smul_le (c : ℂ) u.1)
private local instance outputRealNS : NormedSpace ℝ
    (L2Space (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g)) :=
  NormedSpace.restrictScalars ℝ ℂ _

local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
variable (j : J) (η : C^∞⟮I,M;ℝ⟯)
  (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt (b j)))
  (hηone : ∀ x ∈ tsupport (σ j), η x=1)
  {χ : EuStd → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
  (hχa : tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (a j))
  (b₀ : M) (ρ : C^∞⟮I,M;ℝ⟯)
  (hρa : tsupport (ρ : M → ℝ) ⊆ (chartAt H (a j)).source)
  (hρb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C6 (complexCore C).Fiber b₀).baseSet)
  (hχb : ∀ y ∈ tsupport χ,
    (extChartAt I (a j)).symm (toEuclidean.symm y) ∈ C.baseSet (C.indexAt b₀))
  (hρone : ∀ y ∈ tsupport χ, ρ ((extChartAt I (a j)).symm (toEuclidean.symm y))=1)
  (i k : Fin (Module.finrank ℝ R4))

include hηone hρone in
/-- Actual smooth L2 antisymmetry identity. The ORIGINAL defining σ_j and the
independent physical ρ have distinct support obligations; ρ=1 only on the common
native support. Both dχ terms are retained explicitly. -/
theorem native_antisymmetry_smooth_L2
    (α : SmoothRealOneForm (I := I) (M := M)) :
    nativePartialL2 Q σ a b ha hb (realSmoothH1 Q σ a b ha hb α) j η hη hχ hχc hχa
      (toEuclidean.symm (EuclideanSpace.single k 1)) i -
    nativePartialL2 Q σ a b ha hb (realSmoothH1 Q σ a b ha hb α) j η hη hχ hχc hχa
      (toEuclidean.symm (EuclideanSpace.single i 1)) k =
    physicalNativeL2 C g q hq (a j) b₀ ρ hρa hρb hχ hχc hχa hχb
      (toEuclidean.symm (EuclideanSpace.single i 1)) (toEuclidean.symm (EuclideanSpace.single k 1))
      (smoothEmbedding I (riemannianVolumeMeasure I M g) (fullExterior C g q hm hq ((σ j) • α))) +
    cutoffDerivativeValueL2 Q σ a b ha hb j η hη hχ hχc hχa
      (toEuclidean.symm (EuclideanSpace.single k 1)) (realSmoothH1 Q σ a b ha hb α) i -
    cutoffDerivativeValueL2 Q σ a b ha hb j η hη hχ hχc hχa
      (toEuclidean.symm (EuclideanSpace.single i 1)) (realSmoothH1 Q σ a b ha hb α) k := by
  apply lp_sub_eq_add_sub_of_ae volume _ _ _ _ _ _ _ _ _ _
    (nativePartialL2_smooth_ae Q σ a b ha hb j η hη hχ hχc hχa
      (toEuclidean.symm (EuclideanSpace.single k 1)) hηone α i)
    (nativePartialL2_smooth_ae Q σ a b ha hb j η hη hχ hχc hχa
      (toEuclidean.symm (EuclideanSpace.single i 1)) hηone α k)
    (physicalNativeL2_smooth_ae C g q hm hq (a j) b₀ ρ hρa hρb hχ hχc hχa hχb
      (toEuclidean.symm (EuclideanSpace.single i 1)) (toEuclidean.symm (EuclideanSpace.single k 1)) ((σ j) • α))
    (cutoffDerivativeValueL2_smooth_ae Q σ a b ha hb j η hη hχ hχc hχa
      (toEuclidean.symm (EuclideanSpace.single k 1)) hηone α i)
    (cutoffDerivativeValueL2_smooth_ae Q σ a b ha hb j η hη hχ hχc hχa
      (toEuclidean.symm (EuclideanSpace.single i 1)) hηone α k)
  intro y
  have hρ : χ y * ρ ((extChartAt I (a j)).symm (toEuclidean.symm y)) = χ y := by
    by_cases hy : y ∈ tsupport χ
    · rw [hρone y hy,mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
  rw [hρ]
  exact native_cutoff_antisym_global (a j) ((σ j) • α) hχ hχa y
    (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)

include hηone hρone in
/-- The completed original native weak jets are the actual antisymmetrized
exterior of the original H1 localization, plus the two explicit outer-cutoff
commutators. This is obtained by SAME original H1 density and actual bounded
maps. It is not a claim that each localized exterior vanishes in the global kernel. -/
theorem native_antisymmetry_original_H1
    (u : realH1Subspace Q σ a b ha hb) :
    nativePartialL2 Q σ a b ha hb u j η hη hχ hχc hχa
      (toEuclidean.symm (EuclideanSpace.single k 1)) i -
    nativePartialL2 Q σ a b ha hb u j η hη hχ hχc hχa
      (toEuclidean.symm (EuclideanSpace.single i 1)) k =
    physicalNativeL2 C g q hq (a j) b₀ ρ hρa hρb hχ hχc hχa hχb
      (toEuclidean.symm (EuclideanSpace.single i 1)) (toEuclidean.symm (EuclideanSpace.single k 1))
      (fullExterior1 C g q hm hq Q σ a b ha hb (cutoffH1 g Q σ a b ha hb (σ j) u)) +
    cutoffDerivativeValueL2 Q σ a b ha hb j η hη hχ hχc hχa
      (toEuclidean.symm (EuclideanSpace.single k 1)) u i -
    cutoffDerivativeValueL2 Q σ a b ha hb j η hη hχ hχc hχa
      (toEuclidean.symm (EuclideanSpace.single i 1)) u k := by
  let F : realH1Subspace Q σ a b ha hb → Lp ℝ 2 (volume : Measure EuStd) := fun v =>
    nativePartialL2 Q σ a b ha hb v j η hη hχ hχc hχa
      (toEuclidean.symm (EuclideanSpace.single k 1)) i -
    nativePartialL2 Q σ a b ha hb v j η hη hχ hχc hχa
      (toEuclidean.symm (EuclideanSpace.single i 1)) k
  let G : realH1Subspace Q σ a b ha hb → Lp ℝ 2 (volume : Measure EuStd) := fun v =>
    physicalNativeL2 C g q hq (a j) b₀ ρ hρa hρb hχ hχc hχa hχb
      (toEuclidean.symm (EuclideanSpace.single i 1)) (toEuclidean.symm (EuclideanSpace.single k 1))
      (fullExterior1 C g q hm hq Q σ a b ha hb (cutoffH1 g Q σ a b ha hb (σ j) v)) +
    cutoffDerivativeValueL2 Q σ a b ha hb j η hη hχ hχc hχa
      (toEuclidean.symm (EuclideanSpace.single k 1)) v i -
    cutoffDerivativeValueL2 Q σ a b ha hb j η hη hχ hχc hχa
      (toEuclidean.symm (EuclideanSpace.single i 1)) v k
  change F u=G u
  refine dense_equality (realSmoothH1 Q σ a b ha hb) (denseRange_realSmoothH1 Q σ a b ha hb)
    F G ?_ ?_ ?_ u
  · exact (continuous_nativePartialL2 Q σ a b ha hb j η hη hχ hχc hχa _ i).sub
      (continuous_nativePartialL2 Q σ a b ha hb j η hη hχ hχc hχa _ k)
  · exact (((physicalNativeL2 C g q hq (a j) b₀ ρ hρa hρb hχ hχc hχa hχb _ _).continuous.comp
        ((fullExterior1 C g q hm hq Q σ a b ha hb).continuous.comp
          (cutoffH1 g Q σ a b ha hb (σ j)).continuous)).add
      (continuous_cutoffDerivativeValueL2 Q σ a b ha hb j η hη hχ hχc hχa _ i)).sub
      (continuous_cutoffDerivativeValueL2 Q σ a b ha hb j η hη hχ hχc hχa _ k)
  · intro α
    dsimp only [F,G]
    have hD := (congrArg (fun v => fullExterior1 C g q hm hq Q σ a b ha hb v)
      (cutoffH1_smooth C g q hm hq Q σ a b ha hb (σ j) α)).trans
      (fullExterior1_smooth C g q hm hq Q σ a b ha hb ((σ j) • α))
    have hP := congrArg (physicalNativeL2 C g q hq (a j) b₀ ρ hρa hρb hχ hχc hχa hχb
      (toEuclidean.symm (EuclideanSpace.single i 1)) (toEuclidean.symm (EuclideanSpace.single k 1))) hD
    exact (native_antisymmetry_smooth_L2 C g q hm hq Q σ a b ha hb j η hη hηone hχ hχc hχa
      b₀ ρ hρa hρb hχb hρone i k α).trans
      (congrArg (fun v : Lp ℝ 2 (volume : Measure EuStd) =>
        v + cutoffDerivativeValueL2 Q σ a b ha hb j η hη hχ hχc hχa
          (toEuclidean.symm (EuclideanSpace.single k 1)) (realSmoothH1 Q σ a b ha hb α) i -
        cutoffDerivativeValueL2 Q σ a b ha hb j η hη hχ hχc hχa
          (toEuclidean.symm (EuclideanSpace.single i 1)) (realSmoothH1 Q σ a b ha hb α) k) hP.symm)
end IndexTheory.Index.ActualNativeAntisymmetryL24
#print axioms IndexTheory.Index.ActualNativeAntisymmetryL24.native_antisymmetry_original_H1
#lint- only unusedArguments simpNF synTaut
