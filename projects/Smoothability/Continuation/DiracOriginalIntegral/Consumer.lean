import Continuation.DiracCurvatureIndex.All
import Continuation.DiracCurvatureVolume.All
import Continuation.DiracCurvatureSmooth.All
import Continuation.DiracCurvatureDeRham.All
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ZeroDim
import Continuation.DiracOriginalIntegral.All

/-! The index theorem requires only the original compact closed tangent Spin manifold. -/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace Smoothability.SpinSpinCCompatibility

variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

example (s : TangentSpinLift I M) :
    (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
      (1 / (192 * Real.pi ^ 2)) * ∫ p,
        let e := (s.frameProjection
          (⟨p, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).frame
        s.tangentCurvatureTraceFourForm p (fun i => e (Pi.single i 1)) ∂s.metricVolume :=
  positiveSpinorH1Dirac_index_eq_curvature_integral (s := s)

omit [I.Boundaryless] [CompactSpace M] [Nonempty M] in
example (s : TangentSpinLift I M) (x : M) :
    let _ : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)) :=
      .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let _ : Fact (Module.finrank ℝ (TangentSpace I x) = 4) := ⟨s.modelRank⟩
    let e := (s.frameProjection
      (⟨x, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).frame
    (s.tangentCurvatureTraceFourForm x).toAlternatingMap =
      s.tangentCurvatureTraceFourForm x (fun i => e (Pi.single i 1)) •
        (s.orientation x).volumeForm :=
  s.tangentCurvatureTraceFourForm_eq_smul_volumeForm_principal_frame x

end Smoothability.SpinSpinCCompatibility

example (f : (EuclideanSpace ℝ (Fin 0)) [⋀^Fin 0]→ₗ[ℝ] ℝ) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0) := ⟨by simp⟩
    let b := EuclideanSpace.basisFun (Fin 0) ℝ
    f = f b • b.toBasis.orientation.volumeForm := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0) := ⟨by simp⟩
  exact f.eq_smul_volumeForm _ (EuclideanSpace.basisFun (Fin 0) ℝ) rfl

section CurvatureSmoothConsumer
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

example (s : Smoothability.TangentSpinLift I M) :
    s.tangentCurvatureTraceSmoothFourForm.IsClosed ∧
      (s.tangentCurvatureTraceSmoothFourForm).1 =
        (fun x => s.tangentCurvatureTraceFourForm x) :=
  ⟨s.tangentCurvatureTraceSmoothFourForm_isClosed,
    s.tangentCurvatureTraceSmoothFourForm_toRoughForm⟩
end CurvatureSmoothConsumer

example (φ : TauCeti.RoughForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
    (EuclideanSpace ℝ (Fin 0)) ℝ 0) : TauCeti.mextDeriv φ = 0 :=
  TauCeti.mextDeriv_eq_zero_of_finrank_le φ (by simp)

example (f : ℝ → (EuclideanSpace ℝ (Fin 0)) [⋀^Fin 0]→L[ℝ] ℝ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 0)) [⋀^Fin 0]→L[ℝ] ℝ) ∞ f ↔
      ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t => f t (EuclideanSpace.basisFun (Fin 0) ℝ)) :=
  ContinuousAlternatingMap.contMDiff_iff_apply_basis
    (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis

section NativeClassConsumer
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M]

example (s : Smoothability.TangentSpinLift I M) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    ∀ o : TauCeti.Manifold.Orientation I M (Fin 4),
      TauCeti.deRhamCohomology.integralₗ o s.tangentCurvatureTraceDeRhamClass =
        TauCeti.integralTopForm o (fun x => s.tangentCurvatureTraceFourForm x) :=
  s.integralₗ_tangentCurvatureTraceDeRhamClass
end NativeClassConsumer

section ZeroDimConsumer
local notation "E₀" => EuclideanSpace ℝ (Fin 0)
private local instance : MeasurableSpace E₀ := borel E₀
private local instance : BorelSpace E₀ := ⟨rfl⟩

example :
    ∃ c : TauCeti.deRhamCohomology 𝓘(ℝ, E₀) E₀ 0,
      TauCeti.deRhamCohomology.integralₗ
        (TauCeti.Manifold.Orientation.model
          (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.orientation (by simp)) c = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis
  let o := TauCeti.Manifold.Orientation.model (I := 𝓘(ℝ, E₀)) b.orientation (by simp)
  let φ : TauCeti.SmoothForm 𝓘(ℝ, E₀) E₀ ℝ 0 :=
    ⟨TauCeti.RoughForm.ofFunction 𝓘(ℝ, E₀) (fun _ => (1 : ℝ)),
      (TauCeti.isSmoothForm_ofFunction_iff).mpr contMDiff_const⟩
  have hφ : φ ∈ TauCeti.closedForms 𝓘(ℝ, E₀) E₀ 0 :=
    (TauCeti.mem_closedForms _ _).mpr
      (TauCeti.mextDeriv_eq_zero_of_finrank_le φ.1 (by simp))
  refine ⟨TauCeti.deRhamCohomology.mk 𝓘(ℝ, E₀) 0 ⟨φ, hφ⟩, ?_⟩
  rw [TauCeti.deRhamCohomology.integralₗ_mk]
  change TauCeti.integralTopForm o (TauCeti.RoughForm.ofFunction _ (fun _ => (1 : ℝ))) = 1
  rw [TauCeti.integralTopForm_ofFunction_zeroDim o b (fun _ => (1 : ℝ)) (0 : E₀)
    (by intro y _; exact Set.mem_singleton_iff.mpr (Subsingleton.elim _ _))]
  simp only [o, TauCeti.Manifold.Orientation.orientationAt_model, mul_one]
  convert congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ))
    (Orientation.signBasis_orientation b) using 1 <;> first | rfl | norm_num
end ZeroDimConsumer

section IntrinsicIndexConsumer
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

example (s : Smoothability.TangentSpinLift I M) :
    (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
      (1 / (192 * Real.pi ^ 2)) *
        TauCeti.integralTopForm s.topFormOrientation
          (fun x => s.tangentCurvatureTraceFourForm x) :=
  Smoothability.SpinSpinCCompatibility.positiveSpinorH1Dirac_index_eq_integralTopForm_curvature s

example (s : Smoothability.TangentSpinLift I M) :
    (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
      (1 / (192 * Real.pi ^ 2)) *
        TauCeti.deRhamCohomology.integralₗ s.topFormOrientation
          s.tangentCurvatureTraceDeRhamClass :=
  Smoothability.SpinSpinCCompatibility.positiveSpinorH1Dirac_index_eq_deRham_integral_curvature s

example (s : Smoothability.TangentSpinLift I M) :
    s.topFormOrientation.toVectorBundleOrientation = s.orientation :=
  s.topFormOrientation_toVectorBundleOrientation
end IntrinsicIndexConsumer

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 0)] (e : OrthonormalBasis (Fin 0) ℝ E) :
    (-e.toBasis.orientation).volumeForm e = -1 := by
  rw [Orientation.volumeForm_apply_orthonormalBasis_eq_signBasis,
    Orientation.signBasis_neg, Orientation.signBasis_orientation]
  norm_num

namespace OriginalPontryaginConsumer
open Bundle IndexTheory Smoothability
open scoped Manifold ContDiff
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
  (s : TangentSpinLift 𝓘(ℝ, Euclidean4) M)

example (x : M) : pontryaginFormAt s.metric x =
    (-(1 / (8 * Real.pi ^ 2))) • s.tangentCurvatureTraceFourForm x :=
  s.pontryaginFormAt_metric_eq_smul_curvatureTrace x

example : TauCeti.IsSmoothBundleForm (I := 𝓘(ℝ, Euclidean4)) (F := ℝ)
    (V := Bundle.Trivial M ℝ) ∞ (fun x => pontryaginFormAt s.metric x) :=
  s.isSmoothBundleForm_pontryaginFormAt_metric

example (o : TauCeti.Manifold.Orientation 𝓘(ℝ, Euclidean4) M (Fin 4)) :
    TauCeti.integralTopForm (-o) (fun x => pontryaginFormAt s.metric x) =
      -TauCeti.integralTopForm o (fun x => pontryaginFormAt s.metric x) :=
  TauCeti.integralTopForm_neg _ _

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

example [CompactSpace M] [Nonempty M] :
    (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
      (-(1 / 24 : ℝ)) * TauCeti.integralTopForm s.topFormOrientation
        (fun x => pontryaginFormAt s.metric x) :=
  SpinSpinCCompatibility.positiveSpinorH1Dirac_index_eq_integralTopForm_pontryagin s

end OriginalPontryaginConsumer

section OriginalIntegralConsumer
open DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {n : ℕ}
  (g h : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
  (α : DifferentialForm I M n)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

example : IndexTheory.integralTopForm h o.opposite α = -IndexTheory.integralTopForm g o α := by
  rw [IndexTheory.integralTopForm_opposite_of_compactSpace,
    IndexTheory.integralTopForm_changeMetric_of_compactSpace h g]

example : Integrable (IndexTheory.topFormDensity g o α)
    (Integral.Measure.riemannianVolumeMeasure I M g) :=
  IndexTheory.integrable_topFormDensity_of_compactSpace g o α

example (o' : TauCeti.Manifold.Orientation I M (Fin n)) (φ : TauCeti.SmoothForm I M ℝ n) :
    IndexTheory.integralTopForm g (ManifoldOrientation.equivOrientation.symm o')
      ((differentialFormEquivSmoothForm I M n).symm φ) = TauCeti.integralTopForm o' φ.1 :=
  IndexTheory.integralTopForm_equiv_symm g o' φ

example : IndexTheory.integralTopForm g o (IndexTheory.metricVolumeForm g o) =
    (Integral.Measure.riemannianVolumeMeasure I M g).real Set.univ := by
  unfold IndexTheory.integralTopForm
  rw [IndexTheory.topFormDensity_volumeForm]
  change (∫ _ : M, (1 : ℝ) ∂Integral.Measure.riemannianVolumeMeasure I M g) = _
  simp only [integral_const, smul_eq_mul, mul_one]
end OriginalIntegralConsumer

section ZeroDimOriginalVolumeConsumer
open DifferentialGeometry
local notation "E₀" => EuclideanSpace ℝ (Fin 0)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₀ M]
  [IsManifold 𝓘(ℝ, E₀) ∞ M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E₀) M) (o : ManifoldOrientation 𝓘(ℝ, E₀) M 0)

example : ContMDiff 𝓘(ℝ, E₀) (𝓘(ℝ, E₀).prod 𝓘(ℝ, E₀ [⋀^Fin 0]→L[ℝ] ℝ)) ∞
    (fun x => TotalSpace.mk' (E₀ [⋀^Fin 0]→L[ℝ] ℝ) x
      (IndexTheory.metricVolumeFormAt g o.opposite x)) :=
  IndexTheory.metricVolumeFormAt_contMDiff g o.opposite

example : ManifoldOrientation.equivOrientation.symm
    (-ManifoldOrientation.equivOrientation o) = o.opposite := by
  rw [ManifoldOrientation.equivOrientation_symm_neg, Equiv.symm_apply_apply]
end ZeroDimOriginalVolumeConsumer

namespace OriginalIntegralIndexConsumer
open IndexTheory Smoothability
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]
  (s : TangentSpinLift 𝓘(ℝ, Euclidean4) M)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

example : (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
    (-(1 / 24 : ℝ)) * IndexTheory.integralTopForm s.metric s.manifoldOrientation
      s.pontryaginDifferentialForm :=
  SpinSpinCCompatibility.positiveSpinorH1Dirac_index_eq_originalIntegral_pontryagin s
end OriginalIntegralIndexConsumer
