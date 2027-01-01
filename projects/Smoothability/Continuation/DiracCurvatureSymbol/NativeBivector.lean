import Continuation.DiracCurvatureSymbol.NativeSymbol
import Continuation.DiracCurvatureSymbol.NativeQuaternionic
import Continuation.DiracCurvatureSymbol.NativeHermitian
import Continuation.DiracCurvatureSymbol.NativeTangent
import Continuation.DiracCurvatureSymbol.NativeTensor
import Continuation.DiracSpinBivector.All
import Continuation.DiracComplexCurvature.OriginalComplex
import Continuation.DiracNativeCurvature.ParallelCurvature
import Smoothability.Topology.TangentSpinorCurvatureEndomorphism
import Smoothability.Topology.TangentSpinConnectionComplex
import Continuation.SpinCCompatibility.Donor.ComplexSmoothSections

/-! The exact tangent-curvature bivector formula for original spin connection curvature. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff Matrix
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)
private local instance spinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance spinorSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance spinorFinite (x : M) : FiniteDimensional ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℝ S)
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
private local instance smoothConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
  s.spinConnection_contMDiff
private local instance smoothTangentConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.tangentMetricConnection ∞ :=
  s.tangentMetricConnection_contMDiff

private local instance spinorComplexSMul (x : M) : ContinuousSMul ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℂ S)
private local instance spinorComplexBundle : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle

open PositiveCliffordQuaternionic
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothnessThree
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "SpinFour" => spinGroup (TauCeti.realCliffordForm 4 0)
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℂ

/-- The original spin curvature is the quarter-weighted bivector action of the original
Levi-Civita curvature in the original principal identity frame. -/
theorem toMatrix_complexSpinConnectionCurvature (x : M) (u v : TangentSpace I x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let e := (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame
    let A := LinearMap.toMatrix' (e.symm.toLinearMap.comp
      ((s.tangentMetricConnection.curvatureTensor x u v).comp e.toLinearMap))
    LinearMap.toMatrix' (s.complexSpinConnectionCurvature x u v).toLinearMap =
      (1 / 4 : ℂ) • (∑ i : Fin 4, ∑ j : Fin 4, (A i j : ℂ) •
        (symbol (Pi.single i 1) * symbol (Pi.single j 1))) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let e := (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame
  let A := LinearMap.toMatrix' (e.symm.toLinearMap.comp
    ((s.tangentMetricConnection.curvatureTensor x u v).comp e.toLinearMap))
  let Aso : LieAlgebra.Orthogonal.so (Fin 4) ℝ := ⟨A,
    (LieAlgebra.Orthogonal.mem_so (Fin 4) ℝ A).mpr
      (s.tangentMetricConnection_curvatureMatrix_transpose x u v e)⟩
  let B := LinearMap.toMatrix' (s.complexSpinConnectionCurvature x u v).toLinearMap
  let D := spinLinearRepresentationDifferential (spinConnectionTangentLift Aso)
  let Dm := LinearMap.toMatrix' D.toLinearMap
  have hB (ψ : S) : B *ᵥ ψ = s.spinConnection.curvatureTensor x u v ψ := by
    change LinearMap.toMatrix'
      (show S →ₗ[ℂ] S from (s.complexSpinConnectionCurvature x u v).toLinearMap) *ᵥ ψ = _
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hA (w : Fin 4 → ℝ) : A *ᵥ w =
      e.symm (s.tangentMetricConnection.curvatureTensor x u v (e w)) := by
    simp only [A, LinearMap.toMatrix'_mulVec]
    rfl
  have hact (w : Fin 4 → ℝ) (ψ : S) :
      s.tangentSymbolFiber x (e w) ψ = symbol w *ᵥ ψ := by
    change symbol (e.symm (e w)) *ᵥ ψ = _
    rw [e.symm_apply_apply]
  have hBC (w : Fin 4 → ℝ) : B * symbol w - symbol w * B = symbol (A *ᵥ w) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro ψ
    simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hB]
    have hr : s.tangentSymbolFiber x
        (s.tangentMetricConnection.curvatureTensor x u v (e w)) ψ =
        symbol (A *ᵥ w) *ᵥ ψ := by
      change symbol (e.symm (s.tangentMetricConnection.curvatureTensor x u v (e w))) *ᵥ ψ = _
      rw [hA]
    apply sub_eq_iff_eq_add.mpr
    exact (congrArg (s.spinConnection.curvatureTensor x u v) (hact w ψ).symm).trans
      ((s.spinConnection_curvatureTensor_tangentSymbol x u v (e w) ψ).trans
        (congrArg₂ (fun a b : s.spinorCore.Fiber x => a + b) hr
          (hact w (s.spinConnection.curvatureTensor x u v ψ))))
  have hDC (w : Fin 4 → ℝ) : Dm * symbol w - symbol w * Dm = symbol (A *ᵥ w) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro ψ
    simpa only [Dm, D, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      LinearMap.toMatrix'_mulVec] using!
      spinLinearRepresentationDifferential_symbol Aso w ψ
  have hBQ (ψ : S) : B *ᵥ quaternionic ψ = quaternionic (B *ᵥ ψ) := by
    simp only [hB]
    exact s.spinConnection_curvatureTensor_quaternionic x u v ψ
  have hDQ (ψ : S) : Dm *ᵥ quaternionic ψ = quaternionic (Dm *ᵥ ψ) := by
    simpa only [Dm, D, LinearMap.toMatrix'_mulVec] using!
      spinLinearRepresentationDifferential_quaternionic (spinConnectionTangentLift Aso) ψ
  have hBH (ψ φ : S) :
      spinorHermitian (B *ᵥ ψ) φ + spinorHermitian ψ (B *ᵥ φ) = 0 := by
    simp only [hB]
    exact s.spinConnection_curvatureTensor_hermitian x u v ψ φ
  have hDH (ψ φ : S) :
      spinorHermitian (Dm *ᵥ ψ) φ + spinorHermitian ψ (Dm *ᵥ φ) = 0 := by
    simpa only [Dm, D, LinearMap.toMatrix'_mulVec] using!
      spinLinearRepresentationDifferential_hermitian (spinConnectionTangentLift Aso) ψ φ
  have heq : B = Dm := by
    apply sub_eq_zero.mp
    apply eq_zero_of_commutes_symbol_of_quaternionic_of_skewHermitian (B - Dm)
    · intro w
      rw [sub_mul, mul_sub, sub_eq_iff_eq_add.mp (hBC w),
        sub_eq_iff_eq_add.mp (hDC w)]
      abel
    · intro ψ
      simp only [Matrix.sub_mulVec, map_sub, hBQ, hDQ]
    · intro ψ φ
      simp only [Matrix.sub_mulVec, map_sub, LinearMap.sub_apply]
      linear_combination hBH ψ φ - hDH ψ φ
  exact heq.trans (toMatrix_spinLinearRepresentationDifferential Aso)

end Smoothability.TangentSpinLift
