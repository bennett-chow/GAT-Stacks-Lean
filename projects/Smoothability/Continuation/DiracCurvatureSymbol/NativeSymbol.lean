import Continuation.DiracNativeCurvature.ParallelCurvature
import Smoothability.Topology.TangentSpinorCurvatureEndomorphism
import Smoothability.Topology.TangentSpinConnectionComplex
import Continuation.SpinCCompatibility.Donor.ComplexSmoothSections
import Smoothability.Topology.TangentSpinConnectionClifford
import Smoothability.Topology.TangentSymbolSmooth

/-! Original curvature compatibility with the actual tangent Clifford action. -/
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

private local instance spinorComplexSMul (x : M) : ContinuousSMul ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℂ S)
private local instance spinorComplexBundle : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle

private local instance smoothTangentConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.tangentMetricConnection ∞ :=
  s.tangentMetricConnection_contMDiff

/-- Curvature of the original spin connection acts on the original Clifford symbol
by the curvature of the original tangent metric connection. -/
theorem spinConnection_curvatureTensor_tangentSymbol (x : M)
    (u v w : TangentSpace I x) (z : s.spinorCore.Fiber x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.spinConnection.curvatureTensor x u v (s.tangentSymbolFiber x w z) =
      s.tangentSymbolFiber x (s.tangentMetricConnection.curvatureTensor x u v w) z +
        s.tangentSymbolFiber x w (s.spinConnection.curvatureTensor x u v z) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  dsimp only
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I F u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I F v
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I F w
  obtain ⟨ψ, hψ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I S z
  have hsmooth (Z : ∀ y, TangentSpace I y) (ψ : ∀ y, s.spinorCore.Fiber y)
      (hZ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
        (fun y => (⟨y, Z y⟩ : Bundle.TotalSpace F (TangentSpace I : M → Type))))
      (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) :
      ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => TotalSpace.mk' S y (s.tangentSymbolFiber y (Z y) (ψ y))) :=
    s.contMDiff_tangentSymbol_apply (fun y => y) Z ψ hZ hψ
  have hpar (Z : ∀ y, TangentSpace I y) (ψ : ∀ y, s.spinorCore.Fiber y)
      (hZ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
        (fun y => (⟨y, Z y⟩ : Bundle.TotalSpace F (TangentSpace I : M → Type))))
      (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
      (y : M) (a : TangentSpace I y) :
      s.spinConnection (fun y => s.tangentSymbolFiber y (Z y) (ψ y)) y a =
        s.tangentSymbolFiber y (s.tangentMetricConnection Z y a) (ψ y) +
          s.tangentSymbolFiber y (Z y) (s.spinConnection ψ y a) :=
    s.spinConnection_tangentSymbol y Z ψ
      ((hZ y).mdifferentiableAt (by simp)) ((hψ y).mdifferentiableAt (by simp)) a
  have hTZ (A : ∀ y, TangentSpace I y)
      (hA : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
        (fun y => (⟨y, A y⟩ : Bundle.TotalSpace F (TangentSpace I : M → Type)))) :=
    s.tangentMetricConnection.contMDiff_apply hA hZ
  have hSψ (A : ∀ y, TangentSpace I y)
      (hA : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
        (fun y => (⟨y, A y⟩ : Bundle.TotalSpace F (TangentSpace I : M → Type)))) :=
    s.spinConnection.contMDiff_apply hA hψ
  have hinner (A : ∀ y, TangentSpace I y) :
      (fun y => s.spinConnection (fun q => s.tangentSymbolFiber q (Z q) (ψ q)) y (A y)) =
      (fun y => s.tangentSymbolFiber y (s.tangentMetricConnection Z y (A y)) (ψ y)) +
        fun y => s.tangentSymbolFiber y (Z y) (s.spinConnection ψ y (A y)) :=
    funext fun y => hpar Z ψ hZ hψ y (A y)
  rw [CovariantDerivative.curvatureTensor_apply s.spinConnection x hX hY (hsmooth Z ψ hZ hψ),
    CovariantDerivative.curvatureTensor_apply s.tangentMetricConnection x hX hY hZ,
    CovariantDerivative.curvatureTensor_apply s.spinConnection x hX hY hψ,
    CovariantDerivative.curvatureOperator_apply, CovariantDerivative.curvatureOperator_apply,
    CovariantDerivative.curvatureOperator_apply, hinner Y, hinner X]
  rw [s.spinConnection.isCovariantDerivativeOnUniv.add
      (((hsmooth _ _ (hTZ Y hY) hψ) x).mdifferentiableAt (by simp))
      (((hsmooth _ _ hZ (hSψ Y hY)) x).mdifferentiableAt (by simp)),
    s.spinConnection.isCovariantDerivativeOnUniv.add
      (((hsmooth _ _ (hTZ X hX) hψ) x).mdifferentiableAt (by simp))
      (((hsmooth _ _ hZ (hSψ X hX)) x).mdifferentiableAt (by simp))]
  simp only [add_apply]
  rw [hpar _ _ (hTZ Y hY) hψ, hpar _ _ hZ (hSψ Y hY),
    hpar _ _ (hTZ X hX) hψ, hpar _ _ hZ (hSψ X hX), hpar Z ψ hZ hψ]
  simp only [map_sub, LinearMap.sub_apply]
  abel

end Smoothability.TangentSpinLift
