import RicciFlow.Geometry.Connection.TangentFrameCurvature

/-! # Intrinsic curvature of a scalar complex connection form -/
noncomputable section
open Bundle Filter Set Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- The curvature in a scalar complex frame is the exterior derivative of its
scalar coefficient. Base directions and all differentials are real. -/
theorem riemannOp_frame_scalar (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [MemTrivializationAtlas e]
    (a : ∀ y, TangentSpace I y →L[ℝ] ℂ)
    (ha : ∀ y ∈ e.baseSet, ∀ U v, cov.connectionForm e y U v = a y U • v)
    {X Y : ∀ y, TangentSpace I y} {x : M} (hx : x ∈ e.baseSet)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (haX : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => a y (X y)) x)
    (haY : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => a y (Y y)) x) (v : F) :
    e.continuousLinearMapAt ℝ x
        (riemannOp cov x (X x) (Y x) (e.symmL ℝ x v)) =
      (mvfderiv I (fun y => a y (Y y)) x (X x) -
        mvfderiv I (fun y => a y (X y)) x (Y x) -
        a x (VectorField.mlieBracket I X Y x)) • v := by
  have hD (W : ∀ y, TangentSpace I y)
      (hW : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => a y (W y)) x)
      (U : TangentSpace I x) :
      mvfderiv I (fun y => cov.connectionForm e y (W y) v) x U =
        (mvfderiv I (fun y => a y (W y)) x U) • v := by
    let L := (ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ
    have heq : (fun y => cov.connectionForm e y (W y) v) =ᶠ[𝓝 x]
        (fun y => L (a y (W y))) := by
      filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
      exact ha y hy (W y) v
    have hc : mvfderiv I (fun y => cov.connectionForm e y (W y) v) x =
        mvfderiv I (fun y => L (a y (W y))) x := by
      unfold mvfderiv
      rw [heq.mfderiv_eq]
      rfl
    rw [hc]
    have hd := mfderiv_comp x L.mdifferentiableAt hW
    rw [ContinuousLinearMap.mfderiv_eq] at hd
    change mfderiv I 𝓘(ℝ, F) (fun y => L (a y (W y))) x U =
      L (mfderiv I 𝓘(ℝ, ℂ) (fun y => a y (W y)) x U)
    exact congrArg (fun D => D U) hd
  rw [riemannOp_frame cov e hx hX hY v, hD Y haY, hD X haX]
  simp only [ha x hx, smul_smul, sub_smul]
  rw [mul_comm (a x (X x)) (a x (Y x))]
  abel

end RicciFlow.Geometry.Connection
