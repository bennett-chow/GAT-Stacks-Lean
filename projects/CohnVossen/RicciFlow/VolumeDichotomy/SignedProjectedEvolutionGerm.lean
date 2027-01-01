import RicciFlow.VolumeDichotomy.SignedNormalFrame

/-! # Germ invariance of the induced projected tensor operator

A globally smooth representative of the normal and the actual potential
normal define identical induced first and second operators near the center. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- Normal derivatives coincide for any raw field with the same smooth germ. -/
theorem projectedEvolution_normal_cov_eq_smooth_germ
    (g : SmoothRiemannianMetric I M) (x : M)
    (ν : SmoothTangentField (I := I) (M := M)) (V : ∀ y : M, TangentSpace I y)
    (hv : (fun y => ν y) =ᶠ[nhds x] V) :
    metricCov g (fun y => ν y) x = metricCov g V x := by
  have he : (T% (fun z => ν z)) =ᶠ[nhds x] (T% V) := by
    filter_upwards [hv] with z hz
    simp only [hz]
  exact (metricCov g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ν.mdifferentiableAt (ν.mdifferentiableAt.congr_of_eventuallyEq he.symm) univ_mem hv

omit [I.Boundaryless] [T2Space M] in
/-- First induced tensor jets depend only on the germ of the true normal. -/
theorem inducedTensorJet_eq_smooth_normal_germ {s : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (ν : SmoothTangentField (I := I) (M := M)) (V : ∀ y : M, TangentSpace I y)
    (hv : (fun y => ν y) =ᶠ[nhds x] V)
    (A : Tensor0SField (I := I) (M := M) ∞ s)
    (Z : TangentSpace I x) (U : Fin s → TangentSpace I x) :
    inducedTensorJet g (fun y => ν y) A x Z U = inducedTensorJet g V A x Z U := by
  simp only [inducedTensorJet,projectedEvolution_normal_cov_eq_smooth_germ g x ν V hv,
    hv.self_of_nhds]

omit [I.Boundaryless] [T2Space M] in
/-- The actual induced drift Laplacian is unchanged by replacing a smooth
normal representative with its raw germ, including its second derivatives. -/
theorem inducedTensorDriftLaplacian_eq_smooth_normal_germ {s : ℕ}
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (ν : SmoothTangentField (I := I) (M := M)) (V : ∀ y : M, TangentSpace I y)
    (hv : (fun y => ν y) =ᶠ[nhds x] V)
    (A : Tensor0SField (I := I) (M := M) ∞ s)
    (e : Fin 4 → SmoothTangentField (I := I) (M := M))
    (U : Fin s → SmoothTangentField (I := I) (M := M)) :
    inducedTensorDriftLaplacian g f (fun y => ν y) A e U x =
      inducedTensorDriftLaplacian g f V A e U x := by
  have hJ := inducedTensorJet_eq_smooth_normal_germ g x ν V hv A
  have hP (Y : ∀ y : M, TangentSpace I y) (Z : TangentSpace I x) :
      normalComplementCov g (fun y => ν y) Y x Z = normalComplementCov g V Y x Z := by
    simp only [normalComplementCov,normalComplementProjection,hv.self_of_nhds]
  have hd (a : Fin 4) :
      mvfderiv I (fun y => inducedTensorJet g (fun z => ν z) A y (e a y) (fun i => U i y))
        x (e a x) =
      mvfderiv I (fun y => inducedTensorJet g V A y (e a y) (fun i => U i y)) x (e a x) := by
    apply DifferentialGeometry.PDE.RicciFlow.mvfderiv_eventuallyEq_congr
    filter_upwards [hv.eventuallyEq_nhds] with y hy
    exact inducedTensorJet_eq_smooth_normal_germ g y ν V hy A _ _
  unfold inducedTensorDriftLaplacian
  simp_rw [hd,hP,hJ]

/-- Every geometric error term also depends only on the smooth normal germ. -/
theorem inducedTensorDriftError_eq_smooth_normal_germ {s : ℕ}
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (ν : SmoothTangentField (I := I) (M := M)) (V : ∀ y : M, TangentSpace I y)
    (hv : (fun y => ν y) =ᶠ[nhds x] V)
    (A : Tensor0SField (I := I) (M := M) ∞ s)
    (e : Fin 4 → SmoothTangentField (I := I) (M := M))
    (U : Fin s → TangentSpace I x) :
    inducedTensorDriftError g f (fun y => ν y) A e x U =
      inducedTensorDriftError g f V A e x U := by
  simp only [inducedTensorDriftError,normalDriftInFrame_eq_smooth_germ g f e x ν V hv,
    projectedEvolution_normal_cov_eq_smooth_germ g x ν V hv,hv.self_of_nhds]

end RicciFlow.VolumeDichotomy
