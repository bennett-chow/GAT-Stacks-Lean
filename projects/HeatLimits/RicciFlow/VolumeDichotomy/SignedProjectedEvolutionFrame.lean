import RicciFlow.VolumeDichotomy.SignedProjectedEvolutionBounds
import RicciFlow.VolumeDichotomy.RankOneLimit
import RicciFlow.VolumeDichotomy.SignedSynchronousDriftTrace
import RicciFlow.VolumeDichotomy.SignedProjectedEvolutionGerm

/-! The induced tensor operator on genuine smooth horizontal representatives of
any prescribed adapted frame.  The normal in the operator is the actual unit
potential normal, including its true ambient first and second derivatives. -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The same commutator bound for all four-slot evaluations in any prescribed
potential-horizontal orthonormal frame. The needed smooth local test fields
are supplied by `exists_potentialSynchronousFrameAt`, rather than presumed to
be the derivatives of the pointwise principal frame. -/
theorem potentialFrame_inducedTensorDriftLaplacian_sub_ambient_abs_le [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (hregular : 0 < normGradSqFun g f x) (hdim : Module.finrank ℝ E = 4)
    {b : Fin 3 → TangentSpace I x} (F : PotentialSynchronousFrameAt g f x b)
    (A : Tensor0SField (I := I) (M := M) ∞ 4)
    (e : Fin 4 → SmoothTangentField (I := I) (M := M))
    (he : ∀ a c, g.inner x (e a x) (e c x) = if a = c then 1 else 0)
    (slots : Fin 4 → Fin 3)
    {L D K J : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hLap : tangentMetricNorm g x (normalDriftInFrame g f (potentialUnitNormal g f) e x) ≤ L)
    (hNormal : ∀ a, tangentMetricNorm g x (metricCov g (potentialUnitNormal g f) x (e a x)) ≤ D)
    (hA : Real.sqrt (normSq0S g x 4 (A x)) ≤ K)
    (hDA : Real.sqrt (normSq0S g x 5 (totalNabla0SFun 4 (metricCov g) A x)) ≤ J) :
    |inducedTensorDriftLaplacian g f (potentialUnitNormal g f) A e
      (fun i => F.horizontal (slots i)) x -
      weightedRoughLaplacian0S g f A x (fun i => b (slots i))| ≤
      4*L*K+32*D*J+64*D^2*K := by
  have hunit : (fun y => g.inner y (potentialUnitNormal g f y)
      (potentialUnitNormal g f y)) =ᶠ[nhds x] fun _ => 1 := by
    have hpos := (normGradSqFun_continuous g f.contMDiff).continuousAt.eventually
      (isOpen_Ioi.mem_nhds hregular)
    filter_upwards [hpos] with y hy
    exact potentialUnitNormal_unit g f y hy
  have hU (i : Fin 4) :
      g.inner x (F.horizontal (slots i) x) (F.horizontal (slots i) x) = 1 := by
    simpa using F.orthonormal_germ.self_of_nhds.2.2 (slots i) (slots i)
  have heq := inducedTensorDriftLaplacian_eq_ambient_add_error_synchronous
    g f F.normal A e (fun i => F.horizontal (slots i)) x hdim he
    (F.orthonormal_germ.mono fun y hy => hy.1)
    (fun a i => F.synchronous (e a x) (slots i))
  rw [inducedTensorDriftLaplacian_eq_smooth_normal_germ g f x F.normal
    (potentialUnitNormal g f) F.normal_germ A e (fun i => F.horizontal (slots i)),
    inducedTensorDriftError_eq_smooth_normal_germ g f x F.normal
      (potentialUnitNormal g f) F.normal_germ A e (fun i => F.horizontal (slots i) x)] at heq
  have h : |inducedTensorDriftLaplacian g f (potentialUnitNormal g f) A e
      (fun i => F.horizontal (slots i)) x - weightedRoughLaplacian0S g f A x
        (fun i => F.horizontal (slots i) x)| ≤ 4*L*K+32*D*J+64*D^2*K := by
    rw [heq,add_sub_cancel_left]
    exact inducedTensorDriftError_abs_le_norms g f (potentialUnitNormal g f) A e x
      (fun i => F.horizontal (slots i) x) hunit.self_of_nhds hU
      (fun a => by simpa using he a a) hL hD hLap hNormal hA hDA
  simpa only [F.horizontal_center] using h

end RicciFlow.VolumeDichotomy
