import RicciFlow.VolumeDichotomy.HorizontalCurvatureJets
import RicciFlow.VolumeDichotomy.PotentialNormal

/-! # The induced connection on the actual potential-orthogonal plane

The connection differentiates in every ambient tangent direction.  Its output
is projected, rather than restricting the differentiation direction to the
three-plane.  The final identity exposes the four normal-slot errors in the
first derivative of the restricted ambient curvature tensor.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Orthogonal projection onto the complement of the given unit normal. -/
def normalComplementProjection (g : SmoothRiemannianMetric I M) (x : M)
    (ν : TangentSpace I x) (V : TangentSpace I x) : TangentSpace I x :=
  V - (g.inner x V ν) • ν

/-- The induced connection of the moving distribution, with ambient derivative
argument `V`.  For the potential plane take `ν = potentialUnitNormal g f`. -/
def normalComplementCov (g : SmoothRiemannianMetric I M)
    (ν : ∀ x : M, TangentSpace I x) (Y : ∀ x : M, TangentSpace I x)
    (x : M) (V : TangentSpace I x) : TangentSpace I x :=
  normalComplementProjection g x (ν x) (metricCov g Y x V)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The constructed projection takes values in the true orthogonal complement. -/
theorem normalComplementProjection_orthogonal
    (g : SmoothRiemannianMetric I M) (x : M) (ν V : TangentSpace I x)
    (hν : g.inner x ν ν = 1) :
    g.inner x (normalComplementProjection g x ν V) ν = 0 := by
  simp [normalComplementProjection, hν]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Horizontal vectors are fixed by the projection. -/
theorem normalComplementProjection_of_horizontal
    (g : SmoothRiemannianMetric I M) (x : M) (ν V : TangentSpace I x)
    (hV : g.inner x V ν = 0) :
    normalComplementProjection g x ν V = V := by
  simp [normalComplementProjection, hV]

/-- The induced first derivative of the restricted curvature, evaluated on
four smooth slot fields. This is the tensor connection product rule with the
induced connection on each slot. -/
def inducedCurvatureDerivative (g : SmoothRiemannianMetric I M)
    (ν : ∀ x : M, TangentSpace I x)
    (X : SmoothTangentField (I := I) (M := M))
    (Y : Fin 4 → SmoothTangentField (I := I) (M := M)) (x : M) : ℝ :=
  mvfderiv (I := I) (fun y => metricRm04 g y (fun i => Y i y)) x (X x) -
    ∑ i : Fin 4, metricRm04 g x (Function.update (fun j => Y j x) i
      (normalComplementCov g ν (fun y => Y i y) x (X x)))

/-- Exact ambient-versus-induced comparison. Every error contains a genuine
normal curvature slot. No differential estimate or evolution equation is
assumed, and differentiation runs over all four ambient directions. -/
theorem inducedCurvatureDerivative_eq_ambient_add_normal_slots
    (g : SmoothRiemannianMetric I M) (ν : ∀ x : M, TangentSpace I x)
    (X : SmoothTangentField (I := I) (M := M))
    (Y : Fin 4 → SmoothTangentField (I := I) (M := M)) (x : M) :
    inducedCurvatureDerivative g ν X Y x =
      curvCovDeriv g 1 x (Fin.cons (X x) (fun i => Y i x)) +
        ∑ i : Fin 4, g.inner x (metricCov g (fun y => Y i y) x (X x)) (ν x) *
          metricRm04 g x (Function.update (fun j => Y j x) i (ν x)) := by
  classical
  unfold inducedCurvatureDerivative
  rw [curvatureEvaluation_directional_derivative]
  have h (i : Fin 4) :
      metricRm04 g x (Function.update (fun j => Y j x) i
        (normalComplementCov g ν (fun y => Y i y) x (X x))) =
      metricRm04 g x (Function.update (fun j => Y j x) i
        (metricCov g (fun y => Y i y) x (X x))) -
        g.inner x (metricCov g (fun y => Y i y) x (X x)) (ν x) *
          metricRm04 g x (Function.update (fun j => Y j x) i (ν x)) := by
    unfold normalComplementCov normalComplementProjection
    exact ((metricRm04 g x).toMultilinearMap.map_update_sub _ _ _ _).trans
      (by rw [(metricRm04 g x).toMultilinearMap.map_update_smul]; rfl)
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  ring

omit [T2Space M] in
/-- Differentiating genuine local horizontality expresses the second fundamental
form using the derivative of the normal; no derivative of the slot field
remains on the right. -/
theorem horizontal_connection_normal_component
    (g : SmoothRiemannianMetric I M)
    (ν Y : SmoothTangentField (I := I) (M := M)) (x : M)
    (V : TangentSpace I x)
    (hY : (fun y => g.inner y (Y y) (ν y)) =ᶠ[nhds x] fun _ => 0) :
    g.inner x (metricCov g (fun y => Y y) x V) (ν x) =
      -g.inner x (Y x) (metricCov g (fun y => ν y) x V) := by
  have hc := IsMetricCompatible.mvfderiv_inner
    (leviCivitaConnectionOfMetric_isMetricCompatible g) V
    (Y.contMDiff.mdifferentiableAt (by simp))
    (ν.contMDiff.mdifferentiableAt (by simp))
  have hz : mvfderiv I (fun y => g.inner y (Y y) (ν y)) x V = 0 := by
    rw [DifferentialGeometry.PDE.RicciFlow.mvfderiv_eventuallyEq_congr V hY,
      mvfderiv_const]
    rfl
  rw [hz] at hc
  change 0 = g.inner x (metricCov g (fun y => Y y) x V) (ν x) +
    g.inner x (Y x) (metricCov g (fun y => ν y) x V) at hc
  linarith

/-- Exact first-order comparison on the moving horizontal plane. Its error
contains a derivative of the actual normal and a normal curvature slot in
each summand. In particular it is quadratic in the two small quantities. -/
theorem inducedCurvatureDerivative_horizontal_eq
    (g : SmoothRiemannianMetric I M)
    (ν X : SmoothTangentField (I := I) (M := M))
    (Y : Fin 4 → SmoothTangentField (I := I) (M := M)) (x : M)
    (hY : ∀ i, (fun y => g.inner y (Y i y) (ν y)) =ᶠ[nhds x] fun _ => 0) :
    inducedCurvatureDerivative g (fun y => ν y) X Y x =
      curvCovDeriv g 1 x (Fin.cons (X x) (fun i => Y i x)) -
        ∑ i : Fin 4, g.inner x (Y i x) (metricCov g (fun y => ν y) x (X x)) *
          metricRm04 g x (Function.update (fun j => Y j x) i (ν x)) := by
  rw [inducedCurvatureDerivative_eq_ambient_add_normal_slots]
  simp_rw [horizontal_connection_normal_component g ν _ x (X x) (hY _), neg_mul,
    Finset.sum_neg_distrib]
  ring

/-- Quantitative comparison with separate geometric inputs for radial curvature
and normal variation. The constant is exactly the number of curvature slots. -/
theorem inducedCurvatureDerivative_horizontal_error_bound
    (g : SmoothRiemannianMetric I M)
    (ν X : SmoothTangentField (I := I) (M := M))
    (Y : Fin 4 → SmoothTangentField (I := I) (M := M)) (x : M)
    (hY : ∀ i, (fun y => g.inner y (Y i y) (ν y)) =ᶠ[nhds x] fun _ => 0)
    {A B : ℝ} (hA : 0 ≤ A)
    (hD : ∀ i, |g.inner x (Y i x) (metricCov g (fun y => ν y) x (X x))| ≤ A)
    (hR : ∀ i, |metricRm04 g x (Function.update (fun j => Y j x) i (ν x))| ≤ B) :
    |inducedCurvatureDerivative g (fun y => ν y) X Y x -
      curvCovDeriv g 1 x (Fin.cons (X x) (fun i => Y i x))| ≤ 4*A*B := by
  rw [inducedCurvatureDerivative_horizontal_eq g ν X Y x hY]
  rw [sub_sub_cancel_left, abs_neg]
  calc
    _ ≤ ∑ i : Fin 4, |g.inner x (Y i x) (metricCov g (fun y => ν y) x (X x)) *
        metricRm04 g x (Function.update (fun j => Y j x) i (ν x))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4, A*B := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hD i) (hR i) (abs_nonneg _) hA
    _ = 4*A*B := by simp; ring

end RicciFlow.VolumeDichotomy
