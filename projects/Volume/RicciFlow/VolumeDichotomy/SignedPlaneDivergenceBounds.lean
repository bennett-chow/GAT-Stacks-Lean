import RicciFlow.VolumeDichotomy.SignedPlaneDivergence
import RicciFlow.VolumeDichotomy.SignedProjectedEvolution

/-! # Bounds for the actual induced horizontal curvature first jet

The derivative on the left is defined by the projected-connection product
rule, not supplied as a bound. Differential Bianchi cancels its ambient
principal part. The remaining terms involve the derivative of the normal.
-/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- Every actual unit four-slot component is bounded by the full curvature norm. -/
theorem metricRm04_unit_component_abs_le
    (g : SmoothRiemannianMetric I M) (x : M)
    (Y : Fin 4 → TangentSpace I x) (hY : ∀ i, g.inner x (Y i) (Y i) = 1) :
    |metricRm04 g x Y| ≤ Real.sqrt (normSq0S g x 4 (metricRm04 g x)) := by
  have hh := abs_apply_le_norm0S g x 4 (metricRm04 g x) Y
  simpa only [hY, Real.sqrt_one, Finset.prod_const_one, mul_one] using hh

/-- The normal-slot error in the actual induced curvature derivative is
controlled by four times curvature norm times normal-derivative norm. -/
theorem inducedCurvatureDerivative_horizontal_error_le
    (g : SmoothRiemannianMetric I M)
    (ν X : SmoothTangentField (I := I) (M := M))
    (Y : Fin 4 → SmoothTangentField (I := I) (M := M)) (x : M)
    (hY : ∀ i, (fun y => g.inner y (Y i y) (ν y)) =ᶠ[nhds x] fun _ => 0)
    (hunit : ∀ i, g.inner x (Y i x) (Y i x) = 1)
    (hν : g.inner x (ν x) (ν x) = 1) :
    |inducedCurvatureDerivative g (fun y => ν y) X Y x -
      curvCovDeriv g 1 x (Fin.cons (X x) (fun i => Y i x))| ≤
      4 * Real.sqrt (g.inner x (metricCov g (fun y => ν y) x (X x))
        (metricCov g (fun y => ν y) x (X x))) *
      Real.sqrt (normSq0S g x 4 (metricRm04 g x)) := by
  rw [inducedCurvatureDerivative_horizontal_eq g ν X Y x hY]
  have hc (i : Fin 4) :
      |g.inner x (Y i x) (metricCov g (fun y => ν y) x (X x))| ≤
      Real.sqrt (g.inner x (metricCov g (fun y => ν y) x (X x))
        (metricCov g (fun y => ν y) x (X x))) := by
    have hh := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
      g x (Y i x) (metricCov g (fun y => ν y) x (X x))
    simpa only [hunit i, Real.sqrt_one, one_mul] using hh
  have hr (i : Fin 4) :
      |metricRm04 g x (Function.update (fun j => Y j x) i (ν x))| ≤
        Real.sqrt (normSq0S g x 4 (metricRm04 g x)) := by
    apply metricRm04_unit_component_abs_le
    intro j
    by_cases hj : j = i
    · subst j; simpa using hν
    · simpa [Function.update_of_ne hj] using hunit j
  have hb := finite_normal_slot_error_bound
    (fun i => g.inner x (Y i x) (metricCov g (fun y => ν y) x (X x)))
    (fun i => metricRm04 g x (Function.update (fun j => Y j x) i (ν x)))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hc hr
  simpa only [sub_sub_cancel_left, abs_neg, Nat.cast_ofNat] using hb

/-- Cyclic Hodge slots formed from a genuine smooth horizontal frame. -/
def horizontalHodgeSmoothSlots
    (B : Fin 3 → SmoothTangentField (I := I) (M := M)) (i j : Fin 3) :
    Fin 4 → SmoothTangentField (I := I) (M := M) :=
  ![B (horizontalHodgePair i).1, B (horizontalHodgePair i).2,
    B (horizontalHodgePair j).2, B (horizontalHodgePair j).1]

/-- The cyclic contraction of the actual induced curvature first jet.
For an orthonormal horizontal frame this is the projected-connection divergence
component of the horizontal Hodge curvature. -/
def inducedHodgeDivergenceComponent
    (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M))
    (B : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M) (j : Fin 3) : ℝ :=
  ∑ i : Fin 3, inducedCurvatureDerivative g (fun y => ν y) (B i)
    (horizontalHodgeSmoothSlots B i j) x

/-- Differential Bianchi and the actual connection product rule give the
quantitative horizontal divergence bound, with no radial derivative estimate. -/
theorem inducedHodgeDivergenceComponent_abs_le
    (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M))
    (B : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    (hB : ∀ i, (fun y => g.inner y (B i y) (ν y)) =ᶠ[nhds x] fun _ => 0)
    (hunit : ∀ i, g.inner x (B i x) (B i x) = 1)
    (hν : g.inner x (ν x) (ν x) = 1) {A : ℝ}
    (hD : ∀ i, Real.sqrt (g.inner x (metricCov g (fun y => ν y) x (B i x))
      (metricCov g (fun y => ν y) x (B i x))) ≤ A) (j : Fin 3) :
    |inducedHodgeDivergenceComponent g ν B x j| ≤
      12 * A * Real.sqrt (normSq0S g x 4 (metricRm04 g x)) := by
  let P : Fin 3 → ℝ := fun i => horizontalHodgePrincipalJet g x (fun k => B k x) (B i x) i j
  have hP : ∑ i : Fin 3, P i = 0 :=
    horizontalHodgePrincipalJet_divergence_zero g x (fun k => B k x) j
  have herr (i : Fin 3) :
      |inducedCurvatureDerivative g (fun y => ν y) (B i)
        (horizontalHodgeSmoothSlots B i j) x - P i| ≤
        4 * A * Real.sqrt (normSq0S g x 4 (metricRm04 g x)) := by
    have hslots (k : Fin 4) :
        (fun y => g.inner y (horizontalHodgeSmoothSlots B i j k y) (ν y)) =ᶠ[nhds x]
          fun _ => 0 := by
      fin_cases k <;> exact hB _
    have hslotsUnit (k : Fin 4) :
        g.inner x (horizontalHodgeSmoothSlots B i j k x)
          (horizontalHodgeSmoothSlots B i j k x) = 1 := by
      fin_cases k <;> exact hunit _
    have hh := inducedCurvatureDerivative_horizontal_error_le g ν (B i)
      (horizontalHodgeSmoothSlots B i j) x hslots hslotsUnit hν
    have heq : curvCovDeriv g 1 x
        (Fin.cons (B i x) (fun k => horizontalHodgeSmoothSlots B i j k x)) = P i := by
      change metricNabla0S g (metricRm04 g) x _ =
        metricNabla0S g (metricRm04 g) x _
      congr 1
      funext k
      fin_cases k <;> rfl
    rw [heq] at hh
    exact hh.trans (by gcongr; exact hD i)
  unfold inducedHodgeDivergenceComponent
  calc
    _ = |∑ i : Fin 3, (inducedCurvatureDerivative g (fun y => ν y) (B i)
        (horizontalHodgeSmoothSlots B i j) x - P i)| := by rw [Finset.sum_sub_distrib,hP,sub_zero]
    _ ≤ ∑ i : Fin 3, |inducedCurvatureDerivative g (fun y => ν y) (B i)
        (horizontalHodgeSmoothSlots B i j) x - P i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, 4*A*Real.sqrt (normSq0S g x 4 (metricRm04 g x)) :=
      Finset.sum_le_sum (fun i _ => herr i)
    _ = _ := by simp; ring

end RicciFlow.VolumeDichotomy
