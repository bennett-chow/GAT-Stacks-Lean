import IndexTheory.Geometry.AngularForm
import IndexTheory.Geometry.UnitTangentNormalization

/-! # The finite expression of the actual Chern boundary integrand

The metric-dependent unit sphere bundles do not need a common underlying type
to compare pullbacks: the expression below uses the ambient volume tensor,
volume-curvature tensor, normalized vector, its covariant derivative, and the
fixed base derivative. These are precisely the quantities controlled by the
metric two-jet in an ambient chart.
-/

noncomputable section
open Bundle Manifold Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent

namespace IndexTheory.AngularForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The finite tensor polynomial underlying the constructed angular form.
The first coefficient includes the six alternating terms of `Φ₀`; the second
uses the three cyclic terms of `Φ₁` with the already verified curvature sign. -/
def boundaryExpression
    (vol : E [⋀^Fin 4]→L[ℝ] ℝ)
    (curv : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (u : E) (theta projection : Fin 3 → E) : ℝ :=
  (1 / (12 * Real.pi ^ 2)) * (6 * vol (Matrix.vecCons u theta)) +
    (1 / (8 * Real.pi ^ 2)) *
      (curv ![u, theta 0, projection 1, projection 2] +
       curv ![u, theta 1, projection 2, projection 0] +
       curv ![u, theta 2, projection 0, projection 1])

/-- Joint continuity of the actual finite tensor polynomial. All tensor and
vector inputs vary; no boundary-integrand convergence is assumed. -/
theorem continuous_boundaryExpression {T : Type*} [TopologicalSpace T]
    (vol : T → E [⋀^Fin 4]→L[ℝ] ℝ)
    (curv : T → ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (u : T → E) (theta projection : T → Fin 3 → E)
    (hvol : Continuous vol) (hcurv : Continuous curv) (hu : Continuous u)
    (htheta : Continuous theta) (hprojection : Continuous projection) :
    Continuous (fun t => boundaryExpression (vol t) (curv t) (u t) (theta t) (projection t)) := by
  unfold boundaryExpression
  fun_prop

variable [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)

/-- Evaluation of the actual constructed angular form is the finite tensor
expression, with no coordinate formula assumed as an input. -/
theorem four_apply_boundaryExpression
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (p : MetricUnitTangent g) (X : Fin 3 → TangentSpace SModel p) :
    four g o p X = boundaryExpression (metricVolumeFormAt g o (base p))
      (volumeCurvatureTensor g o (base p)) (vec p)
      (fun i => tautologicalCovariantDerivative g p (X i))
      (fun i => mfderiv SModel I (projection g) p (X i)) := by
  have hX : X = ![X 0, X 1, X 2] := by funext i; fin_cases i <;> rfl
  rw [hX]
  change (1 / (12 * Real.pi ^ 2)) * zeroNumerator g o p _ +
    (1 / (8 * Real.pi ^ 2)) * oneNumerator g o p _ = _
  rw [zeroNumerator_apply, oneNumerator_apply]
  rfl

variable {F G P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace P] [ChartedSpace G P]

omit [T2Space M] in
/-- The derivative of the actual normalized map projects to the derivative of
its original base map. -/
theorem projectionDifferential_normalizeAlong
    (g : SmoothRiemannianMetric I M) (q : C^∞⟮J, P; I, M⟯)
    (V : (p : P) → TangentSpace I (q p))
    (hV : ContMDiff J I.tangent ∞ (fun p => (⟨q p,V p⟩ : TangentBundle I M)))
    (hne : ∀ p, V p ≠ 0) (p : P) (X : TangentSpace J p) :
    mfderiv SModel I (projection g) (normalizeAlong g q V hV hne p)
      (mfderiv J SModel (normalizeAlong g q V hV hne) p X) =
        mfderiv J I q p X := by
  have h := mfderiv_comp_apply p
    ((projection g).contMDiff.mdifferentiable (by simp) _)
    ((normalizeAlong g q V hV hne).contMDiff.mdifferentiable (by simp) p) X
  exact h.symm

variable [IsManifold J ∞ P]

/-- Pulling back the actual angular form along any normalized nonzero field
has the finite ambient tensor expression with the fixed base derivative. -/
theorem pullback_normalizeAlong_apply_boundaryExpression
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (q : C^∞⟮J, P; I, M⟯) (V : (p : P) → TangentSpace I (q p))
    (hV : ContMDiff J I.tangent ∞ (fun p => (⟨q p,V p⟩ : TangentBundle I M)))
    (hne : ∀ p, V p ≠ 0) (p : P) (X : Fin 3 → TangentSpace J p) :
    let u := normalizeAlong g q V hV hne
    DifferentialForm.pullback u u.contMDiff (four g o) p X =
      boundaryExpression (metricVolumeFormAt g o (q p))
        (volumeCurvatureTensor g o (q p))
        ((Real.sqrt (g.inner (q p) (V p) (V p)))⁻¹ • V p)
        (fun i => tautologicalCovariantDerivative g (u p) (mfderiv J SModel u p (X i)))
        (fun i => mfderiv J I q p (X i)) := by
  dsimp only
  change four g o (normalizeAlong g q V hV hne p) _ = _
  rw [four_apply_boundaryExpression]
  simp only [base_normalizeAlong, vec_normalizeAlong]
  congr 1
  funext i
  exact projectionDifferential_normalizeAlong g q V hV hne p (X i)

end IndexTheory.AngularForm
