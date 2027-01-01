import IndexTheory.Geometry.AngularBoundaryCoordinates4
import IndexTheory.Geometry.AngularRadialFirstJet

/-! # The constructed radial angular form in fixed coordinates -/
noncomputable section
open Bundle Manifold Module
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
namespace IndexTheory.AngularForm
attribute [local instance] Classical.propDecidable
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := ℝ)

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] ℝ)

private local instance : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)

private local instance : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)

private def connectionCoordinateContraction
    (Γ : Fin (finrank ℝ E) → Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ)
    (v w : E) : E :=
  ∑ k, (∑ i, ∑ j, Γ i j k * chartCoord i v * chartCoord j w) • chartModelBasis E k

/-- The radial boundary coefficient from metric coefficients, their first
jet, connection coefficients, and covariant curvature coefficients. -/
def radialBoundaryCoordinateExpression (b : Basis (Fin 4) ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (dB : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : Fin (finrank ℝ E) → Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ)
    (R : (Fin 4 → Fin 4) → ℝ) (x : E) (P : Fin 3 → E) : ℝ :=
  let u := (Real.sqrt (B x x))⁻¹ • x
  boundaryCoordinateExpression b (Matrix.of (fun i j => B (b i) (b j))) R u
    (fun i => metricNormalizeFirstDerivative B dB x (ContinuousLinearMap.id ℝ E) (P i) +
      connectionCoordinateContraction Γ (P i) u) P

/-- Joint continuity is proved from the explicit normalization, finite
connection contraction, inverse Gram matrix, and tensor contraction. -/
theorem continuous_radialBoundaryCoordinateExpression {T : Type*} [TopologicalSpace T]
    (b : Basis (Fin 4) ℝ E) (B : T → E →L[ℝ] E →L[ℝ] ℝ)
    (dB : T → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : T → Fin (finrank ℝ E) → Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ)
    (R : T → (Fin 4 → Fin 4) → ℝ) (x : T → E) (P : T → Fin 3 → E)
    (hB : Continuous B) (hdB : Continuous dB) (hΓ : Continuous Γ)
    (hR : Continuous R) (hx : Continuous x) (hP : Continuous P)
    (hpos : ∀ t, 0 < B t (x t) (x t))
    (hdet : ∀ t, (Matrix.of (fun i j => B t (b i) (b j))).det ≠ 0) :
    Continuous (fun t => radialBoundaryCoordinateExpression b (B t) (dB t) (Γ t)
      (R t) (x t) (P t)) := by
  have hu := continuous_metricNormalize B x hB hx hpos
  have hn := continuous_metricNormalizeFirstDerivative B dB x
    (fun _ => ContinuousLinearMap.id ℝ E) hB hdB hx continuous_const hpos
  have hc (i : Fin 3) : Continuous (fun t => connectionCoordinateContraction (Γ t)
      (P t i) ((Real.sqrt (B t (x t) (x t)))⁻¹ • x t)) := by
    have hv (i j) : Continuous (fun t => chartCoord j (P t i)) :=
      (continuous_apply j).comp ((chartModelBasis E).continuous_coe_repr.comp
        ((continuous_apply i).comp hP))
    have hw (j) : Continuous (fun t => chartCoord j ((Real.sqrt (B t (x t) (x t)))⁻¹ • x t)) :=
      (continuous_apply j).comp ((chartModelBasis E).continuous_coe_repr.comp hu)
    unfold connectionCoordinateContraction
    fun_prop
  apply continuous_boundaryCoordinateExpression b _ R _ _ P _ hdet hR hu _ hP
  · apply continuous_pi; intro i
    apply continuous_pi; intro j
    exact (hB.clm_apply continuous_const).clm_apply continuous_const
  · apply continuous_pi; intro i
    exact (hn.clm_apply ((continuous_apply i).comp hP)).add (hc i)

variable {F G P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace P] [ChartedSpace G P] [IsManifold J ∞ P]

/-- The actual normalized radial pullback equals the coordinate expression of
that same metric, with all connection and derivative terms derived. -/
theorem pullback_normalizedRadial_apply_coordinateExpression
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (o : ManifoldOrientation 𝓘(ℝ,E) U 4) (q : C^∞⟮J,P;𝓘(ℝ,E),U⟯)
    (hne : ∀ p, (q p : E) ≠ 0) (p : P) (X : Fin 3 → TangentSpace J p)
    (b : Basis (Fin 4) ℝ E) :
    let u := normalizeAlong g q (fun y => (q y : E))
      (contMDiff_radialFieldAlong_onOpen U q) hne
    let B := metricCoefficientsOnOpen U g
    let z := (q p : E)
    DifferentialForm.pullback u u.contMDiff (four g o) p X =
      (if b.orientation = o.orientation (q p) then (1 : ℝ) else -1) *
        radialBoundaryCoordinateExpression b (B z) (fderiv ℝ B z)
          (fun i j k => chartChristoffel g (q p) i j k z)
          (fun s => metricRm04At g (q p) (fun i => b (s i))) z
          (fun i => mfderiv J 𝓘(ℝ,E) q p (X i)) := by
  dsimp only
  erw [pullback_normalizeAlong_apply_boundaryExpression,
    boundaryExpression_eq_boundaryCoordinateExpression g o (q p) b]
  congr 1
  unfold radialBoundaryCoordinateExpression
  simp only [metricCoefficientsOnOpen_apply]
  congr 1
  funext i
  have h := tautologicalCovariantDerivative_radial_onOpen_firstJet U g q hne (q p) p (X i)
  dsimp only at h
  simp only [metricCoefficientsOnOpen_apply] at h
  exact h

end IndexTheory.AngularForm
