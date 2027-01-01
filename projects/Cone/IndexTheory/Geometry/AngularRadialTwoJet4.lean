import IndexTheory.Geometry.AngularRadialCoordinates4
import IndexTheory.Geometry.CurvatureCoordinatesTwoJet

/-! # The actual normalized radial angular form depends on metric two-jets -/
noncomputable section
open Bundle Manifold Module
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent DifferentialGeometry.Analysis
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

/-- Finite radial angular expression in the metric first jet and its matrix
two-jet. The actual-form theorem below pins both presentations to the same
metric; the separate inputs make continuity transparent. -/
def radialBoundaryTwoJetExpression (b : Basis (Fin 4) ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (dB : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (J : MatJet E (finrank ℝ E)) (x : E) (P : Fin 3 → E) : ℝ :=
  radialBoundaryCoordinateExpression b B dB
    (jetChristoffel (chartModelBasis E) J)
    (covariantCurvatureCoordinatesOfTwoJet b J) x P

/-- The finite radial angular two-jet expression is jointly continuous on its
natural nonsingular, positive-normalization locus. -/
theorem continuous_radialBoundaryTwoJetExpression {T : Type*} [TopologicalSpace T]
    (b : Basis (Fin 4) ℝ E) (B : T → E →L[ℝ] E →L[ℝ] ℝ)
    (dB : T → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (J : T → MatJet E (finrank ℝ E)) (x : T → E) (P : T → Fin 3 → E)
    (hB : Continuous B) (hdB : Continuous dB) (hJ : Continuous J)
    (hx : Continuous x) (hP : Continuous P)
    (hpos : ∀ t, 0 < B t (x t) (x t))
    (hdet : ∀ t, (Matrix.of (fun i j => B t (b i) (b j))).det ≠ 0)
    (hJdet : ∀ t, (Matrix.of (J t).1).det ≠ 0) :
    Continuous (fun t => radialBoundaryTwoJetExpression b (B t) (dB t) (J t) (x t) (P t)) := by
  have hΓ : Continuous (fun t => jetChristoffel (chartModelBasis E) (J t)) := by
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    apply continuous_pi; intro k
    exact continuous_iff_continuousAt.mpr fun t =>
      (contDiffAt_jetChristoffel (chartModelBasis E) (hJdet t) i j k).continuousAt.comp
        hJ.continuousAt
  have hR : Continuous (fun t => covariantCurvatureCoordinatesOfTwoJet b (J t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (continuousAt_covariantCurvatureCoordinatesOfTwoJet b (hJdet t)).comp hJ.continuousAt
  exact continuous_radialBoundaryCoordinateExpression b B dB _ _ x P hB hdB hΓ hR hx hP hpos hdet

variable {F G P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace P] [ChartedSpace G P] [IsManifold J ∞ P]

/-- The angular form of the actual Levi--Civita connection, pulled back along
the actual normalized radial field, equals the finite expression of that
metric's actual coefficient two-jet. No form convergence is assumed. -/
theorem pullback_normalizedRadial_apply_twoJetExpression
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (o : ManifoldOrientation 𝓘(ℝ,E) U 4) (q : C^∞⟮J,P;𝓘(ℝ,E),U⟯)
    (hne : ∀ p, (q p : E) ≠ 0) (p : P) (X : Fin 3 → TangentSpace J p)
    (b : Basis (Fin 4) ℝ E) :
    let u := normalizeAlong g q (fun y => (q y : E))
      (contMDiff_radialFieldAlong_onOpen U q) hne
    let B := metricCoefficientsOnOpen U g
    let G : E → Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ :=
      fun y a c => B y (chartModelBasis E a) (chartModelBasis E c)
    let z := (q p : E)
    DifferentialForm.pullback u u.contMDiff (four g o) p X =
      (if b.orientation = o.orientation (q p) then (1 : ℝ) else -1) *
        radialBoundaryTwoJetExpression b (B z) (fderiv ℝ B z)
          (G z, fderiv ℝ G z, fderiv ℝ (fderiv ℝ G) z) z
          (fun i => mfderiv J 𝓘(ℝ,E) q p (X i)) := by
  dsimp only
  erw [pullback_normalizedRadial_apply_coordinateExpression U g o q hne p X b]
  unfold radialBoundaryTwoJetExpression
  congr 2
  · funext i j k
    exact chartChristoffel_eq_metricCoefficients_twoJet U g (q p) (q p) i j k
  · funext s
    exact metricRm04At_onOpen_eq_covariantCurvatureCoordinatesOfTwoJet U g (q p) b s

end IndexTheory.AngularForm
