/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameEndomorphism
import RicciFlow.Geometry.Hodge.FrameTorsionProjection
import RicciFlow.Geometry.Hodge.FrameTensorProjectionAlgebra

/-! # The actual geometric correction equation from scalar form residuals

For eta=theta+alpha, the actual scalar residual is Q d eta plus Pi d alpha.
The induced endomorphism derivative is minus the genuine torsion fluctuation,
plus the synthesized scalar residual, minus the actual torsion action of the
endomorphism. No variational or norm estimate is assumed in this identity.
-/

noncomputable section
open Bundle ContinuousLinearMap
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm HomConnectionGen
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exact smooth-form residual supplies the actual endomorphism correction
equation, including the negative torsion action. Actual sup estimates on these
terms remain separate analytic conclusions. -/
theorem frameEndomorphism_correction_eq
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (α : ι → DifferentialForm I M 1) :
    let ρ := fun a =>
      frameMeanComplement g X hframe horth 2
        (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + α a)) +
      frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (exteriorDerivative (α a)))
    ∀ x v w,
      (homBundleCovariantDerivativeGen I M E (TangentSpace I)
        E (TangentSpace I) D D (frameEndomorphism X α) x v) w -
      (homBundleCovariantDerivativeGen I M E (TangentSpace I)
        E (TangentSpace I) D D (frameEndomorphism X α) x w) v =
      -(D.torsion x - frameTensorMeanProjection g X hframe horth (frameTorsionForm g X) x)
        v w + (frameTensor X ρ x v w - frameEndomorphism X α x (D.torsion x v w)) := by
  intro ρ x v w
  let τ := frameTorsionForm g X
  let β := fun a => frameMeanComplement g X hframe horth 2 (τ a)
  have he : (fun a => exteriorDerivative (α a)) = ρ - β := by
    funext a
    change exteriorDerivative (α a) =
      (frameMeanComplement g X hframe horth 2
        (exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a) + α a)) +
        frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (exteriorDerivative (α a)))) -
      frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a)
    rw [exteriorDerivative_add]
    change exteriorDerivative (α a) =
      ((τ a + exteriorDerivative (α a)) - frameMeanProjection g X hframe horth 2
        (toFormL2 g 2 (τ a + exteriorDerivative (α a))) +
        frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (exteriorDerivative (α a)))) -
      (τ a - frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (τ a)))
    rw [map_add, map_add]
    abel
  have hβ : frameTensor X β = frameTensor X τ -
      frameTensorMeanProjection g X hframe horth τ := by
    change frameTensor X (τ - fun a => frameMeanProjection g X hframe horth 2
      (toFormL2 g 2 (τ a))) = _
    exact frameTensor_sub X _ _
  rw [alternating_hom_frameEndomorphism g D X hframe hD, he, frameTensor_sub, hβ]
  simp only [ContMDiffSection.coe_sub, Pi.sub_apply, _root_.sub_apply]
  rw [frameTensor_torsionForm g D X hframe horth hD]
  abel

end DifferentialGeometry.Geometry.Hodge.Frame
