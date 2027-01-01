/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianCancellation
import RicciFlow.Geometry.Operator.CutoffVectorField
import RicciFlow.Geometry.Operator.TwoFieldCalibration

/-!
# The actual smooth Gaussian comparison field

The two drift coefficients are explicit differentiated profiles. They
define a genuine smooth tangent section, and its weighted divergence
defect is exactly the half-sum of two scalar profile flux defects.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator GaussianCalculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The smooth comparison field built from the actual two Gaussian drift coefficients. -/
def gaussianComparisonField
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {X Y : M → ℝ} (hX : ContMDiff I 𝓘(ℝ) ∞ X) (hY : ContMDiff I 𝓘(ℝ) ∞ Y)
    (B K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (s : ℝ) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  let p : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x => gaussianPlaneProfile (deriv a) b s (X x, Y x),
      ((contDiff_gaussianPlaneProfile (contDiff_infty_iff_deriv.mp ha).2 hb).comp
        (contDiff_const.prodMk contDiff_id)).contMDiff.comp (hX.prodMk_space hY)⟩
  let q : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x => gaussianPlaneProfile a (deriv b) s (X x, Y x),
      ((contDiff_gaussianPlaneProfile ha (contDiff_infty_iff_deriv.mp hb).2).comp
        (contDiff_const.prodMk contDiff_id)).contMDiff.comp (hX.prodMk_space hY)⟩
  (1 / 2 : ℝ) • (multiplySmoothVectorField p B + multiplySmoothVectorField q K)

/-- The comparison field has its prescribed differentiated-profile value. -/
theorem gaussianComparisonField_apply
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {X Y : M → ℝ} (hX : ContMDiff I 𝓘(ℝ) ∞ X) (hY : ContMDiff I 𝓘(ℝ) ∞ Y)
    (B K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (s : ℝ) (x : M) :
    gaussianComparisonField ha hb hX hY B K s x =
      (1 / 2 : ℝ) • (gaussianPlaneProfile (deriv a) b s (X x, Y x) • B x +
        gaussianPlaneProfile a (deriv b) s (X x, Y x) • K x) := rfl

/-- The comparison coefficients equal the original profile's Gaussian drift derivatives. -/
theorem gaussianComparisonField_eq_drift
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {X Y : M → ℝ} (hX : ContMDiff I 𝓘(ℝ) ∞ X) (hY : ContMDiff I 𝓘(ℝ) ∞ Y)
    (B K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (s : ℝ) (x : M) :
    gaussianComparisonField ha hb hX hY B K s x =
      (1 / 2 : ℝ) •
        (driftDerivative (fun u => gaussianPlaneProfile a b s (u, Y x)) (X x) • B x +
          driftDerivative (fun u => gaussianPlaneProfile a b s (X x, u)) (Y x) • K x) := by
  rw [gaussianComparisonField_apply,
    driftDerivative_x_gaussianPlaneProfile (ha.differentiable (by simp)),
    driftDerivative_y_gaussianPlaneProfile (hb.differentiable (by simp))]
end AnalyticMMP.TerminalMetric

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator GaussianCalculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Two scalar flux defects give the actual comparison divergence error. -/
theorem weightedDivergence_gaussianComparisonField_sub_secondSum
    (g : SmoothRiemannianMetric I M) (m : M → ℝ)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {X Y : M → ℝ} (hX : ContMDiff I 𝓘(ℝ) ∞ X) (hY : ContMDiff I 𝓘(ℝ) ∞ Y)
    (B K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (s : ℝ) (x : M) :
    weightedDivergence g m (gaussianComparisonField ha hb hX hY B K s) x -
      (1 / 2 : ℝ) * planeSecondSum (gaussianPlaneProfile a b s) (X x, Y x) =
    (1 / 2 : ℝ) *
      ((weightedDivergence g m
          (fun y => gaussianPlaneProfile (deriv a) b s (X y, Y y) • B y) x -
          gaussianPlaneProfile (deriv (deriv a)) b s (X x, Y x)) +
        (weightedDivergence g m
          (fun y => gaussianPlaneProfile a (deriv b) s (X y, Y y) • K y) x -
          gaussianPlaneProfile a (deriv (deriv b)) s (X x, Y x))) := by
  let p : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x => gaussianPlaneProfile (deriv a) b s (X x, Y x),
      ((contDiff_gaussianPlaneProfile (contDiff_infty_iff_deriv.mp ha).2 hb).comp
        (contDiff_const.prodMk contDiff_id)).contMDiff.comp (hX.prodMk_space hY)⟩
  let q : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x => gaussianPlaneProfile a (deriv b) s (X x, Y x),
      ((contDiff_gaussianPlaneProfile ha (contDiff_infty_iff_deriv.mp hb).2).comp
        (contDiff_const.prodMk contDiff_id)).contMDiff.comp (hX.prodMk_space hY)⟩
  have hv : gaussianComparisonField ha hb hX hY B K s =
      (1 / 2 : ℝ) • (multiplySmoothVectorField p B + multiplySmoothVectorField q K) := rfl
  rw [hv]
  simp only [ContMDiffSection.coe_smul]
  rw [weightedDivergence_smooth_smul]
  simp only [ContMDiffSection.coe_add]
  rw [weightedDivergence_smooth_add]
  rw [planeSecondSum, driftDerivative_x_twice_gaussianPlaneProfile ha,
    driftDerivative_y_twice_gaussianPlaneProfile hb]
  change (1 / 2 : ℝ) *
      (weightedDivergence g m
        (fun y => gaussianPlaneProfile (deriv a) b s (X y, Y y) • B y) x +
       weightedDivergence g m
        (fun y => gaussianPlaneProfile a (deriv b) s (X y, Y y) • K y) x) - _ = _
  ring
end AnalyticMMP.TerminalMetric
