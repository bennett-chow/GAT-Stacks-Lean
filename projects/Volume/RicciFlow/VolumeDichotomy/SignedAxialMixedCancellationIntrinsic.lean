/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationHorizontal
import RicciFlow.VolumeDichotomy.SignedIntrinsicSpectrum

/-! # The mixed cancellation bound from the genuine intrinsic spectral gap -/
noncomputable section
open Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The denominator w−b/2 is bounded below by the actual top-to-lower gap,
including a repeated lower eigenvalue. No separate denominator estimate is assumed. -/
theorem axial_mixed_denominator_of_intrinsic_gap (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hdim : Module.finrank ℝ E = 4) (x : M)
    (hp : 0 < normGradSqFun g f x) (w b : C^∞⟮I, M; ℝ⟯) (δ : ℝ)
    (hw : w x = signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0)
    (hb : b x = signedPrincipalSpectrum g x (potentialUnitNormal g f x) 1 +
      signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2)
    (hgap : δ ≤ signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0 -
      signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2) : δ ≤ w x - b x / 2 := by
  obtain ⟨e, he, hON, hd, ho, _⟩ := exists_frame_for_signedPrincipalSpectrum g hdim x _
    (potentialUnitNormal_unit g f x hp)
  rw [hw, hb]
  linarith only [ho, hgap]

/-- The paper's O(|b||dw||db|) residual estimate now uses the actual intrinsic
values and their spectral gap, not an externally supplied coercivity bound. -/
theorem axial_horizontal_mixed_residual_abs_le_intrinsic
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) (x : M) (hp : 0 < normGradSqFun g f x)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯)
    (hν : g.inner x (ν x) (ν x) = 1) (hn : g.inner x (n x) (n x) = 1)
    (hνn : g.inner x (ν x) (n x) = 0) (δ : ℝ) (hδ : 0 < δ)
    (hw : w x = signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0)
    (hb : b x = signedPrincipalSpectrum g x (potentialUnitNormal g f x) 1 +
      signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2)
    (hgap : δ ≤ signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0 -
      signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2) :
    |(-2*b x/(w x - b x / 2))*g.inner x (gradFun g b x)
      (bianchiProjectedTopGradient g ν n w x)| ≤
      (2/δ)*|b x| *Real.sqrt (normGradSqFun g w x)*Real.sqrt (normGradSqFun g b x) := by
  exact axial_horizontal_mixed_residual_abs_le g ν n w b x hν hn hνn δ hδ
    (axial_mixed_denominator_of_intrinsic_gap g f hdim x hp w b δ hw hb hgap)

end RicciFlow.VolumeDichotomy
