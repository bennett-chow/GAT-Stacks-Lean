/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasGerm
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalCanonical
import RicciFlow.VolumeDichotomy.SignedGlobalCorrection

/-! # Smoothness of the actual lower-gap regularizer without a lower eigenframe -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- At any regular simple-top point the square of the true lower gap is smooth.
The local smooth tensor C₀ supplies its germ as twice the squared tensor norm. -/
theorem intrinsic_lower_squared_gap_contMDiffAt (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hdim : Module.finrank ℝ E = 4) (x : M)
    (hp : 0 < normGradSqFun g f x)
    (hgap : signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2 <
      signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y =>
      (signedPrincipalSpectrum g y (potentialUnitNormal g f y) 2 -
        signedPrincipalSpectrum g y (potentialUnitNormal g f y) 1) ^ 2) x := by
  let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
  obtain ⟨ν,n,w,b,hg⟩ := exists_exterior_smooth_principal_germ g f hdim x hp hgap
  let C := bianchiCenteredLowerTensor g ν n w b
  have hnorm : ContMDiff I 𝓘(ℝ) ∞ (fun y => normSq0S g y 2 (C y)) := inner0S_contMDiff g C C
  have he : (fun y => (μ y 2-μ y 1)^2) =ᶠ[𝓝 x] fun y => 2*normSq0S g y 2 (C y) := by
    filter_upwards [hg] with y hy
    obtain ⟨_,hw,hb,e,ho,he₀,he₁,hd,_,_⟩ := hy
    have hν : bianchiLowerFirstBasis e 0 = ν y := by simpa using he₀
    have hn : bianchiLowerFirstBasis e 3 = n y := by simpa using he₁
    have h := bianchi_centered_lower_principal_normSq g ν n w b y (bianchiLowerFirstBasis e)
      (bianchiLowerFirstBasis_orthonormal g y e ho) hν hn (fun k => μ y (bianchiLowerFirstCycle k))
      (bianchiLowerFirstBasis_hodge_diagonal g ν y e ho he₀ (μ y) hd) hw hb
    change normSq0S g y 2 (C y) = (μ y 2-μ y 1)^2 / 2 at h
    linarith only [h]
  exact (contMDiffAt_const.mul hnorm.contMDiffAt).congr_of_eventuallyEq he

/-- Positive ε gives a smooth intrinsic regularized gap through every lower tie.
Only the top eigenvalue is required simple, with no sign condition on its value. -/
theorem intrinsic_regularized_gap_contMDiffAt (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hdim : Module.finrank ℝ E = 4) (x : M)
    (hp : 0 < normGradSqFun g f x)
    (hgap : signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2 <
      signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0) {ε : ℝ} (hε : 0 < ε) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y => Real.sqrt
      ((signedPrincipalSpectrum g y (potentialUnitNormal g f y) 2 -
        signedPrincipalSpectrum g y (potentialUnitNormal g f y) 1) ^ 2 + ε ^ 2)) x := by
  have hs := intrinsic_lower_squared_gap_contMDiffAt g f hdim x hp hgap
  exact ((Real.contDiffAt_sqrt (by positivity)).contMDiffAt).comp x (hs.add contMDiffAt_const)

end RicciFlow.VolumeDichotomy
