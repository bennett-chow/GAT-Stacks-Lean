/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGlobalEstimate
import RicciFlow.VolumeDichotomy.SignedAxialPatchEstimate

/-! # The signed-ray error on a compact support of unoriented principal lines -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local geometric representatives of one invariant flux and axial Ricci
scalar. The normal, eigenfield, normal-slot error, and tangency refer to the
same local principal frame. -/
def AxialLocalPrincipalRayDataAt (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (X : SmoothTangentField (I := I) (M := M))
    (r b : M → ℝ) (C R : ℝ) (x : M) : Prop :=
  ∃ ν n : SmoothTangentField (I := I) (M := M),
    0 < normGradSqFun g f x ∧
    ((fun y => ν y) =ᶠ[𝓝 x] fun y => potentialUnitNormal g f y) ∧
    ((fun y => g.inner y (n y) (ν y)) =ᶠ[𝓝 x] fun _ => 0) ∧
    ((fun y => X y) =ᶠ[𝓝 x] fun y => axialYanoFlux g n y) ∧
    r x = ricciTensor g x (n x) (n x) ∧
    AxialPrincipalErrorDataAt g f ν n b C R x

/-- The actual Gaussian signed-ray bound is global on a compact rank-one
support, even when the principal line has no global orientation. -/
theorem integral_axialGlobalRayDensity_abs_le_principal_support
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (X : SmoothTangentField (I := I) (M := M)) (r b ψ : C^∞⟮I, M; ℝ⟯)
    (hψ : HasCompactSupport (ψ : M → ℝ)) {C R T : ℝ} (hT : 0 < T)
    (hdata : ∀ x ∈ Function.support (ψ : M → ℝ),
      AxialLocalPrincipalRayDataAt g f X r b C R x) :
    |∫ x, axialGlobalRayDensity g f X r b ψ T x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)| ≤
      ∫ x, |ψ x| * (C * signedBandError (f x) + T⁻¹*(4*R+1/2)) *
        gaussianWeight (f : M → ℝ) T x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  let B := fun x => |ψ x| * (C * signedBandError (f x) + T⁻¹*(4*R+1/2)) *
    gaussianWeight (f : M → ℝ) T x
  have hE : Continuous (fun x => signedBandError (f x)) := by
    have hfpos x : 0 < 1 + f x := by
      have := normalizedGradientRicciSoliton_potential_nonneg hn x
      linarith
    exact (Real.continuous_sqrt.comp (continuous_const.add f.contMDiff.continuous)).inv₀
      (fun x => (Real.sqrt_pos.mpr (hfpos x)).ne')
  have hBc : Continuous B :=
    (ψ.contMDiff.continuous.abs.mul
      ((continuous_const.mul hE).add continuous_const)).mul
        (gaussianSmoothWeight f T).contMDiff.continuous
  have hBs : HasCompactSupport B := by
    apply HasCompactSupport.of_support_subset_isCompact hψ
    intro x hx
    by_contra hnot
    have hz : ψ x = 0 := image_eq_zero_of_notMem_tsupport hnot
    apply hx
    simp [B,hz]
  apply integral_axialGlobalRayDensity_abs_le g f r b ψ X T hψ B
    (Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hBc hBs)
  intro x
  by_cases hx : ψ x = 0
  · simp [axialGlobalRayError,B,hx]
  obtain ⟨ν,n,hp,hν,hh,hX,hr,e,μ,hON,heν,hen,hd,hb,hs,hRm⟩ := hdata x hx
  have heq : axialGlobalRayError g f X r b ψ T x = axialRayError g f n b ψ T x := by
    unfold axialGlobalRayError axialRayError
    have hXx : X x = axialYanoFlux g n x := hX.self_of_nhds
    rw [hr,hXx]
  rw [heq]
  exact axialRayError_abs_le_of_principal_patch hn hdim ν n x hp hν hh
    e hON heν hen μ hd b ψ hb hT hs hRm

end RicciFlow.VolumeDichotomy
