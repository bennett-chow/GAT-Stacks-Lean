/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTimeDependentRegularCharacteristic

/-! # A physical time-dependent characteristic is uniquely determined as a germ -/
noncomputable section
open Set Bundle Filter Function
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- Physical time fixes the clock of the suspended vector field. Two local
solutions of the same time-dependent field through a point agree near that time. -/
theorem closedTimeDependent_characteristic_unique
    (V : ℝ → (x : M) → TangentSpace I x) (s : ℝ) (γ η : ℝ → M) (hit : γ s = η s)
    (smooth : ContMDiffAt (𝓘(ℝ).prod I) I.tangent 1
      (fun p : ℝ × M => (⟨p.2,V p.1 p.2⟩ : TangentBundle I M)) (s,γ s))
    (first : ∀ᶠ r in 𝓝 s, HasMFDerivAt 𝓘(ℝ) I γ r ((1 : ℝ →L[ℝ] ℝ).smulRight (V r (γ r))))
    (second : ∀ᶠ r in 𝓝 s, HasMFDerivAt 𝓘(ℝ) I η r ((1 : ℝ →L[ℝ] ℝ).smulRight (V r (η r)))) :
    γ =ᶠ[𝓝 s] η := by
  let Z (p : ℝ × M) : TangentSpace (𝓘(ℝ).prod I) p := (1,V p.1 p.2)
  have clock : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ).tangent 1
      (fun p : ℝ × M => (⟨p.1,(1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) (s,γ s) := by
    apply contMDiffAt_totalSpace.mpr
    exact ⟨contMDiffAt_fst,by simpa using contMDiffAt_const (c := (1 : ℝ))⟩
  have susp : ContMDiffAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent 1
      (fun p => (⟨p,Z p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M))) (s,γ s) :=
    contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp (s,γ s) (clock.prodMk smooth)
  have lift (c : ℝ → M)
      (sol : ∀ᶠ r in 𝓝 s, HasMFDerivAt 𝓘(ℝ) I c r ((1 : ℝ →L[ℝ] ℝ).smulRight (V r (c r)))) :
      IsMIntegralCurveAt (fun r => (r,c r)) Z s := by
    filter_upwards [sol] with r hr
    apply ((hasMFDerivAt_id r).prodMk hr).congr_mfderiv
    apply ContinuousLinearMap.ext
    intro a
    change ((show ℝ from a),(show ℝ from a) • V r (c r)) =
      ((show ℝ from a) * (1 : ℝ),(show ℝ from a) • V r (c r))
    rw [mul_one]
  have agree := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless susp
    (lift γ first) (lift η second) (Prod.ext rfl hit)
  filter_upwards [agree] with r eq
  exact congrArg Prod.snd eq

end RicciFlow.VolumeDichotomy
