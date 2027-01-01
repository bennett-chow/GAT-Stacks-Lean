/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.LocalSignTime
import DifferentialGeometry.Analysis.ODE.Flow.Complete

/-! # The canonical centered gradient is exactly independent of time -/
noncomputable section
open Bundle Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.ODE DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
section Flow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A genuine complete smooth flow preserves its generating vector field. -/
theorem localSign_flow_preserves_generator
    (V : (x : M) → TangentSpace I x)
    (hV : ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ V)
    (t : ℝ) (x : M) :
    mfderiv I I (fun y => curveAt V hc y t) x (V x) = V (curveAt V hc x t) := by
  let Φ := curveAtDiffeomorph V hV hc t
  have hc0 := curveAt_integralCurve V hc x 0
  have hleft := (Φ.contMDiff.mdifferentiable (by simp) (curveAt V hc x 0)).hasMFDerivAt.comp
    0 hc0
  have heq : (Φ : M → M) ∘ curveAt V hc x = (fun r => curveAt V hc x (r+t)) := by
    funext r
    exact (curveAt_add V (hV.of_le (by norm_num)) hc x r t).symm
  have hright := (IsMIntegralCurve.comp_add (curveAt_integralCurve V hc x) t) 0
  rw [heq] at hleft
  have hder := hasMFDerivAt_unique hleft hright
  simp only [Function.comp_apply] at hder
  rw [curveAt_zero V hc x] at hder
  have hpoint : curveAt V hc x ((0 : ℝ)+t) = Φ x := by
    calc
      _ = curveAt V hc x t := congrArg (curveAt V hc x) (zero_add t)
      _ = Φ x := rfl
  rw [hpoint] at hder
  change (mfderiv I I Φ x).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (V x)) =
    (1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ x)) at hder
  simp only [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] at hder
  rw [ContinuousLinearMap.comp_toSpanSingleton (mfderiv I I Φ x) (V x)] at hder
  have hv := ContinuousLinearMap.toSpanSingleton_inj.mp hder
  have hmap : (Φ : M → M) = (fun y => curveAt V hc y t) := by
    funext y
    exact curveAtDiffeomorph_apply _ _ _ _ _
  rw [hmap] at hv
  exact hv



variable [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M]

/-- The canonical diffeomorphism preserves the original potential gradient. -/
theorem localSign_canonicalFlow_preserves_gradient
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (t : ℝ) (x : M) :
    mfderiv I I (canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1 t : M → M) x
      (gradFun g f x) =
      gradFun g f (canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1 t x) := by
  have heq : (canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1 t : M → M) =
      canonicalFlowMap g f 1 hn.1 hn.2.1 t := by
    funext y
    exact canonicalFlowDiffeomorph_apply _ _ _ _ _ _ _
  rw [heq]
  exact localSign_flow_preserves_generator (gradFun g f)
    (gradFun_contMDiff_total g f.contMDiff)
    (gradientRicciSoliton_exists_globalIntegralCurve_potential g f 1 hn.1 hn.2.1) t x

end Flow
section Soliton
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The unweighted canonical potential has its original gradient, up to τ⁻¹. -/
theorem localSign_canonicalPotential_gradient
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {t : ℝ} (ht : t < 1) (x : M) :
    gradientFun (scalarCanonicalMetric hn t) (canonicalPotential g f 1 hn.1 hn.2.1 t) x =
      (1-t)⁻¹ • gradFun g f x := by
  let Φ := canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1 (canonicalFlowParameter 1 t)
  have htd : t ∈ canonicalTimeDomain 1 := by
    rw [mem_canonicalTimeDomain_iff]; linarith
  have hτ : 0 < 1-t := by linarith
  have hgrad := DifferentialGeometry.PDE.RicciFlow.gradientFun_pullback
    (I := I) (M := M) (N := M) (g := scaleMetric (1-t) hτ g)
    Φ (f : M → ℝ) x (f.contMDiff.mdifferentiableAt (by simp))
  change gradientFun (canonicalMetricFamily g f 1 hn.1 hn.2.1 t) _ x = _
  rw [canonicalMetricFamily_eq _ _ _ _ _ htd]
  simp only [canonicalMetric, one_mul]
  change gradientFun (Φ.pullbackMetric (scaleMetric (1-t) hτ g))
    ((f : M → ℝ) ∘ (Φ : M → M)) x = _
  rw [hgrad, gradientFun_scale]
  rw [map_smul]
  congr 1
  have hpres := localSign_canonicalFlow_preserves_gradient hn (canonicalFlowParameter 1 t) x
  have hcle : Φ.mfderivToContinuousLinearEquiv (by simp) x (gradFun g f x) =
      gradientFun g f (Φ x) := by
    change mfderiv I I Φ x (gradFun g f x) = _
    exact hpres
  rw [← hcle, ContinuousLinearEquiv.symm_apply_apply]

/-- The actual centered canonical gradient is exactly time independent. -/
theorem localSign_centered_gradient_common
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {Q s f₀ : ℝ} (hQ : 0 < Q)
    (hs : s < Q) (hf₀ : 0 < f₀) (x : M) :
    gradientFun (localSignScaledMetric hn Q hQ s)
      (localSignCenteredPotential hn Q f₀ s) x =
      (Real.sqrt (Q*f₀))⁻¹ • gradFun g f x := by
  let P := canonicalPotential g f 1 hn.1 hn.2.1 (s/Q)
  have hP : MDifferentiableAt I 𝓘(ℝ, ℝ) (P : M → ℝ) x :=
    P.contMDiff.mdifferentiableAt (by simp)
  unfold localSignScaledMetric
  rw [gradientFun_scale]
  change Q⁻¹ • gradientFun (scalarCanonicalMetric hn (s/Q))
    (fun y => (Q-s) / Real.sqrt (Q*f₀) * P y +
      ((Module.finrank ℝ E : ℝ)*s/2-Q*f₀) / Real.sqrt (Q*f₀)) x = _
  have hA : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => (Q-s) / Real.sqrt (Q*f₀) * P y) x :=
    (contMDiff_const.mul P.contMDiff).mdifferentiableAt (by simp)
  rw [gradientFun_add _ hA (mdifferentiableAt_const (c :=
    ((Module.finrank ℝ E : ℝ)*s/2-Q*f₀) / Real.sqrt (Q*f₀))),
    gradientFun_const, add_zero]
  rw [show (fun y => (Q-s) / Real.sqrt (Q*f₀) * P y) =
      ((Q-s) / Real.sqrt (Q*f₀)) • (P : M → ℝ) by rfl,
    gradientFun_const_smul _ _ hP,
    localSign_canonicalPotential_gradient hn ((div_lt_one hQ).mpr hs)]
  rw [smul_smul, smul_smul]
  congr 1
  have hr := (Real.sqrt_pos.2 (mul_pos hQ hf₀)).ne'
  field_simp [hQ.ne', hr, show Q-s ≠ 0 by linarith]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- A time-independent local chart preserves exact time independence of the
centered gradient. The chart metric may be incomplete. -/
theorem localSign_pullback_centered_gradient_common
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {Q s f₀ : ℝ} (hQ : 0 < Q)
    (hs : s < Q) (hf₀ : 0 < f₀)
    (φ : N → M) (hφ : IsLocalDiffeomorph J I ∞ φ) (y : N) :
    gradientFun (localPullMetric (localSignScaledMetric hn Q hQ s) φ hφ)
      (localPullPotential (localSignCenteredPotential hn Q f₀ s) φ hφ) y =
      (Real.sqrt (Q*f₀))⁻¹ •
        (hφ.mfderivToContinuousLinearEquiv (by simp) y).symm (gradFun g f (φ y)) := by
  change gradientFun (localPullMetric (localSignScaledMetric hn Q hQ s) φ hφ)
    ((localSignCenteredPotential hn Q f₀ s : M → ℝ) ∘ φ) y = _
  rw [gradientFun_localPull _ φ hφ _ y
    ((localSignCenteredPotential hn Q f₀ s).contMDiff.mdifferentiableAt (by simp)),
    localSign_centered_gradient_common hn hQ hs hf₀, map_smul]

/-- These are the same actual vector, not merely directions with the same limit. -/
theorem localSign_pullback_centered_gradient_time_eq
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {Q s t f₀ : ℝ} (hQ : 0 < Q)
    (hs : s < Q) (ht : t < Q) (hf₀ : 0 < f₀)
    (φ : N → M) (hφ : IsLocalDiffeomorph J I ∞ φ) (y : N) :
    gradientFun (localPullMetric (localSignScaledMetric hn Q hQ s) φ hφ)
      (localPullPotential (localSignCenteredPotential hn Q f₀ s) φ hφ) y =
    gradientFun (localPullMetric (localSignScaledMetric hn Q hQ t) φ hφ)
      (localPullPotential (localSignCenteredPotential hn Q f₀ t) φ hφ) y := by
  rw [localSign_pullback_centered_gradient_common hn hQ hs hf₀,
    localSign_pullback_centered_gradient_common hn hQ ht hf₀]

end Soliton
end RicciFlow.VolumeDichotomy
