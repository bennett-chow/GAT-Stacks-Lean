/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBufferedPrimitiveFamily
import RicciFlow.VolumeDichotomy.SignedPotentialTransitionScalarTail
import RicciFlow.VolumeDichotomy.SignedPotentialTransitionScalar
import RicciFlow.VolumeDichotomy.SignedGaussianCutoffLimit

/-! # The scalar switching identity for the actual regularized correction -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- In the compact signed inequality the actual regularized correction can be
replaced by the scalar-switched density of its smooth buffered primitive. Their
integral difference tends to zero for the same outer compact Gaussian tests.
Only the values of the primitive enter the flux estimate, uniformly in ε. -/
theorem original_signed_scalar_switch_pairing_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0) (hLW : LiWangMomentStatement g f)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {K : ℝ} (hK : 0 ≤ K) (α : ℝ)
    : ∀ᶠ P : ℝ in atTop,
      let ρ := 1/Real.sqrt P
      let δ := 1/(Real.sqrt P)^3
      ∃ F₀ : ℝ, ∀ F ≥ F₀, ∀ J : ℝ → ℝ, SignedJoiningProfile ρ J →
        ∀ A : ℝ, 0 ≤ A → A ≤ K*P → ∀ ε ∈ Ioc 0 δ,
          ∃ W : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, (W : M → ℝ) = signedBufferedPrimitive g f J P A α ρ δ F ε ∧
            (∀ x, W x ∈ Icc 0 (5*ρ)) ∧ ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h →
            let H := fun s : ℝ => h s*Real.smoothTransition (4-s)
            let S := metricScalarAt g
            let V := signedGlobalCorrection g f h J P A α ρ δ F ε
            ∃ V' : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, (V' : M → ℝ) = V ∧ ∀ T ≥ (1:ℝ),
              let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
              let ψ := fun l : ℕ => gaussianRadialSmoothTest f gaussianExhaustionCutoff
                gaussianExhaustionCutoff.contDiff T (l+1 : ℕ)
              let D := fun x => H (S x)*calibrationOperator g f W x+W x*
                (deriv H (S x)*scalarWeightH g f T x +
                  deriv (deriv H) (S x)*normGradSqFun g S x)
              Tendsto (fun l => (∫ x, calibrationOperator g f V' x*ψ l x ∂μ) -
                ∫ x, D x*ψ l x ∂μ) atTop (𝓝 0) := by
  obtain ⟨m,hm,hfloor⟩ := scalar_lower_bound_of_zero_avr_at_center hn hdim hzero κ
    hcompare hreg hexclude
  obtain ⟨G,hG,hgrad⟩ := original_signed_scalar_gradient_bound hn hdim hzero κ hcompare
    hreg hexclude
  filter_upwards [original_signed_buffered_primitive_for_every_ramp hn hdim hzero κ hcompare
    hreg hexclude hvol hK α,eventually_gt_atTop (0:ℝ)] with P hb hP
  intro ρ δ
  obtain ⟨F₀,_,hfamily⟩ := hb
  refine ⟨F₀,?_⟩
  intro F hF J hJ A hA hAK ε hε
  obtain ⟨hsm,hW⟩ := hfamily F hF J hJ A hA hAK ε hε
  let W : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨_,hsm⟩
  refine ⟨W,rfl,hW,?_⟩
  intro h hh H S V
  have hh' : ContDiff ℝ ∞ H :=
    hh.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  let b : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun x => H (S x),hh'.contMDiff.comp (metricScalar_smooth g)⟩
  refine ⟨b*W,funext (fun x => (signedGlobalCorrection_eq_switch_mul_primitive g f h J
    P A α ρ δ F ε x).symm),?_⟩
  intro T hT μ ψ D
  obtain ⟨L,hL⟩ := isCompact_Icc.bddAbove_image
    ((contDiff_infty_iff_deriv.mp hh').2.continuous.abs.continuousOn :
      ContinuousOn (fun s => |deriv H s|) (Icc m 4))
  have hz (s : ℝ) (hs : 4 < s) : deriv H s = 0 := by
    have he : H =ᶠ[𝓝 s] fun _ => 0 :=
      (lt_mem_nhds hs).mono fun t ht => by
        simp only [H,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht.le),mul_zero]
    rw [he.deriv_eq,deriv_const]
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hflux := (scalar_switch_outer_flux_tendsto_zero g f W hn hLW hm hfloor H hh'
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) hρ) (le_max_left (0:ℝ) L) hG.le
    (fun x _ => by
      have hn : 0 ≤ W x := (hW x).1
      rw [abs_of_nonneg hn]
      exact (hW x).2)
    (fun s hm' hs => (hL ⟨s,⟨hm',hs⟩,rfl⟩).trans (le_max_right _ _)) hz hgrad hT).2
  let S' : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨S,metricScalar_smooth g⟩
  let B := fun x => W x*deriv H (S x)
  have htwo := hflux.const_mul (2:ℝ)
  simp only [mul_zero] at htwo
  apply htwo.congr'
  filter_upwards with l
  let ξ := scalarTailExteriorCutoff f l
  have hψ := gaussianRadialSmoothTest_compactSupport hn hdim gaussianExhaustionCutoff
    gaussianExhaustionCutoff.contDiff (fun _ hs => gaussianExhaustionCutoff_vanishes hs) T
    (show (0:ℝ) < ((l+1 : ℕ) : ℝ) by positivity)
  have hξ : HasCompactSupport (ξ : M → ℝ) := by
    apply HasCompactSupport.of_support_subset_isCompact hψ
    intro x hx
    apply subset_tsupport
    exact mul_ne_zero hx (Real.exp_pos _).ne'
  obtain ⟨_,_,he⟩ := integral_scalar_switch_compact_test g f W ξ H hh' T hξ
  let Gt := gaussianWeight (f : M → ℝ) T
  have h₁ : (fun x => ξ x*calibrationOperator g f (b*W) x*Gt x) =
      fun x => calibrationOperator g f (b*W) x*ψ l x := by
    funext x
    change ξ x*_*Gt x = _*(ξ x*Gt x)
    ring
  have h₂ : (fun x => ξ x*D x*Gt x) = fun x => D x*ψ l x := by
    funext x
    change ξ x*_*Gt x = _*(ξ x*Gt x)
    ring
  have h₃ : (fun x => W x*deriv H (S x)*
      g.inner x (gradientFun g ξ x) (gradientFun g S x)*Gt x) =
      fun x => scalarTailExteriorFlux g f S' B l x*Gt x := by
    funext x
    simp only [scalarTailExteriorFlux,map_smul,smul_eq_mul]
    rfl
  change (∫ x, ξ x*calibrationOperator g f (b*W) x*Gt x ∂μ) =
    (∫ x, ξ x*D x*Gt x ∂μ) + 2*∫ x, W x*deriv H (S x)*
      g.inner x (gradientFun g ξ x) (gradientFun g S x)*Gt x ∂μ at he
  rw [h₁,h₂,h₃] at he
  change 2*(∫ x, scalarTailExteriorFlux g f S' B l x*Gt x ∂μ) = _
  linarith only [he]

end RicciFlow.VolumeDichotomy
