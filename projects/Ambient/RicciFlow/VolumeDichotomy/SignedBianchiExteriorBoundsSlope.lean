/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsJoint
import RicciFlow.VolumeDichotomy.SignedJointDivergenceSlope

/-! # The actual joined-slope multiplier in the global Bianchi integral -/
noncomputable section
open Bundle Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators Matrix Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual compact multiplier λθ satisfies the weak Bianchi bound for
EVERY joint atlas D on its support, including the one used by the Yano identity.
The constant precedes the joining scale, profile, cutoffs, temperature and D. -/
theorem original_joined_slope_bianchi_integral_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {K : ℝ} (hK : 0 ≤ K) (α : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop,
      let ρ := 1 / Real.sqrt P
      let δ := 1 / (Real.sqrt P) ^ 3
      ∃ F₀ : ℝ, 11 ≤ F₀ ∧ ∀ F ≥ F₀ + 1, ∀ J : ℝ → ℝ, SignedJoiningProfile ρ J →
        ∀ A : ℝ, 0 ≤ A → A ≤ K * P → ∀ ε ∈ Ioc 0 δ,
        ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (∀ s, 0 ≤ h s) →
        ∀ η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, HasCompactSupport (η : M → ℝ) → (∀ x, 0 ≤ η x) →
          let S := metricScalarAt g
          let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
          let L := fun y => η y * h (S y) * Real.smoothTransition (4 - S y) *
            Real.smoothTransition (f y - F)
          let M₁ := fun y => L y * signedJoinedSlope (μ y) (S y / 2) P A α ρ δ ε J
          ∃ m : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, (m : M → ℝ) = M₁ ∧ HasCompactSupport (m : M → ℝ) ∧
            ∀ k : ℝ, Nonempty (SignedJointDivergenceData g f (tsupport M₁) k) ∧
              ∀ D : SignedJointDivergenceData g f (tsupport M₁) k, ∀ T : ℝ,
              |∫ x, m x * gaussianWeight (f : M → ℝ) T x *
                covDiv0SField g D.lowerTensor x ![D.test x]
                ∂(riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)| ≤
              C * ∫ x, gaussianWeight (f : M → ℝ) T x * (μ x 2 - μ x 1) *
                (m x + Real.sqrt (normGradSqFun g m x) * Real.sqrt (normGradSqFun g D.w x))
                ∂(riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) := by
  obtain ⟨C,δ₀,hC,hδ₀,hbound⟩ := original_inner_joint_bianchi_integral_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  have hρlim : Tendsto (fun P : ℝ => 1 / Real.sqrt P) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using
      tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hdlim : Tendsto (fun P : ℝ => 1 / (Real.sqrt P) ^ 3) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow,zero_pow (by decide : 3 ≠ 0)] using hρlim.pow 3
  have hdsmall : ∀ᶠ P : ℝ in atTop, 1 / (Real.sqrt P) ^ 3 < δ₀ :=
    hdlim.eventually (gt_mem_nhds hδ₀)
  refine ⟨C,hC,?_⟩
  filter_upwards [original_compact_joint_divergence_test_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol hK α,hdsmall,eventually_ge_atTop (1 : ℝ)] with P hgeo hsmall hP
  intro ρ δ
  have hsqrt : 0 < Real.sqrt P := Real.sqrt_pos.mpr (by linarith)
  have hδ : δ ∈ Ioc 0 δ₀ := ⟨by dsimp [δ]; positivity,hsmall.le⟩
  obtain ⟨FB,hFB,hB⟩ := hbound δ hδ
  obtain ⟨FG,hFG,hG⟩ := hgeo
  refine ⟨max FB FG,hFB.trans (le_max_left _ _),?_⟩
  intro F hF J hJ A hA hAK ε hε h hh hpos η hη hηpos S μ L M₁
  have hFGF : FG + 1 ≤ F := by linarith only [hF,le_max_right FB FG]
  obtain ⟨hc,hm,hband,hdata⟩ := hG F hFGF J hJ A hA hAK ε hε h hh η hη
  let m : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨M₁,hc⟩
  have hmpos (x : M) : 0 ≤ m x := by
    have hθ : 0 ≤ signedJoinedSlope (μ x) (S x / 2) P A α ρ δ ε J := by
      dsimp only [signedJoinedSlope]
      split_ifs
      · exact (signed_ramp_bounds (show 0 < ρ / 4 by dsimp [ρ]; positivity)
          hJ.convex (hJ.smooth.differentiable (by simp)) hJ.left_zero hJ.right_id _).1
      · exact le_rfl
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hηpos x) (hpos _))
      (Real.smoothTransition.nonneg _)) (Real.smoothTransition.nonneg _)) hθ
  refine ⟨m,rfl,hm,?_⟩
  intro k
  refine ⟨hdata k,?_⟩
  intro D T
  apply hB (tsupport M₁) k D m T hm hmpos (fun _ hx => hx)
  intro x hx
  have hb := hband x hx
  refine ⟨?_,hb.2.1.trans (by norm_num),?_⟩
  · exact (le_max_left _ _).trans ((by linarith : max FB FG ≤ F).trans hb.1)
  · exact hb.2.2.1.trans (by nlinarith only [hδ.1])

end RicciFlow.VolumeDichotomy
