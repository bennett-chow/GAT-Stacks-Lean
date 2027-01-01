/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedRegularizedCorrectionSmooth
import RicciFlow.VolumeDichotomy.SignedUniversalRamp
import RicciFlow.VolumeDichotomy.SignedBufferedPrimitive

/-! # Uniform smooth buffered primitives for all positive regularizers -/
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

/-- For arbitrary admissible profiles and all sufficiently remote potential cutoffs,
the buffered primitive is globally smooth and bounded by 5ρ on the whole manifold.
The same threshold works for every positive regularizer down to zero. -/
theorem original_signed_buffered_primitive_for_every_ramp
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {K : ℝ} (hK : 0 ≤ K) (α : ℝ)
    : ∀ᶠ P : ℝ in atTop,
      let ρ := 1/Real.sqrt P
      let δ := 1/(Real.sqrt P)^3
      ∃ F₀ : ℝ, 11 ≤ F₀ ∧ ∀ F ≥ F₀, ∀ J : ℝ → ℝ, SignedJoiningProfile ρ J →
        ∀ A : ℝ, 0 ≤ A → A ≤ K*P → ∀ ε ∈ Ioc 0 δ,
          let U := signedBufferedPrimitive g f J P A α ρ δ F ε
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ U ∧ ∀ x, U x ∈ Icc 0 (5*ρ) := by
  obtain ⟨b,Fb,hb₀,_,hfloor⟩ := original_intrinsic_top_gap_floor_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  filter_upwards [original_signed_exterior_bounds_for_every_ramp hn hdim hzero κ hcompare
    hreg hexclude hvol hK α,eventually_gt_atTop (4:ℝ)] with P hP hp
  intro ρ δ
  obtain ⟨Fc,hFc,hc⟩ := hP
  refine ⟨max Fc Fb+1,by linarith only [hFc,le_max_left Fc Fb],?_⟩
  intro F hF J hprofile A hA hAK ε hε U
  have hFc' : Fc ≤ F-1 := by linarith only [le_max_left Fc Fb,hF]
  have hFb' : Fb ≤ F-1 := by linarith only [le_max_right Fc Fb,hF]
  have hF11 : 11 ≤ F-1 := hFc.trans hFc'
  have hsqrt : 2 < Real.sqrt P := (Real.lt_sqrt (by norm_num)).2 (by linarith only [hp])
  have hpow : 8 < (Real.sqrt P)^3 := by
    calc 8 = (2:ℝ)^3 := by norm_num
         _ < (Real.sqrt P)^3 := pow_lt_pow_left₀ hsqrt (by norm_num) (by decide)
  have hsmall : 4*δ ≤ 1/2 := by
    change 4*(1/(Real.sqrt P)^3) ≤ 1/2
    rw [mul_one_div,div_le_iff₀ (by positivity : 0 < (Real.sqrt P)^3)]
    linarith only [hpow]
  have hsize := hc J hprofile
  have hJ := hprofile.smooth
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let S := metricScalarAt g
  let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
  let D := fun y => signedJoinedExcess (μ y) (S y/2) P A α ρ δ ε J
  have hdata (y : M) (hy : F-1 ≤ f y) (hs : S y ≤ 5) :=
    hsize y (hFc'.trans hy) hs A hA hAK ε ⟨hε.1.le,hε.2⟩
  have hzero (y : M) (he : (19:ℝ)/4 ≤ S y ∨ f y ≤ F) : U y = 0 := by
    rcases he with hs | hf
    · simp only [U,signedBufferedPrimitive,Real.smoothTransition.zero_of_nonpos
        (show 2*((19:ℝ)/4-metricScalarAt g y) ≤ 0 by linarith only [hs]),zero_mul]
    · simp only [U,signedBufferedPrimitive,Real.smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr hf),mul_zero,zero_mul]
  have hs := (metricScalar_smooth g).continuous
  have hf := f.contMDiff.continuous
  constructor
  · intro x
    by_cases hbad : (19:ℝ)/4 < S x ∨ f x < F
    · apply contMDiffAt_const.congr_of_eventuallyEq
      rcases hbad with hx | hx
      · exact (hs.continuousAt.eventually (lt_mem_nhds hx)).mono fun y hy => hzero y (Or.inl hy.le)
      · exact (hf.continuousAt.eventually (gt_mem_nhds hx)).mono fun y hy => hzero y (Or.inr hy.le)
    push Not at hbad
    have hfx : F-1 < f x := by linarith only [hbad.2]
    have hS : S x < 5 := by linarith only [hbad.1]
    obtain ⟨hpot,ha,hw,_,hgap⟩ := hfloor x (hFb'.trans hfx.le) hS.le
    have hD : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ D x :=
      signedJoinedExcess_contMDiffAt_on_band g f hdim hJ P A α ρ hδ hε.1 hpot
        (ne_of_gt (by linarith only [ha,hb₀])) (ne_of_gt (by linarith only [hw,hb₀]))
        (fun h => by have hg := (hgap (h.le.trans hsmall)).1; linarith only [hg,hb₀]) (by
          filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hfx),
            hs.continuousAt.eventually (gt_mem_nhds hS)] with y hy hys
          exact (hdata y hy.le hys.le).2)
    have hχ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Real.smoothTransition : ℝ → ℝ) :=
      Real.smoothTransition.contDiff.contMDiff
    exact ((hχ.contMDiffAt.comp x (contMDiffAt_const.mul
      (contMDiffAt_const.sub (metricScalar_smooth g).contMDiffAt))).mul
      (hχ.contMDiffAt.comp x (f.contMDiff.contMDiffAt.sub contMDiffAt_const))).mul hD
  · intro x
    by_cases he : (19:ℝ)/4 ≤ S x ∨ f x ≤ F
    · rw [hzero x he]
      exact ⟨le_rfl,by positivity⟩
    push Not at he
    have hd := (hdata x (by linarith only [he.2]) (by linarith only [he.1])).1
    have h₁ := Real.smoothTransition.nonneg (2*((19:ℝ)/4-S x))
    have h₂ := Real.smoothTransition.nonneg (f x-F)
    have hb := (mul_le_of_le_one_right h₁ (Real.smoothTransition.le_one (f x-F))).trans
      (Real.smoothTransition.le_one _)
    exact ⟨mul_nonneg (mul_nonneg h₁ h₂) hd.1,
      (mul_le_of_le_one_left hd.1 hb).trans hd.2⟩

end RicciFlow.VolumeDichotomy
