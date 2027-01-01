/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedRegularizedCorrectionSmooth
import RicciFlow.VolumeDichotomy.SignedUniversalRamp
import RicciFlow.VolumeDichotomy.SignedGlobalLipschitz
import RicciFlow.VolumeDichotomy.SignedGaussianCutoffLimit

/-! # Regularity, support and compact testing for an arbitrary admissible joining profile -/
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

/-- One size constant works at every sufficiently large scale, for every larger
potential cutoff, every smooth joining profile with the prescribed tails, and all
allowed coefficients. The regularized weights are globally smooth through lower
eigenvalue ties. The same cutoff and profile work in both Gaussian limits. -/
theorem original_signed_regularized_family_for_every_ramp
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0) (hLW : LiWangMomentStatement g f)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {K : ℝ} (hK : 0 ≤ K) (α : ℝ)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hpos : ∀ s, 0 ≤ h s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop,
      let ρ := 1/Real.sqrt P
      let δ := 1/(Real.sqrt P)^3
      ∃ F₀ : ℝ, ∀ F ≥ F₀, ∀ J : ℝ → ℝ, SignedJoiningProfile ρ J →
        ∀ A : ℝ, 0 ≤ A → A ≤ K*P →
          let V := signedGlobalCorrection g f h J P A α ρ δ F
          RiemannianLocallyLipschitz g (V 0) ∧
          (∀ ε ∈ Ioc 0 δ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (V ε)) ∧
          (∀ ε ∈ Icc 0 δ, ∀ x, 0 ≤ V ε x ∧ V ε x ≤ C*ρ) ∧
          (Function.support (V 0) ⊆ {x | metricScalarAt g x ≤ 4}) ∧
          ∀ T ≥ (1:ℝ), ∀ D R : ℝ,
            let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
            let ψ := fun l : ℕ => gaussianRadialSmoothTest f gaussianExhaustionCutoff
              gaussianExhaustionCutoff.contDiff T (l+1 : ℕ)
            (∀ ε ∈ Ioc 0 δ, ∀ᶠ l : ℕ in atTop,
              (∫ x, V ε x * calibrationAdjoint g f (ψ l) x ∂μ) ≤ D + R*ε) →
              transposePairing μ (f : M → ℝ) (metricScalarAt g) (V 0) T ≤ D := by
  obtain ⟨M₀,hM₀⟩ := isCompact_Icc.bddAbove_image (α := ℝ)
    (hh.continuous.continuousOn : ContinuousOn h (Icc 0 4))
  let B := max 1 M₀
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨m,hm,hS⟩ := scalar_lower_bound_of_zero_avr_at_center hn hdim hzero κ
    hcompare hreg hexclude
  obtain ⟨b,Fb,hb₀,_,hfloor⟩ := original_intrinsic_top_gap_floor_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  refine ⟨5*B,by positivity,?_⟩
  filter_upwards [original_signed_exterior_bounds_for_every_ramp hn hdim hzero κ hcompare
    hreg hexclude hvol hK α,eventually_gt_atTop (4:ℝ)] with P hP hp
  intro ρ δ
  obtain ⟨Fc,hFc,hc⟩ := hP
  refine ⟨max Fc Fb+1,?_⟩
  intro F hF J hprofile A hA hAK V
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
  have hz (ε : ℝ) (x : M) (hbad : 4 ≤ metricScalarAt g x ∨ f x ≤ F) : V ε x = 0 :=
    signedGlobalCorrection_eq_zero _ _ _ _ _ _ _ _ _ _ _ x hbad
  have hb (ε : ℝ) (hε : ε ∈ Icc 0 δ) (x : M) : 0 ≤ V ε x ∧ V ε x ≤ 5*B*ρ := by
    by_cases hx : metricScalarAt g x < 4 ∧ F < f x
    · let S := metricScalarAt g x
      have hd := (hsize x (by linarith only [hFc',hx.2]) (by linarith only [hx.1]) A hA hAK ε hε).1
      have hbS : h S ≤ B := (hM₀ ⟨S,⟨normalizedGradientRicciSoliton_scalar_nonneg hn x,
        hx.1.le⟩,rfl⟩).trans (le_max_right _ _)
      have hχ : h S*Real.smoothTransition (4-S) ≤ B :=
        (mul_le_of_le_one_right (hpos _) (Real.smoothTransition.le_one _)).trans hbS
      have hχ0 := mul_nonneg (hpos S) (Real.smoothTransition.nonneg (4-S))
      have hcoef := (mul_le_of_le_one_right hχ0 (Real.smoothTransition.le_one (f x-F))).trans hχ
      exact ⟨mul_nonneg (mul_nonneg hχ0 (Real.smoothTransition.nonneg _)) hd.1,
        (mul_le_mul hcoef hd.2 hd.1 hB.le).trans_eq (by ring)⟩
    · have hbad : 4 ≤ metricScalarAt g x ∨ f x ≤ F := by
        by_cases hs : 4 ≤ metricScalarAt g x
        · exact Or.inl hs
        · exact Or.inr (le_of_not_gt fun hf => hx ⟨lt_of_not_ge hs,hf⟩)
      rw [hz ε x hbad]
      exact ⟨le_rfl,by positivity⟩
  have hFplus : F-1+1 = F := by ring
  have hLip : RiemannianLocallyLipschitz g (V 0) := by
    dsimp only [V]
    rw [← hFplus]
    apply signedGlobalCorrection_riemannianLocallyLipschitz hn hdim hh hJ P A α ρ hδ hF11
    intro x hf hs
    obtain ⟨_,ha,hw,_,_⟩ := hfloor x (hFb'.trans hf) hs
    exact ⟨by linarith only [ha,hb₀],by linarith only [hw,hb₀],
      (hsize x (hFc'.trans hf) hs A hA hAK 0 ⟨le_rfl,hδ.le⟩).2⟩
  have hsm (ε : ℝ) (hε : ε ∈ Ioc 0 δ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (V ε) := by
    dsimp only [V]
    rw [← hFplus]
    apply signedGlobalCorrection_contMDiff hn hdim hh hJ P A α ρ hδ hF11 hε.1
    intro x hf hs
    obtain ⟨_,ha,hw,_,hgap⟩ := hfloor x (hFb'.trans hf) hs
    refine ⟨by linarith only [ha,hb₀],by linarith only [hw,hb₀],fun hz => ?_,
      (hsize x (hFc'.trans hf) hs A hA hAK ε ⟨hε.1.le,hε.2⟩).2⟩
    have h := (hgap (hz.le.trans hsmall)).1
    linarith only [h,hb₀]
  refine ⟨hLip,hsm,hb,?_,?_⟩
  · intro x hx
    exact le_of_not_gt fun hs => hx (hz 0 x (Or.inl hs.le))
  · intro T hT D R μ ψ hcompact
    exact signedGlobalCorrection_pairing_le_of_compact_estimates hn hLW hdim hm hS hh.continuous
      hJ.continuous P A α ρ F hδ hT (5*B*ρ) D R (fun ε hε x => by
        have h := hb ε ⟨hε.1.le,hε.2⟩ x
        rw [abs_of_nonneg h.1]
        exact h.2) hcompact

end RicciFlow.VolumeDichotomy
