/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedCorrectionGerm

/-! # A globally locally Lipschitz correction across the joining and support boundaries -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The geometric zero collar glues the inner Lipschitz function to zero. Moving the
inner potential cutoff one unit beyond the controlled region covers its boundary. -/
theorem signedGlobalCorrection_riemannianLocallyLipschitz
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {h J : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hJ : ContDiff ℝ ∞ J)
    (P A α ρ : ℝ) {δ F : ℝ} (hδ : 0 < δ) (hF : 11 ≤ F)
    (hgeom : ∀ y, F ≤ f y → metricScalarAt g y ≤ 5 →
      let μ := signedPrincipalSpectrum g y (potentialUnitNormal g f y)
      0 < metricScalarAt g y ∧ 0 < μ 0 ∧ (3 * δ ≤ (μ 1 + μ 2) / μ 0 →
        signedJoinedExcess μ (metricScalarAt g y / 2) P A α ρ δ 0 J = 0)) :
    RiemannianLocallyLipschitz g (signedGlobalCorrection g f h J P A α ρ δ (F+1) 0) := by
  intro x
  let V := signedGlobalCorrection g f h J P A α ρ δ (F+1) 0
  have hconstant (hz : ∀ᶠ y in 𝓝 x, V y = 0) :
      ∃ (K : ℝ≥0), ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
        edist (V y) (V z) ≤ (K:ℝ≥0∞)*riemannianEDistOf g y z := by
    refine ⟨0,{y | V y = 0},hz,?_⟩
    intro y hy z hz'
    simp only [show V y = 0 from hy,show V z = 0 from hz',edist_self,zero_le]
  have hs := (metricScalar_smooth g).continuous.continuousAt (x := x)
  have hf := f.contMDiff.continuous.continuousAt (x := x)
  by_cases hS : 4 < metricScalarAt g x
  · apply hconstant
    filter_upwards [hs.eventually (lt_mem_nhds hS)] with y hy
    exact signedGlobalCorrection_eq_zero _ _ _ _ _ _ _ _ _ _ _ y (Or.inl hy.le)
  by_cases hfx : f x < F+1
  · apply hconstant
    filter_upwards [hf.eventually (gt_mem_nhds hfx)] with y hy
    exact signedGlobalCorrection_eq_zero _ _ _ _ _ _ _ _ _ _ _ y (Or.inr hy.le)
  have hs5 : metricScalarAt g x < 5 := by linarith only [le_of_not_gt hS]
  have hxF : F < f x := by linarith only [le_of_not_gt hfx]
  have hp : 0 < normGradSqFun g f x := by linarith only [hn.2.2 x,hs5,hxF,hF]
  let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
  have hg := hgeom x hxF.le hs5.le
  by_cases hb : (μ x 1+μ x 2)/μ x 0 < 4*δ
  · exact signedGlobalCorrection_inner_lipschitz_at g f hdim hh hJ P A α ρ δ (F+1) hp
      hg.1.ne' hg.2.1.ne' hb
  · have hμ := signedPrincipalSpectrum_continuousAt g f hdim hp
    have hd := ((hμ 1).add (hμ 2)).div (hμ 0) hg.2.1.ne'
    have hstrict : 3*δ < (μ x 1+μ x 2)/μ x 0 := by linarith only [le_of_not_gt hb,hδ]
    apply hconstant
    filter_upwards [hs.eventually (gt_mem_nhds hs5),hf.eventually (lt_mem_nhds hxF),
      hd.eventually (lt_mem_nhds hstrict)] with y hyS hyF hyr
    have he := (hgeom y hyF.le hyS.le).2.2 hyr.le
    simp only [V,signedGlobalCorrection,he,mul_zero]

variable [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]

/-- For the geometrically chosen ramp and a single potential cutoff, the actual
zero-regularization correction is locally Lipschitz on the entire shrinker.
Both constants are chosen before the coefficient A and independent of T. -/
theorem original_signed_global_lipschitz_correction_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {K : ℝ} (hK : 0 ≤ K) (α : ℝ) {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ∀ᶠ P : ℝ in atTop,
      let ρ := 1/Real.sqrt P
      let δ := 1/(Real.sqrt P)^3
      ∃ (J : ℝ → ℝ) (F : ℝ), ContDiff ℝ ∞ J ∧ 11 ≤ F ∧
        (∀ y, F-1 ≤ f y → metricScalarAt g y ≤ 5 → ∀ A : ℝ, 0 ≤ A → A ≤ K*P →
          ∀ ε ∈ Icc 0 δ, let μ := signedPrincipalSpectrum g y (potentialUnitNormal g f y)
          signedJoinedExcess μ (metricScalarAt g y/2) P A α ρ δ ε J ∈ Icc 0 (5*ρ)) ∧
        ∀ A : ℝ, 0 ≤ A → A ≤ K*P →
          RiemannianLocallyLipschitz g (signedGlobalCorrection g f h J P A α ρ δ F 0) := by
  obtain ⟨m,hm,hdata⟩ := original_signed_join_spectral_data_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  obtain ⟨F₁,hF₁,hfloor⟩ := hdata 1 one_pos le_rfl
  filter_upwards [original_signed_intrinsic_joined_excess_of_zero_avr hn hdim hzero κ hcompare
    hreg hexclude hvol hK α hc₂ hc₃,eventually_gt_atTop (0:ℝ)] with P hP hp
  intro ρ δ
  obtain ⟨J,F₂,hJ,_,_,_,_,_,hgeom⟩ := hP
  let F := max F₁ F₂
  have hF : 11 ≤ F := hF₁.trans (le_max_left _ _)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨J,F+1,hJ,by linarith only [hF],?_,?_⟩
  · intro y hy hs A hA hAK ε hε
    exact (hgeom y ((le_max_right F₁ F₂).trans (by linarith only [hy] : F ≤ f y))
      hs A hA hAK ε hε).1
  · intro A hA hAK
    apply signedGlobalCorrection_riemannianLocallyLipschitz hn hdim hh hJ P A α ρ hδ hF
    intro y hy hs μ
    obtain ⟨v,ν,hv,hON,hd,hu,hz,hs0,hw,_⟩ := hfloor y ((le_max_left F₁ F₂).trans hy) hs
    have he : μ = ν := signedPrincipalSpectrum_eq g y _ v ν hv hON hd hu hz
    exact ⟨by linarith only [hs0,hm],he ▸ hm.trans_le hw,
      (hgeom y ((le_max_right F₁ F₂).trans hy) hs A hA hAK 0 ⟨le_rfl,hδ.le⟩).2⟩

end RicciFlow.VolumeDichotomy
