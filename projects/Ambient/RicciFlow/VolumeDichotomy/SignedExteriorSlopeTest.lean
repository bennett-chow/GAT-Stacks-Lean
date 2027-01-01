/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedCompactSlope
import RicciFlow.VolumeDichotomy.SignedIntrinsicTopFloor

/-! # The actual compact multiplier for the signed dissipation estimate -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The smooth multiplier λθ used in the signed dissipation inequality. An arbitrary
compact smooth test supplies the outer cutoff. Its support lies in the actual
simple-top region, with a buffer in scalar curvature, potential and spectral ratio.
The geometric thresholds are independent of the test, ramp and regularizer. -/
theorem original_compact_joined_slope_on_exterior_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {K : ℝ} (hK : 0 ≤ K) (α : ℝ) :
    ∀ᶠ P : ℝ in atTop,
      let ρ := 1/Real.sqrt P
      let δ := 1/(Real.sqrt P)^3
      ∃ F₀ : ℝ, 11 ≤ F₀ ∧ ∀ F ≥ F₀+1, ∀ J : ℝ → ℝ, SignedJoiningProfile ρ J →
        ∀ A : ℝ, 0 ≤ A → A ≤ K*P → ∀ ε ∈ Ioc 0 δ, ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h →
        ∀ η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, HasCompactSupport (η : M → ℝ) →
          let S := metricScalarAt g
          let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
          let L := fun y => η y*h (S y)*Real.smoothTransition (4-S y)*
            Real.smoothTransition (f y-F)
          let M₁ := fun y => L y*signedJoinedSlope (μ y) (S y/2) P A α ρ δ ε J
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ M₁ ∧ HasCompactSupport M₁ ∧
            tsupport M₁ ⊆ {y | F₀ < f y ∧ S y < 5 ∧
              (μ y 1+μ y 2)/μ y 0 ≤ 3*δ ∧ μ y 2 < μ y 0} := by
  obtain ⟨m,Fg,hm,hFg,hfloor⟩ := original_intrinsic_top_gap_floor_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  have hdlim : Tendsto (fun P : ℝ => 4*(1/(Real.sqrt P)^3)) atTop (𝓝 0) := by
    have hρ : Tendsto (fun P : ℝ => 1/Real.sqrt P) atTop (𝓝 0) := by
      simpa only [one_div,Function.comp_def] using
        tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    simpa only [div_pow,one_pow,zero_pow (by decide : 3 ≠ 0),mul_zero] using
      (tendsto_const_nhds (x := (4:ℝ))).mul (hρ.pow 3)
  filter_upwards [original_signed_exterior_bounds_for_every_ramp hn hdim hzero κ hcompare
    hreg hexclude hvol hK α,eventually_gt_atTop (0:ℝ),
    hdlim.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with P he hP hsmall
  intro ρ δ
  obtain ⟨Fj,_,hjoin⟩ := he
  let F₀ := max Fg Fj
  refine ⟨F₀,hFg.trans (le_max_left _ _),?_⟩
  intro F hF J hJ A hA hAK ε hε h hh η hη S μ L M₁
  have hL : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ L :=
    (((η.contMDiff.mul (hh.contMDiff.comp (metricScalar_smooth g))).mul
      (Real.smoothTransition.contDiff.contMDiff.comp
        (contMDiff_const.sub (metricScalar_smooth g)))).mul
      (Real.smoothTransition.contDiff.contMDiff.comp (f.contMDiff.sub contMDiff_const)))
  let Lc : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨L,hL⟩
  let Ω := {y : M | F₀ < f y ∧ S y < 5}
  have ho : IsOpen Ω := (isOpen_lt continuous_const f.contMDiff.continuous).inter
    (isOpen_lt (metricScalar_smooth g).continuous continuous_const)
  have hlη : tsupport L ⊆ tsupport (η : M → ℝ) :=
    tsupport_mul_subset_left.trans (tsupport_mul_subset_left.trans tsupport_mul_subset_left)
  have hsupp : tsupport L ⊆ Ω := by
    have hs : Function.support L ⊆ {y | F ≤ f y ∧ S y ≤ 4} := by
      intro y hy
      constructor
      · by_contra! hf
        exact hy (by simp [L,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hf.le)])
      · by_contra! hS
        exact hy (by simp [L,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hS.le)])
    have hc : IsClosed {y | F ≤ f y ∧ S y ≤ 4} :=
      (isClosed_le continuous_const f.contMDiff.continuous).inter
        (isClosed_le (metricScalar_smooth g).continuous continuous_const)
    intro y hy
    have hh' := closure_minimal hs hc hy
    exact ⟨by linarith only [hh'.1,hF],by linarith only [hh'.2]⟩
  have hgeo (y : M) (hy : y ∈ Ω) := hfloor y ((le_max_left _ _).trans hy.1.le) hy.2.le
  have hw := signed_compact_joined_slope g f hdim P A α
    (show 0 < ρ by dsimp only [ρ]; positivity) (show 0 < δ by dsimp only [δ]; positivity)
    hε.1 hJ Lc (hη.of_isClosed_subset (isClosed_tsupport _) hlη) ho hsupp (by
    intro y hy
    obtain ⟨hp,hS,ht,_,hg⟩ := hgeo y hy
    refine ⟨hp,ne_of_gt (by linarith only [hS,hm]),ne_of_gt (by linarith only [ht,hm]),?_,?_⟩
    · intro hratio
      have hall := (hg (hratio.le.trans hsmall.le)).1
      linarith only [hall,hm]
    · exact (hjoin J hJ y ((le_max_right _ _).trans hy.1.le) hy.2.le A hA hAK ε
        ⟨hε.1.le,hε.2⟩).2)
  exact ⟨hw.1,hw.2.1,fun y hy => ⟨(hw.2.2 hy).1.1,(hw.2.2 hy).1.2,(hw.2.2 hy).2⟩⟩

end RicciFlow.VolumeDichotomy
