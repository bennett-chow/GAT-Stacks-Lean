/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedIntrinsicSpectrumRegularity
import RicciFlow.VolumeDichotomy.SignedGlobalCorrection
import RicciFlow.VolumeDichotomy.SignedRegularizationLimit

/-! # Measurability and Gaussian testing of the actual global correction -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The intrinsic ordered values are Borel measurable. At a critical point of the
potential the unit normal vanishes and the definition gives the zero triple. -/
theorem signedPrincipalSpectrum_measurable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hdim : Module.finrank ℝ E = 4) (k : Fin 3) :
    Measurable (fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y) k) := by
  let U := {y | 0 < normGradSqFun g f y}
  have hu : IsOpen U := isOpen_lt continuous_const (normGradSqFun_continuous g f.contMDiff)
  apply measurable_of_restrict_of_restrict_compl hu.measurableSet
  · exact (continuousOn_iff_continuous_domRestrict.mp (fun y (hy : y ∈ U) =>
      (signedPrincipalSpectrum_continuousAt g f hdim hy k).continuousWithinAt)).measurable
  · have he : Uᶜ.domRestrict (fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y) k)
        = fun _ => 0 := by
      funext y
      have hle : normGradSqFun g f y ≤ 0 := le_of_not_gt y.2
      have h0 : potentialUnitNormal g f y = 0 := by
        simp only [potentialUnitNormal,Real.sqrt_eq_zero'.mpr hle,inv_zero,zero_smul]
      have hspec : signedPrincipalSpectrum g y (0 : TangentSpace 𝓘(ℝ, E) (y:M)) = 0 := by
        unfold signedPrincipalSpectrum
        split
        next h =>
          obtain ⟨μ,b,hb,hON,_⟩ := h
          have hh := hON 0 0
          simp [hb] at hh
        next => rfl
      simp only [Set.domRestrict,h0,hspec,Pi.zero_apply]
    rw [he]
    exact measurable_const

/-- Each actual correction, with any regularization parameter, is Borel measurable. -/
theorem signedGlobalCorrection_measurable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hdim : Module.finrank ℝ E = 4)
    {h J : ℝ → ℝ} (hh : Continuous h) (hJ : Continuous J) (N A α ρ δ F ε : ℝ) :
    Measurable (signedGlobalCorrection g f h J N A α ρ δ F ε) := by
  have hs : Measurable (metricScalarAt g) := (metricScalar_smooth g).continuous.measurable
  have hf : Measurable (f : M → ℝ) := f.contMDiff.continuous.measurable
  have hm := signedPrincipalSpectrum_measurable g f hdim
  have ht := Real.smoothTransition.continuous.measurable
  unfold signedGlobalCorrection signedJoinedExcess
  dsimp only
  apply Measurable.mul
  · exact ((hh.measurable.comp hs).mul (ht.comp (measurable_const.sub hs))).mul
      (ht.comp (hf.sub measurable_const))
  · apply Measurable.ite (measurableSet_lt (((hm 1).add (hm 2)).div (hm 0)) measurable_const)
    · apply Measurable.mul (hs.div_const 2)
      apply hJ.measurable.comp
      fun_prop
    · exact measurable_const

variable [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]

/-- For the geometric ramp and cutoff, every sequence of regularizers tending to
zero inside the admissible interval converges in the original Gaussian transpose
pairing. The same constant bounds all regularizers and all truncation times. -/
theorem original_signed_global_correction_pairing_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0) (hLW : LiWangMomentStatement g f)
    {m : ℝ} (hm : 0 < m) (hS : ∀ x, m ≤ metricScalarAt g x)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {K : ℝ} (hK : 0 ≤ K) (α : ℝ) {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (h : ℝ → ℝ) (hh : Continuous h) (hpos : ∀ s, 0 ≤ h s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop,
      let ρ := 1/Real.sqrt N
      let δ := 1/(Real.sqrt N)^3
      ∃ (J : ℝ → ℝ) (F : ℝ), ContDiff ℝ ∞ J ∧ 11 ≤ F ∧ ∀ A : ℝ, 0 ≤ A → A ≤ K*N →
        let V := signedGlobalCorrection g f h J N A α ρ δ F
        (∀ ε ∈ Icc 0 δ, ∀ x, 0 ≤ V ε x ∧ V ε x ≤ C*ρ) ∧
          ∀ (ε : ℕ → ℝ), (∀ n, ε n ∈ Icc 0 δ) → Tendsto ε atTop (𝓝 0) →
          ∀ T : ℝ, 1 ≤ T →
            let pair := transposePairing (riemannianVolumeMeasure 𝓘(ℝ, E) M g)
              (f : M → ℝ) (metricScalarAt g)
            Tendsto (fun n => pair (V (ε n)) T) atTop (𝓝 (pair (V 0) T)) := by
  obtain ⟨C,hC,hevent⟩ := original_signed_global_correction_size_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol hK α hc₂ hc₃ h hh hpos
  refine ⟨C,hC,?_⟩
  filter_upwards [hevent] with N hN
  intro ρ δ
  obtain ⟨J,F,hJ,hF,hV⟩ := hN
  refine ⟨J,F,hJ,hF,?_⟩
  intro A hA hAK V
  have hb (e : ℝ) (he : e ∈ Icc 0 δ) := (hV A hA hAK e he).1
  refine ⟨hb,?_⟩
  intro ε hε hlim T hT pair
  apply signed_transposePairing_tendsto_of_bounded_weights hn hLW hm hS hT _ _
    (fun n => (signedGlobalCorrection_measurable g f hdim hh hJ.continuous
      N A α ρ δ F (ε n)).aestronglyMeasurable) (C := C*ρ)
  · intro n x
    rw [abs_of_nonneg (hb _ (hε n) x).1]
    exact (hb _ (hε n) x).2
  · intro x
    exact (signedGlobalCorrection_continuous_in_epsilon g f h hJ.continuous N A α ρ δ F x
      ).continuousAt.tendsto.comp hlim

end RicciFlow.VolumeDichotomy
