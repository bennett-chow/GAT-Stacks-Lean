/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedExteriorJoiningData
import RicciFlow.VolumeDichotomy.SignedIntrinsicSpectrum
import RicciFlow.VolumeDichotomy.SignedScalarReactionBound

/-! # Uniform small-gap and negative scalar reaction on the active joining scale -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The shrinking ratio band gives uniform bounds on both lower eigenvalues and on
their difference. On the changing-slope part, the joining inequality for the lower
trace implies a negative scalar reaction of definite size times δ. The constants
precede δ and the exterior threshold precedes the point. -/
theorem original_signed_active_ratio_reaction_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c) :
    ∃ β δ₀ : ℝ, 0 < β ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, ∃ F : ℝ, 11 ≤ F ∧
      ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
        let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
        let b := μ 1+μ 2
        let c := μ 2-μ 1
        b/μ 0 ≤ 4*δ →
          |b| ≤ 20*δ ∧ |μ 1| ≤ 21*δ ∧ |μ 2| ≤ 21*δ ∧ 0 ≤ c ∧ c ≤ 21*δ ∧
            ((metricScalarAt g x/2)*δ/2 ≤ b →
              calibrationOperator g f (halfScalarWeight g) x ≤ -β*δ) := by
  obtain ⟨a,ha,hdata⟩ := original_signed_join_spectral_data_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  obtain ⟨Fq,C,hFq,_,hrow⟩ := original_signed_scalar_reaction_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude
  refine ⟨a^2/2,min 1 (a^2/1000),by positivity,lt_min one_pos (by positivity),?_⟩
  intro δ hδ
  have hδp := hδ.1
  have hδsmall := hδ.2.trans (min_le_right _ _)
  obtain ⟨Fs,_,hgeom⟩ := hdata δ hδp (hδ.2.trans (min_le_left _ _))
  obtain ⟨Fe,herr⟩ := eventually_atTop.1
    (eventually_signedBandError_mul_le C (η := a^2*δ/4) (by positivity))
  let F := max Fq (max Fs Fe)
  refine ⟨F,hFq.trans (le_max_left _ _),?_⟩
  intro x hf hs μ b c hr
  have hFs : Fs ≤ f x := ((le_max_left _ _).trans (le_max_right _ _)).trans hf
  have hFe : Fe ≤ f x := ((le_max_right _ _).trans (le_max_right _ _)).trans hf
  obtain ⟨v,ν,hv,hON,hd,hu,ho,hsc,hw,hcap,_,hl,hcone⟩ := hgeom x hFs hs
  have he : μ = ν := signedPrincipalSpectrum_eq g x _ v ν hv hON hd hu ho
  have hq := (hrow x ((le_max_left _ _).trans hf) hs v hON hv ν hd).trans (herr _ hFe)
  dsimp only [b,c] at hr ⊢
  rw [he] at hr ⊢
  have hratio := (div_le_iff₀ (ha.trans_le hw)).mp hr
  have hbcap : ν 1+ν 2 ≤ 20*δ := by
    nlinarith only [hratio,mul_le_mul_of_nonneg_right hcap hδp.le]
  have hc : ν 2-ν 1 ≤ 21*δ := by linarith only [hcone,hbcap]
  have hc₀ : 0 ≤ ν 2-ν 1 := sub_nonneg.mpr hu
  refine ⟨abs_le.mpr ⟨by linarith only [hl,hδp],hbcap⟩,abs_le.mpr ⟨?_,?_⟩,
    abs_le.mpr ⟨?_,?_⟩,hc₀,hc,?_⟩
  · linarith only [hl,hc,hδp]
  · linarith only [hu,hbcap,hδp]
  · linarith only [hu,hl,hδp]
  · linarith only [hc,hbcap,hδp]
  intro hactive
  have hb : a*δ/2 ≤ ν 1+ν 2 := by
    linarith only [hactive,mul_le_mul_of_nonneg_right hsc hδp.le]
  have hprod := mul_le_mul hw hb (by positivity : 0 ≤ a*δ/2) (ha.trans_le hw).le
  have hc₂ := pow_le_pow_left₀ hc₀ hc 2
  have hscale := mul_le_mul_of_nonneg_right hδsmall hδp.le
  have h := (abs_le.mp hq).2
  nlinarith only [h,hprod,hc₂,hscale,sq_nonneg (ν 1+ν 2)]

end RicciFlow.VolumeDichotomy
