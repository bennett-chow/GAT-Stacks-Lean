/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedExteriorJoinRamp
import RicciFlow.VolumeDichotomy.SignedIntrinsicSpectrum

/-! # The frame-independent joined excess and its bounds at zero regularization -/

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

/-- On each side of the joining cutoff the excess is continuous in the regularizing
parameter down to zero. This argument permits an arbitrary multiplicity below the top. -/
theorem signedJoinedExcess_continuous_in_epsilon (μ : Fin 3 → ℝ)
    (a N A α ρ δ : ℝ) {J : ℝ → ℝ} (hJ : Continuous J) :
    Continuous (fun ε => signedJoinedExcess μ a N A α ρ δ ε J) := by
  by_cases h : (μ 1+μ 2)/μ 0 < 4*δ
  · simp only [signedJoinedExcess,h,ite_true]
    fun_prop
  · simp only [signedJoinedExcess,h,ite_false]
    exact continuous_const

/-- The intrinsic true curvature correction obeys the same uniform bound and
vanishes on the entire joining collar, for every sufficiently large N. The estimate
includes zero regularization and all spectra outside the simple-top patch. -/
theorem original_signed_intrinsic_joined_excess_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {K : ℝ} (hK : 0 ≤ K) (α : ℝ) {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    ∀ᶠ N : ℝ in atTop,
      let ρ := 1 / Real.sqrt N
      let δ := 1 / (Real.sqrt N)^3
      ∃ (J : ℝ → ℝ) (F : ℝ), ContDiff ℝ ∞ J ∧ ConvexOn ℝ univ J ∧
        (∀ s ≥ ρ/4, J s = s) ∧ (∀ s ≤ -(ρ/4), J s = 0) ∧
        (∀ s, 0 ≤ deriv J s ∧ deriv J s ≤ 1 ∧ 0 ≤ J s - s * deriv J s ∧
          J s - s * deriv J s ≤ ρ/4 ∧
          deriv (deriv J) s ≤ c₂*N*deriv J s + c₃*δ*(1-deriv J s)) ∧
        11 ≤ F ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
          let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
          ∀ A : ℝ, 0 ≤ A → A ≤ K*N → ∀ ε ∈ Icc 0 δ,
          let D := signedJoinedExcess μ (metricScalarAt g x/2) N A α ρ δ ε J
          D ∈ Icc 0 (5*ρ) ∧ (3*δ ≤ (μ 1+μ 2)/μ 0 → D = 0) := by
  filter_upwards [original_signed_joined_ramp_of_zero_avr hn hdim hzero κ hcompare
    hreg hexclude hvol hK α hc₂ hc₃,eventually_gt_atTop (0:ℝ)] with N hN hNpos
  intro ρ δ
  obtain ⟨J,F,hJ,hcv,hr,hl,hder,hF,hx⟩ := hN
  refine ⟨J,F,hJ,hcv,hr,hl,hder,hF,?_⟩
  intro x hfx hS μ A hA hAK ε hε D
  obtain ⟨v,ν,hv,hON,hd,hu,hz,hrows⟩ := hx x hfx hS
  have he : μ = ν := signedPrincipalSpectrum_eq g x _ v ν hv hON hd hu hz
  let U := fun e => signedJoinedExcess μ (metricScalarAt g x/2) N A α ρ δ e J
  have hU : Continuous U := signedJoinedExcess_continuous_in_epsilon _ _ _ _ _ _ _ hJ.continuous
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  by_cases hcut : (μ 1+μ 2)/μ 0 < 4*δ
  · have hb (e : ℝ) (heps : e ∈ Ioc 0 δ) : U e ∈ Icc 0 (5*ρ) ∧
        (3*δ ≤ (μ 1+μ 2)/μ 0 → U e = 0) := by
      have hh := hrows (he ▸ hcut.le) e heps.1 heps.2 A hA hAK
      obtain ⟨hgap,_,hcoll,hpos,hub⟩ := hh
      rw [hd,regularizedLowerBlockGap_eq_ordered ν hu hgap] at hcoll hpos hub
      have hcut' : (ν 1+ν 2)/ν 0 < 4*δ := he ▸ hcut
      simp only [U,signedJoinedExcess,he,hcut',ite_true]
      exact ⟨⟨hpos,hub⟩,fun h => by have hh := hcoll h; linarith only [hh]⟩
    have hcl : Icc 0 δ ⊆ U ⁻¹' Icc 0 (5*ρ) := by
      rw [← closure_Ioc hδ.ne]
      exact closure_minimal (fun e h => (hb e h).1) (isClosed_Icc.preimage hU)
    refine ⟨hcl hε,?_⟩
    intro hcoll
    have hcl' : Icc 0 δ ⊆ U ⁻¹' {0} := by
      rw [← closure_Ioc hδ.ne]
      exact closure_minimal (fun e h => (hb e h).2 hcoll) (isClosed_singleton.preimage hU)
    exact hcl' hε
  · change D ∈ Icc 0 (5*ρ) ∧ (3*δ ≤ (μ 1+μ 2)/μ 0 → D = 0)
    have hzer : D = 0 := by simp [D,signedJoinedExcess,hcut]
    rw [hzer]
    exact ⟨⟨le_rfl,mul_nonneg (by norm_num : (0:ℝ) ≤ 5) hρ⟩,fun _ => rfl⟩

end RicciFlow.VolumeDichotomy
