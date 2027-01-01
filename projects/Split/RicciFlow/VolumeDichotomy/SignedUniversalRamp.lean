/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedExteriorJoinRamp
import RicciFlow.VolumeDichotomy.SignedIntrinsicExteriorExcess

/-! # Uniform exterior control for any manuscript joining ramp -/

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

/-- The scalar conditions used for the geometric size and joining argument.
Every smooth convex ramp with the prescribed affine tails meets these bounds. -/
structure SignedJoiningProfile (ρ : ℝ) (J : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ J
  convex : ConvexOn ℝ univ J
  left_zero : ∀ s ≤ -(ρ/4), J s = 0
  right_id : ∀ s ≥ ρ/4, J s = s

/-- The ramp estimates used by the size and gluing argument follow from its two
affine tails and convexity. No separate size bound is required in the interface. -/
theorem SignedJoiningProfile.size {ρ : ℝ} {J : ℝ → ℝ} (h : SignedJoiningProfile ρ J)
    (hρ : 0 < ρ) (s : ℝ) : 0 ≤ J s ∧ J s ≤ max s 0+ρ/4 := by
  have hb := signed_ramp_bounds (show 0 < ρ/4 by positivity) h.convex
    (h.smooth.differentiable (by simp)) h.left_zero h.right_id s
  exact ⟨(le_max_right _ _).trans hb.2.2.2.2.1,hb.2.2.2.2.2⟩

/-- The geometric threshold can be taken before the choice of ramp. Hence the ramp
and inner cutoff supplied by the compact dissipation proof may be used unchanged for
the size, regularity and limiting-pairing arguments. -/
theorem original_signed_exterior_bounds_for_every_ramp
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
      ∃ F : ℝ, 11 ≤ F ∧ ∀ J : ℝ → ℝ, SignedJoiningProfile ρ J →
        ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
          let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
          ∀ A : ℝ, 0 ≤ A → A ≤ K*P → ∀ ε ∈ Icc 0 δ,
          let D := signedJoinedExcess μ (metricScalarAt g x/2) P A α ρ δ ε J
          D ∈ Icc 0 (5*ρ) ∧ (3*δ ≤ (μ 1+μ 2)/μ 0 → D = 0) := by
  obtain ⟨P₀,_,hgeom⟩ := original_signed_join_collar_of_zero_avr hn hdim hzero κ hcompare
    hreg hexclude hvol hK α
  filter_upwards [eventually_ge_atTop P₀,eventually_gt_atTop (1:ℝ)] with N hN hlarge
  intro ρ δ
  have hNpos : 0 < N := zero_lt_one.trans hlarge
  have ht : 1 < Real.sqrt N := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hlarge
  have hscale : N*δ = ρ := by
    change N*(1/(Real.sqrt N)^3) = 1/Real.sqrt N
    have hs := Real.sq_sqrt hNpos.le
    field_simp [show Real.sqrt N ≠ 0 from (zero_lt_one.trans ht).ne']
    nlinarith only [hs]
  have hδ₀ : 0 < δ := by dsimp only [δ]; positivity
  have hρ₁ : ρ ≤ 1 := (div_le_iff₀ (zero_lt_one.trans ht)).mpr (by simpa using ht.le)
  obtain ⟨F,hF,hx⟩ := hgeom N hN δ hδ₀ (hscale ▸ hρ₁)
  refine ⟨F,hF,?_⟩
  intro J hprofile
  have hJ := hprofile.smooth.continuous
  have hleft := hprofile.left_zero
  have hsize := hprofile.size (show 0 < ρ by dsimp only [ρ]; positivity)
  intro x hfx hS μ A hA hAK ε hε D
  obtain ⟨v,ν,hv,hON,hd,hu,hz,hrows⟩ := hx x hfx hS
  have he : μ = ν := signedPrincipalSpectrum_eq g x _ v ν hv hON hd hu hz
  let U := fun e => signedJoinedExcess μ (metricScalarAt g x/2) N A α ρ δ e J
  have hU : Continuous U := signedJoinedExcess_continuous_in_epsilon _ _ _ _ _ _ _ hJ
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  by_cases hcut : (μ 1+μ 2)/μ 0 < 4*δ
  · have hb (e : ℝ) (heps : e ∈ Ioc 0 δ) : U e ∈ Icc 0 (5*ρ) ∧
        (3*δ ≤ (μ 1+μ 2)/μ 0 → U e = 0) := by
      have hh := hrows (he ▸ hcut.le) e heps.1 heps.2 A hA hAK
      obtain ⟨hgap,_,hjoin⟩ := hh
      rw [hscale] at hjoin
      obtain ⟨hcoll,hpos,hub⟩ := hjoin J hleft hsize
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
