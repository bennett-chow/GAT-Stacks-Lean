/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedActiveRatioReaction
import RicciFlow.VolumeDichotomy.SignedUniversalRamp
import RicciFlow.VolumeDichotomy.SignedIntrinsicSpectrum
import RicciFlow.VolumeDichotomy.SignedScalarReactionBound

/-! # The actual scalar reaction pays for the curvature of the joining ramp -/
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

/-- A smooth convex join has nonnegative second derivative and its curved part
ends at the right affine tail. -/
theorem SignedJoiningProfile.second_derivative {ρ : ℝ} {J : ℝ → ℝ}
    (hJ : SignedJoiningProfile ρ J) (s : ℝ) :
    0 ≤ deriv (deriv J) s ∧ (deriv (deriv J) s ≠ 0 → s ≤ ρ/4) := by
  have hm := hJ.convex.monotoneOn_deriv (fun x _ => hJ.smooth.differentiable (by simp) x)
  refine ⟨(monotoneOn_univ.mp hm).deriv_nonneg,?_⟩
  intro h
  by_contra! hs
  have hlin (t : ℝ) (ht : ρ/4 < t) : deriv J t = 1 := by
    have he : J =ᶠ[𝓝 t] id := (lt_mem_nhds ht).mono fun y hy => hJ.right_id y hy.le
    rw [he.deriv_eq,deriv_id]
  have he : deriv J =ᶠ[𝓝 s] fun _ => 1 := (lt_mem_nhds hs).mono hlin
  exact h (he.deriv_eq.trans (deriv_const s (1:ℝ)))

/-- For the actual eigenvalues the same geometric constants give both the N c
bound and the strictly negative scalar reaction wherever the ramp curvature is
nonzero. All regularizers and profiles share one exterior threshold. -/
theorem original_signed_curved_ramp_reaction_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {K : ℝ} (hK : 0 ≤ K) (α : ℝ) :
    ∃ β δ₀ N₀ : ℝ, 0 < β ∧ 0 < δ₀ ∧ 1 ≤ N₀ ∧
      ∀ N ≥ N₀, ∀ δ ∈ Ioc 0 δ₀, N*δ ≤ 1 → ∃ F : ℝ, 11 ≤ F ∧
        ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
          let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
          let w := μ 0
          let b := μ 1+μ 2
          let c := μ 2-μ 1
          let a := metricScalarAt g x/2
          let ρ := N*δ
          b/w ≤ 4*δ → 0 ≤ c ∧ N*c ≤ 21*ρ ∧
            ∀ A : ℝ, 0 ≤ A → A ≤ K*N → ∀ ε ∈ Ioc 0 δ,
              let q := (w-(N+2*w)*b+A*b^2/w+α*Real.sqrt (c^2+ε^2))/a-(1-ρ)
              q ≤ ρ/4 → β*δ ≤ -calibrationOperator g f (halfScalarWeight g) x := by
  obtain ⟨β,δ₀,hβ,hδ₀,hreact⟩ := original_signed_active_ratio_reaction_of_zero_avr hn hdim
    hzero κ hcompare hreg hexclude hvol
  obtain ⟨N₀,hN₀,hjoin⟩ := original_signed_join_collar_of_zero_avr hn hdim hzero κ hcompare
    hreg hexclude hvol hK α
  refine ⟨β,δ₀,N₀,hβ,hδ₀,hN₀,?_⟩
  intro N hN δ hd hscale
  obtain ⟨Fr,_,hr⟩ := hreact δ hd
  obtain ⟨Fj,hFj,hj⟩ := hjoin N hN δ hd.1 hscale
  refine ⟨max Fj Fr,hFj.trans (le_max_left _ _),?_⟩
  intro x hf hS μ w b c a ρ hratio
  obtain ⟨_,_,_,hc,hc',hq⟩ := hr x ((le_max_right _ _).trans hf) hS hratio
  have hnpos := zero_le_one.trans (hN₀.trans hN)
  refine ⟨hc,by nlinarith only [mul_le_mul_of_nonneg_left hc' hnpos],?_⟩
  intro A hA hAK ε hε q hqsmall
  obtain ⟨v,ν,hv,hON,hdg,hu,hz,hrows⟩ := hj x ((le_max_left _ _).trans hf) hS
  have he : μ = ν := signedPrincipalSpectrum_eq g x _ v ν hv hON hdg hu hz
  obtain ⟨hgap,hactive,_⟩ := hrows (he ▸ hratio) ε hε.1 hε.2 A hA hAK
  rw [hdg,regularizedLowerBlockGap_eq_ordered ν hu hgap,← he] at hactive
  have h := hq (hactive hqsmall)
  linarith only [h]

end RicciFlow.VolumeDichotomy
