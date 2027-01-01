/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedInactiveJoinedOperator
import RicciFlow.VolumeDichotomy.SignedCurvedRampReaction
import RicciFlow.VolumeDichotomy.SignedExteriorScalarSwitch
import RicciFlow.VolumeDichotomy.SignedIntrinsicTopFloor

/-! # Nonpositive inactive joined operator on the original exterior -/
noncomputable section
open Bundle Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology BigOperators Matrix
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A zero slope cannot occur inside the strictly affine right tail, even if
there are additional flat portions in the convex transition. -/
theorem SignedJoiningProfile.le_tail_of_deriv_eq_zero {ρ : ℝ} {J : ℝ → ℝ}
    (hJ : SignedJoiningProfile ρ J) {s : ℝ} (hz : deriv J s = 0) : s ≤ ρ/4 := by
  by_contra! hs
  have he : J =ᶠ[𝓝 s] id := (lt_mem_nhds hs).mono fun y hy => hJ.right_id y hy.le
  have h1 : deriv J s = 1 := he.deriv_eq.trans (deriv_id s)
  linarith

/-- The actual scalar reaction is nonpositive at every zero of the joined slope.
The outer scalar gap and the inner active-ratio barrier share one threshold,
including lower ties and flat parts of the profile. -/
theorem original_inactive_joined_scalar_reaction_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {K : ℝ} (hK : 0 ≤ K) (α : ℝ) :
    ∃ δ₀ N₀ : ℝ, 0 < δ₀ ∧ 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ δ ∈ Ioc 0 δ₀,
      N*δ ≤ 1 → ∃ F : ℝ, 11 ≤ F ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
      let a := metricScalarAt g x/2
      ∀ J : ℝ → ℝ, SignedJoiningProfile (N*δ) J → ∀ A ∈ Icc 0 (K*N), ∀ ε ∈ Ioc 0 δ,
      signedJoinedSlope μ a N A α (N*δ) δ ε J = 0 →
        calibrationOperator g f (halfScalarWeight g) x ≤ 0 := by
  obtain ⟨β,δ₀,N₀,hβ,hδ,hN₀,hcurved⟩ := original_signed_curved_ramp_reaction_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol hK α
  obtain ⟨m,hm,houter⟩ := original_signed_scalar_switch_gaps_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  obtain ⟨a,Fg,ha,hFg,hfloor⟩ := original_intrinsic_top_gap_floor_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  refine ⟨δ₀,N₀,hδ,hN₀,?_⟩
  intro N hN δ hd hscale
  have hdpos : 0 < δ := hd.1
  obtain ⟨Fi,hFi,hi⟩ := hcurved N hN δ hd hscale
  obtain ⟨Fo,hFo,ho⟩ := houter (4*δ) δ (by positivity) hd.1
  refine ⟨Fg+Fi+Fo,by linarith,?_⟩
  intro x hf hs μ a' J hJ A hA ε hε hz
  by_cases hr : (μ 1+μ 2)/μ 0 < 4*δ
  · have hi' := hi x (by linarith) hs hr.le
    have hq := hJ.le_tail_of_deriv_eq_zero (by
      simpa only [signedJoinedSlope,hr,ite_true] using hz)
    have hneg := hi'.2.2 A hA.1 hA.2 ε hε hq
    linarith only [hneg,mul_pos hβ hd.1]
  · obtain ⟨hp,_,_,_,_⟩ := hfloor x (by linarith) hs
    obtain ⟨v,hv,hON,hdiag,h12,h20⟩ := exists_frame_for_signedPrincipalSpectrum g hdim x _
      (potentialUnitNormal_unit g f x hp)
    have hneg := (ho x (by linarith) hs v μ hv hON hdiag h12 h20).1 (le_of_not_gt hr)
    have hprod : 0 < m^2*(4*δ) := mul_pos (sq_pos_of_pos hm) (by positivity)
    linarith only [hneg,hprod]

/-- On the complement of the closed differentiated-test support the true weighted
joined operator is nonpositive. A zero undifferentiated test is handled only after
multiplication; a positive test supplies the exact scalar germ. -/
theorem original_inactive_joined_operator_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {K : ℝ} (hK : 0 ≤ K) (α : ℝ) :
    ∃ δ₀ N₀ : ℝ, 0 < δ₀ ∧ 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ δ ∈ Ioc 0 δ₀,
      N*δ ≤ 1 → ∃ F : ℝ, 11 ≤ F ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
      let a := halfScalarWeight g
      ∀ J : ℝ → ℝ, SignedJoiningProfile (N*δ) J → ∀ A ∈ Icc 0 (K*N), ∀ ε ∈ Ioc 0 δ,
      ∀ u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, 0 ≤ u x →
      x ∉ tsupport (fun y => u y * signedJoinedSlope (μ y) (a y) N A α (N*δ) δ ε J) →
      let U := fun y => (1-N*δ)*a y+
        signedJoinedExcess (μ y) (a y) N A α (N*δ) δ ε J
      u x*((1-metricScalarAt g x)*U x-signedScalarDriftAt g f U x) ≤ 0 := by
  obtain ⟨δ₀,N₀,hδ,hN₀,hscalar⟩ := original_inactive_joined_scalar_reaction_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol hK α
  refine ⟨δ₀,N₀,hδ,hN₀,?_⟩
  intro N hN δ hd hscale
  obtain ⟨F,hF,hpoint⟩ := hscalar N hN δ hd hscale
  refine ⟨F,hF,?_⟩
  intro x hf hs μ a J hJ A hA ε hε u hu hx U
  by_cases huz : u x = 0
  · rw [huz,zero_mul]
  · have hρ : 0 < N*δ := mul_pos (lt_of_lt_of_le zero_lt_one (hN₀.trans hN)) hd.1
    have hmzero : u x*signedJoinedSlope (μ x) (a x) N A α (N*δ) δ ε J = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
    have hzero : signedJoinedSlope (μ x) (a x) N A α (N*δ) δ ε J = 0 :=
      (mul_eq_zero.mp hmzero).resolve_left huz
    have hQa := hpoint x hf hs J hJ A hA ε hε (by
      simpa only [a,halfScalarWeight_apply] using hzero)
    have hQ := (signed_joined_operator_eq_scalar_off_slope_support g f a u μ
      N A α (N*δ) δ ε hJ hρ huz hx).2
    rw [hQ]
    exact mul_nonpos_of_nonneg_of_nonpos hu
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hscale) hQa)

end RicciFlow.VolumeDichotomy
