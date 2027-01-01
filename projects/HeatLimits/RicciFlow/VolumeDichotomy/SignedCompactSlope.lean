/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedGeometricInnerSwitch
import RicciFlow.VolumeDichotomy.SignedRegularizedCorrectionSmooth
import RicciFlow.VolumeDichotomy.SignedUniversalRamp

/-! # The compact slope test on the simple top-eigenvalue region -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Vanishing of the joined excess also kills its slope, including at a joining point. -/
theorem signedJoinedSlope_eq_zero_of_excess (μ : Fin 3 → ℝ) {a : ℝ} (ha : a ≠ 0)
    (P A α ρ δ ε : ℝ) {J : ℝ → ℝ} (hJ : ∀ s, 0 ≤ J s)
    (hzero : signedJoinedExcess μ a P A α ρ δ ε J = 0) :
    signedJoinedSlope μ a P A α ρ δ ε J = 0 := by
  by_cases hb : (μ 1+μ 2)/μ 0 < 4*δ
  · simp only [signedJoinedExcess,hb,ite_true] at hzero
    simp only [signedJoinedSlope,hb,ite_true]
    apply IsLocalMin.deriv_eq_zero
    have hm := (mul_eq_zero.mp hzero).resolve_left ha
    exact Filter.Eventually.of_forall (fun y => hm.symm ▸ hJ y)
  · simp [signedJoinedSlope,hb]

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

/-- A smooth compact multiplier localizes the actual joined slope, including lower ties.
Its entire closed support stays inside the simple-top patch with the smaller ratio bound. -/
theorem signed_compact_joined_slope
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) (P A α : ℝ) {ρ δ ε : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hε : 0 < ε) {J : ℝ → ℝ} (hJ : SignedJoiningProfile ρ J)
    (L : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hL : HasCompactSupport (L : M → ℝ))
    {Ω : Set M} (hΩ : IsOpen Ω) (hsupp : tsupport (L : M → ℝ) ⊆ Ω) :
    let S := metricScalarAt g
    let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
    let r := fun y => (μ y 1+μ y 2)/μ y 0
    let θ := fun y => signedJoinedSlope (μ y) (S y/2) P A α ρ δ ε J
    (∀ y ∈ Ω, 0 < normGradSqFun g f y ∧ S y ≠ 0 ∧ μ y 0 ≠ 0 ∧
      (r y < 4*δ → μ y 2 < μ y 0) ∧
      (3*δ ≤ r y → signedJoinedExcess (μ y) (S y/2) P A α ρ δ ε J = 0)) →
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y => L y*θ y) ∧
      HasCompactSupport (fun y => L y*θ y) ∧
      tsupport (fun y => L y*θ y) ⊆ {y ∈ Ω | r y ≤ 3*δ ∧ μ y 2 < μ y 0} := by
  intro S μ r θ hg
  have hsub : tsupport (fun y => L y*θ y) ⊆ tsupport (L : M → ℝ) := tsupport_mul_subset_left
  have hzero (x : M) (hx : x ∈ Ω) (hr : 3*δ < r x) :
      (fun y => L y*θ y) =ᶠ[𝓝 x] fun _ => 0 := by
    obtain ⟨hp,_,hw,_,_⟩ := hg x hx
    have hμ := signedPrincipalSpectrum_continuousAt g f hdim hp
    have hc : ContinuousAt r x := ((hμ 1).add (hμ 2)).div (hμ 0) hw
    filter_upwards [hΩ.mem_nhds hx,hc.eventually (lt_mem_nhds hr)] with y hy hyr
    obtain ⟨_,hS,_,_,hD⟩ := hg y hy
    have hz : θ y = 0 := signedJoinedSlope_eq_zero_of_excess _ (div_ne_zero hS (by norm_num))
      P A α ρ δ ε (fun s => (hJ.size hρ s).1) (hD hyr.le)
    rw [hz,mul_zero]
  refine ⟨?_,hL.of_isClosed_subset (isClosed_tsupport _) hsub,?_⟩
  · intro x
    by_cases hx : x ∈ tsupport (fun y => L y*θ y)
    · have hxΩ := hsupp (hsub hx)
      obtain ⟨hp,hS,hw,hgap,_⟩ := hg x hxΩ
      have hr : r x ≤ 3*δ := le_of_not_gt (fun h => notMem_tsupport_iff_eventuallyEq.mpr
        (hzero x hxΩ h) hx)
      have hinner : r x < 4*δ := by linarith only [hr,hδ]
      have hz := hgap hinner
      let w := fun y => μ y 0
      let b := fun y => μ y 1+μ y 2
      let c := fun y => Real.sqrt ((μ y 2-μ y 1)^2+ε^2)
      let q := fun y => (w y-(P+2*w y)*b y+A*(b y)^2/w y+α*c y)/(S y/2)-(1-ρ)
      have hw' := exterior_intrinsic_top_contMDiffAt g f hdim x hp hz
      have hb' := exterior_intrinsic_lower_trace_contMDiffAt g f hdim x hp hz
      have hc := intrinsic_regularized_gap_contMDiffAt g f hdim x hp hz hε
      have hs := (metricScalar_smooth g).contMDiffAt (x := x)
      have hq : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ q x :=
        ((((hw'.sub ((contMDiffAt_const.add (contMDiffAt_const.mul hw')).mul hb')).add
        ((contMDiffAt_const.mul (hb'.pow 2)).div₀ hw' hw)).add (contMDiffAt_const.mul hc)).div₀
        (hs.div₀ contMDiffAt_const (by norm_num : (2:ℝ) ≠ 0))
        (div_ne_zero hS (by norm_num))).sub contMDiffAt_const
      have hDJ : ContDiff ℝ ∞ (deriv J) := (contDiff_infty_iff_deriv.mp hJ.smooth).2
      apply (L.contMDiff.contMDiffAt.mul
        (hDJ.contMDiff.contMDiffAt.comp x hq)).congr_of_eventuallyEq
      filter_upwards [(hb'.continuousAt.div hw'.continuousAt hw).eventually
        (gt_mem_nhds hinner)] with y hy
      change L y*(if r y < 4*δ then deriv J (q y) else 0) = L y*deriv J (q y)
      simp only [show r y < 4*δ from hy,ite_true]
    · exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
  · intro x hx
    have hxΩ := hsupp (hsub hx)
    have hr : r x ≤ 3*δ := le_of_not_gt (fun h => notMem_tsupport_iff_eventuallyEq.mpr
      (hzero x hxΩ h) hx)
    exact ⟨hxΩ,hr,(hg x hxΩ).2.2.2.1 (by linarith only [hr,hδ])⟩

end RicciFlow.VolumeDichotomy
