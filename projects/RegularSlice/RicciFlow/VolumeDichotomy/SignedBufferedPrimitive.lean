/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedIntrinsicGapSmooth
import RicciFlow.VolumeDichotomy.SignedIntrinsicTopFloor

/-! # A smooth primitive for the scalar switching identity -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

/-- The intrinsic excess itself is smooth on the exterior scalar band, with a zero
collar at the switch from the inner branch. This permits later localization using
a scalar cutoff which is identically one near the support of the actual switch. -/
theorem signedJoinedExcess_contMDiffAt_on_band
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) {J : ℝ → ℝ} (hJ : ContDiff ℝ ∞ J)
    (P A α ρ : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {x : M}
    (hp : 0 < normGradSqFun g f x) (hS : metricScalarAt g x ≠ 0) :
    let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
    let r := fun y => (μ y 1+μ y 2)/μ y 0
    let D := fun y => signedJoinedExcess (μ y) (metricScalarAt g y/2) P A α ρ δ ε J
    μ x 0 ≠ 0 → (r x < 4*δ → μ x 2 < μ x 0) →
    (∀ᶠ y in 𝓝 x, 3*δ ≤ r y → D y = 0) → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ D x := by
  intro μ r D hw htop hcoll
  have hμ := signedPrincipalSpectrum_continuousAt g f hdim hp
  have hr : ContinuousAt r x := ((hμ 1).add (hμ 2)).div (hμ 0) hw
  by_cases hb : r x < 4*δ
  · have hgap := htop hb
    let S := metricScalarAt g
    let w := fun y => μ y 0
    let b := fun y => μ y 1+μ y 2
    let c := fun y => Real.sqrt ((μ y 2-μ y 1)^2+ε^2)
    let I := 𝓘(ℝ, E)
    have hs : ContMDiffAt I 𝓘(ℝ) ∞ S x := (metricScalar_smooth g).contMDiffAt
    have hw' : ContMDiffAt I 𝓘(ℝ) ∞ w x := exterior_intrinsic_top_contMDiffAt g f hdim x hp hgap
    have hb' : ContMDiffAt I 𝓘(ℝ) ∞ b x :=
      exterior_intrinsic_lower_trace_contMDiffAt g f hdim x hp hgap
    have hc : ContMDiffAt I 𝓘(ℝ) ∞ c x :=
      intrinsic_regularized_gap_contMDiffAt g f hdim x hp hgap hε
    let q := fun y => (w y-(P+2*w y)*b y+A*(b y)^2/w y+α*c y)/(S y/2)-(1-ρ)
    have hq : ContMDiffAt I 𝓘(ℝ) ∞ q x := by
      have hnum : ContMDiffAt I 𝓘(ℝ) ∞ (fun y =>
          w y-(P+2*w y)*b y+A*(b y)^2/w y+α*c y) x :=
        ((hw'.sub ((contMDiffAt_const.add (contMDiffAt_const.mul hw')).mul hb')).add
        ((contMDiffAt_const.mul (hb'.pow 2)).div₀ hw' hw)).add (contMDiffAt_const.mul hc)
      exact (hnum.div₀ (hs.div₀ contMDiffAt_const (by norm_num : (2:ℝ) ≠ 0))
        (div_ne_zero hS (by norm_num))).sub contMDiffAt_const
    apply ((hs.div₀ contMDiffAt_const (by norm_num : (2:ℝ) ≠ 0)).mul
      (hJ.contMDiff.contMDiffAt.comp x hq)).congr_of_eventuallyEq
    filter_upwards [hr.eventually (gt_mem_nhds hb)] with y hy
    change (if r y < 4*δ then (S y/2)*J (q y) else 0) = _
    simp only [hy,ite_true]
    rfl
  · have hb' : 3*δ < r x := by linarith only [le_of_not_gt hb,hδ]
    have hz : D =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hr.eventually (lt_mem_nhds hb'),hcoll] with y hy hc
      exact hc hy.le
    exact contMDiffAt_const.congr_of_eventuallyEq hz

/-- A scalar buffer above 4 makes a smooth primitive equal to the uncut excess
near the entire scalar transition, including its upper endpoint. -/
def signedBufferedPrimitive (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (J : ℝ → ℝ) (P A α ρ δ F ε : ℝ) (x : M) : ℝ :=
  Real.smoothTransition (2*((19:ℝ)/4-metricScalarAt g x)) * Real.smoothTransition (f x-F) *
    signedJoinedExcess (signedPrincipalSpectrum g x (potentialUnitNormal g f x))
      (metricScalarAt g x/2) P A α ρ δ ε J

/-- Factoring the actual correction into the scalar switch and the buffered primitive
is an exact identity at every point. -/
theorem signedGlobalCorrection_eq_switch_mul_primitive
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (h J : ℝ → ℝ) (P A α ρ δ F ε : ℝ) (x : M) :
    signedGlobalCorrection g f h J P A α ρ δ F ε x =
      (h (metricScalarAt g x)*Real.smoothTransition (4-metricScalarAt g x))*
        signedBufferedPrimitive g f J P A α ρ δ F ε x := by
  by_cases hs : metricScalarAt g x ≤ 4
  · have hh := Real.smoothTransition.one_of_one_le
      (show 1 ≤ 2*((19:ℝ)/4-metricScalarAt g x) by linarith only [hs])
    simp only [signedGlobalCorrection,signedBufferedPrimitive,hh,one_mul]
    ring
  · simp only [signedGlobalCorrection,signedBufferedPrimitive,
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_not_ge hs)),mul_zero,zero_mul]

end RicciFlow.VolumeDichotomy
