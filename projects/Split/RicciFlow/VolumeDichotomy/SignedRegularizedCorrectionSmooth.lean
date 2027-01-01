/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedIntrinsicGapSmooth
import RicciFlow.VolumeDichotomy.SignedIntrinsicTopFloor

/-! # Classical differentiability of the positive-regularization weights in §4 -/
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

/-- On the true inner branch the geometric regularized correction admits all
classical derivatives through u=z. The w and b fields are the genuine spectral germs. -/
theorem signedGlobalCorrection_contMDiffAt_inner (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hdim : Module.finrank ℝ E = 4)
    {h J : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hJ : ContDiff ℝ ∞ J)
    (P A α ρ δ F : ℝ) {ε : ℝ} (hε : 0 < ε) {x : M} (hp : 0 < normGradSqFun g f x)
    (hS : metricScalarAt g x ≠ 0) :
    let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
    μ x 0 ≠ 0 → μ x 2 < μ x 0 → (μ x 1 + μ x 2) / μ x 0 < 4 * δ →
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (signedGlobalCorrection g f h J P A α ρ δ F ε) x := by
  intro μ hw hgap hb
  let S := metricScalarAt g
  let w := fun y => μ y 0
  let b := fun y => μ y 1+μ y 2
  let c := fun y => Real.sqrt ((μ y 2-μ y 1)^2+ε^2)
  let I := 𝓘(ℝ, E)
  have hs : ContMDiffAt I 𝓘(ℝ) ∞ S x := (metricScalar_smooth g).contMDiffAt
  have hw' : ContMDiffAt I 𝓘(ℝ) ∞ w x := exterior_intrinsic_top_contMDiffAt g f hdim x hp hgap
  have hb' : ContMDiffAt I 𝓘(ℝ) ∞ b x :=
    exterior_intrinsic_lower_trace_contMDiffAt g f hdim x hp hgap
  have hc : ContMDiffAt I 𝓘(ℝ) ∞ c x := intrinsic_regularized_gap_contMDiffAt g f hdim x hp hgap hε
  let q := fun y => (w y-(P+2*w y)*b y+A*(b y)^2/w y+α*c y)/(S y/2)-(1-ρ)
  have hq : ContMDiffAt I 𝓘(ℝ) ∞ q x := by
    have hnum : ContMDiffAt I 𝓘(ℝ) ∞ (fun y =>
        w y-(P+2*w y)*b y+A*(b y)^2/w y+α*c y) x :=
      ((hw'.sub ((contMDiffAt_const.add (contMDiffAt_const.mul hw')).mul hb')).add
      ((contMDiffAt_const.mul (hb'.pow 2)).div₀ hw' hw)).add (contMDiffAt_const.mul hc)
    exact (hnum.div₀ (hs.div₀ contMDiffAt_const (by norm_num : (2:ℝ) ≠ 0))
      (div_ne_zero hS (by norm_num))).sub contMDiffAt_const
  let U := fun y => (h (S y)*Real.smoothTransition (4-S y)*Real.smoothTransition (f y-F)) *
    ((S y/2)*J (q y))
  have hχ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Real.smoothTransition : ℝ → ℝ) :=
    Real.smoothTransition.contDiff.contMDiff
  have hu : ContMDiffAt I 𝓘(ℝ) ∞ U x := by
    dsimp only [U]
    exact (((hh.contMDiff.contMDiffAt.comp x hs).mul (hχ.contMDiffAt.comp x
      (contMDiffAt_const.sub hs))).mul (hχ.contMDiffAt.comp x
      (f.contMDiff.contMDiffAt.sub contMDiffAt_const))).mul
      ((hs.div₀ contMDiffAt_const (by norm_num)).mul (hJ.contMDiff.contMDiffAt.comp x hq))
  apply hu.congr_of_eventuallyEq
  have hr := (hb'.continuousAt.div hw'.continuousAt hw).eventually (gt_mem_nhds hb)
  filter_upwards [hr] with y hy
  change (μ y 1+μ y 2)/μ y 0 < 4*δ at hy
  simp only [signedGlobalCorrection,signedJoinedExcess,μ] at hy ⊢
  simp only [hy,ite_true]
  rfl

variable [SigmaCompactSpace M]

/-- The open joining collar and the fixed inner potential cutoff give a globally smooth
regularized correction for every positive ε with the stated geometric collar. -/
theorem signedGlobalCorrection_contMDiff
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {h J : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hJ : ContDiff ℝ ∞ J) (P A α ρ : ℝ)
    {δ F ε : ℝ} (hδ : 0 < δ) (hF : 11 ≤ F) (hε : 0 < ε)
    (hgeom : ∀ y, F ≤ f y → metricScalarAt g y ≤ 5 →
      let μ := signedPrincipalSpectrum g y (potentialUnitNormal g f y)
      0 < metricScalarAt g y ∧ 0 < μ 0 ∧
        ((μ 1 + μ 2) / μ 0 < 4 * δ → μ 2 < μ 0) ∧ (3 * δ ≤ (μ 1 + μ 2) / μ 0 →
          signedJoinedExcess μ (metricScalarAt g y / 2) P A α ρ δ ε J = 0)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (signedGlobalCorrection g f h J P A α ρ δ (F+1) ε) := by
  intro x
  let V := signedGlobalCorrection g f h J P A α ρ δ (F+1) ε
  have hconstant (hz : ∀ᶠ y in 𝓝 x, V y = 0) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ V x :=
    contMDiffAt_const.congr_of_eventuallyEq hz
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
  · exact signedGlobalCorrection_contMDiffAt_inner g f hdim hh hJ P A α ρ δ (F+1) hε hp
      hg.1.ne' hg.2.1.ne' (hg.2.2.1 hb) hb
  · have hμ := signedPrincipalSpectrum_continuousAt g f hdim hp
    have hd := ((hμ 1).add (hμ 2)).div (hμ 0) hg.2.1.ne'
    have hstrict : 3*δ < (μ x 1+μ x 2)/μ x 0 := by linarith only [le_of_not_gt hb,hδ]
    apply hconstant
    filter_upwards [hs.eventually (gt_mem_nhds hs5),hf.eventually (lt_mem_nhds hxF),
      hd.eventually (lt_mem_nhds hstrict)] with y hyS hyF hyr
    have he := (hgeom y hyF.le hyS.le).2.2.2 hyr.le
    simp only [V,signedGlobalCorrection,he,mul_zero]

end RicciFlow.VolumeDichotomy
