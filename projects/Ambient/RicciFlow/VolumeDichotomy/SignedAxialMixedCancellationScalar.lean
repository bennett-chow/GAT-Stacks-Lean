/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalCoefficient

/-! # The exact signed-ray scalar differential and cancellation coefficient -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- The horizontal mixed coefficient has a factor of the actual lower trace. -/
theorem axial_mixed_coefficient_identity (w b : ℝ) (hd : w - b / 2 ≠ 0) :
    4-4*w/(w - b / 2) = -2*b/(w - b / 2) := by
  apply (eq_div_iff hd).2
  rw [sub_mul, div_mul_cancel₀ _ hd]
  ring

/-- On a genuine positive denominator band the residual is O(|b|). -/
theorem axial_mixed_coefficient_abs_le (w b δ : ℝ) (hδ : 0 < δ)
    (hd : δ ≤ w - b / 2) : |4-4*w/(w - b / 2)| ≤ 2*|b|/δ := by
  have hpos := hδ.trans_le hd
  rw [axial_mixed_coefficient_identity w b hpos.ne', abs_div, abs_mul,
    abs_of_pos hpos]
  norm_num
  exact div_le_div_of_nonneg_left (by positivity) hδ hd

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The paper's D0=db−(b/w)dw, represented by its actual metric dual. -/
def axialMixedDefectGradient (g : SmoothRiemannianMetric I M)
    (w b : C^∞⟮I, M; ℝ⟯) (x : M) : TangentSpace I x :=
  gradFun g b x - (b x/w x) • gradFun g w x

/-- A smooth representative of the actual signed-ray weight is produced
wherever the actual top representative is positive. -/
theorem exists_axial_mixed_omega_germ (w b : C^∞⟮I, M; ℝ⟯) (k : ℝ) (x : M)
    (hw : 0 < w x) :
    ∃ om : C^∞⟮I, M; ℝ⟯,
      (om : M → ℝ) =ᶠ[𝓝 x] fun y => 4 * (w y) ^ 2 - k * b y / w y := by
  obtain ⟨W, hW, he⟩ := exists_positive_smooth_germ isOpen_univ (mem_univ x)
    w.contMDiff.contMDiffOn hw
  let om : C^∞⟮I, M; ℝ⟯ := ⟨fun y => 4*(w y)^2-k*b y/W y,
    (contMDiff_const.mul (w.contMDiff.pow 2)).sub
      ((contMDiff_const.mul b.contMDiff).div₀ W.contMDiff (fun y => (hW y).ne'))⟩
  refine ⟨om, ?_⟩
  filter_upwards [he] with y hy
  change 4*(w y)^2-k*b y/W y = _
  rw [hy]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- Exact actual directional differential dω=8w dw−(k/w)D0. The only
spectral scalar input is equality to the raw weight on a neighborhood. -/
theorem axial_mixed_omega_differential (w b om : C^∞⟮I, M; ℝ⟯)
    (k : ℝ) (x : M) (hw : w x ≠ 0)
    (hω : (om : M → ℝ) =ᶠ[𝓝 x] fun y => 4 * (w y) ^ 2 - k * b y / w y)
    (V : TangentSpace I x) :
    mvfderiv I om x V = 8*w x*mvfderiv I w x V -
      (k/w x)*(mvfderiv I b x V-(b x/w x)*mvfderiv I w x V) := by
  have hn : ∀ᶠ y in 𝓝 x, w y ≠ 0 :=
    w.contMDiff.continuous.continuousAt.eventually_ne hw
  have hp : (fun y => om y*w y) =ᶠ[𝓝 x]
      fun y => 4*(w y*w y*w y)-k*b y := by
    filter_upwards [hω, hn] with y hy hwy
    rw [hy]
    field_simp [hwy]
  have hder := mvfderiv_eventuallyEq_congr V hp
  have hwMD := w.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hbMD := b.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hωMD := om.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hsqMD := (w.contMDiff.mul w.contMDiff).mdifferentiableAt (x := x) (by simp)
  have hcubMD := ((w.contMDiff.mul w.contMDiff).mul w.contMDiff).mdifferentiableAt
    (x := x) (by simp)
  have hkbMD := (contMDiff_const.mul b.contMDiff :
    ContMDiff I 𝓘(ℝ) ∞ (fun y => k*b y)).mdifferentiableAt (x := x) (by simp)
  have h4MD := (contMDiff_const.mul
    ((w.contMDiff.mul w.contMDiff).mul w.contMDiff) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y => 4*(w y*w y*w y))).mdifferentiableAt (x := x) (by simp)
  have hsub : mvfderiv I (fun y => 4*(w y*w y*w y)-k*b y) x V =
      mvfderiv I (fun y => 4*(w y*w y*w y)) x V -
        mvfderiv I (fun y => k*b y) x V :=
    congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L V)
      (_root_.mvfderiv_sub h4MD hkbMD)
  have h4 : mvfderiv I (fun y => 4*(w y*w y*w y)) x V =
      4*mvfderiv I (fun y => w y*w y*w y) x V :=
    mvfderiv_const_mul_apply 4 V hcubMD
  have hk : mvfderiv I (fun y => k*b y) x V = k*mvfderiv I b x V :=
    mvfderiv_const_mul_apply k V hbMD
  have hc : mvfderiv I (fun y => w y*w y*w y) x V =
      (w x*w x)*mvfderiv I w x V + mvfderiv I (fun y => w y*w y) x V*w x :=
    DifferentialGeometry.Geometry.Operator.mvfderiv_mul V hsqMD hwMD
  have hs : mvfderiv I (fun y => w y*w y) x V =
      w x*mvfderiv I w x V + mvfderiv I w x V*w x :=
    DifferentialGeometry.Geometry.Operator.mvfderiv_mul V hwMD hwMD
  rw [DifferentialGeometry.Geometry.Operator.mvfderiv_mul V hωMD hwMD,
    hsub, h4, hk, hc, hs] at hder
  have hωx : om x = 4*(w x)^2-k*b x/w x := hω.self_of_nhds
  rw [hωx] at hder
  field_simp [hw] at hder ⊢
  nlinarith only [hder]

end RicciFlow.VolumeDichotomy
