/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedMaximum
import DifferentialGeometry.Bundle.SmoothScalarGerm

/-! # The gradient square in the signed test b²/w -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open Set Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
/-- A local positive spectral value admits a globally positive smooth
representative of its germ. This permits division in the signed test. -/
theorem exists_positive_smooth_germ {w : M → ℝ} {U : Set M} {x : M}
    (hU : IsOpen U) (hx : x ∈ U) (hw : ContMDiffOn I 𝓘(ℝ) ∞ w U) (hpos : 0 < w x) :
    ∃ W : C^∞⟮I, M; ℝ⟯, (∀ y, 0 < W y) ∧ (W : M → ℝ) =ᶠ[𝓝 x] w := by
  obtain ⟨v, hv, heq⟩ := exists_smooth_germ hU hx hw
  let V := v ⁻¹' Ioi 0
  have hV : IsOpen V := isOpen_Ioi.preimage hv.continuous
  have hxV : x ∈ V := by change 0 < v x; rwa [heq.eq_of_nhds]
  have hlog : ContMDiffOn I 𝓘(ℝ) ∞ (Real.log ∘ v) V := by
    intro y hy
    have h : ContDiffAt ℝ ∞ Real.log (v y) := Real.contDiffAt_log.mpr (ne_of_gt hy)
    exact (h.contMDiffAt.comp y (hv y)).contMDiffWithinAt
  obtain ⟨l, hl, he⟩ := exists_smooth_germ hV hxV hlog
  refine ⟨⟨Real.exp ∘ l, Real.contDiff_exp.contMDiff.comp hl⟩, fun _ => Real.exp_pos _, ?_⟩
  filter_upwards [he, heq, hV.mem_nhds hxV] with y hly hvy hyV
  change Real.exp (l y) = w y
  change l y = Real.log (v y) at hly
  rw [hly, Real.exp_log (show 0 < v y from hyV), hvy]

private theorem calibrationOperator_mul_square (g : SmoothRiemannianMetric I M)
    (f w q : C^∞⟮I, M; ℝ⟯) (x : M) :
    calibrationOperator g f (w*(q*q)) x =
      2*q x*calibrationOperator g f (w*q) x - (q x)^2*calibrationOperator g f w x -
        2*w x*normGradSqFun g q x := by
  have hg : gradFun g (q*q : C^∞⟮I, M; ℝ⟯) x = (2*q x) • gradFun g q x :=
    gradientFun_mul_self g (q.contMDiff.mdifferentiableAt (by simp))
  simp only [calibrationOperator, weightedLaplacian_mul, normGradSqFun_def]
  rw [hg]
  simp only [map_smul, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply]
  change (1-_) * (w x*(q x*q x)) - _ = 2*q x * ((1-_) * (w x*q x) - _) - _ - _
  ring

/-- The exact signed quotient identity. The squared vector on the right is the
metric dual of db − (b/w)dw. Positive w makes its contribution nonpositive. -/
theorem calibrationOperator_square_div (g : SmoothRiemannianMetric I M)
    (f w b : C^∞⟮I, M; ℝ⟯) (hw : ∀ y, w y ≠ 0) (x : M) :
    let v : C^∞⟮I, M; ℝ⟯ := ⟨fun y => (b y)^2 / w y,
      (b.contMDiff.pow 2).div₀ w.contMDiff hw⟩
    let r := b x / w x
    let Z := gradFun g b x - r • gradFun g w x
    calibrationOperator g f v x = 2*r*calibrationOperator g f b x -
      r^2*calibrationOperator g f w x - (2 / w x)*g.inner x Z Z := by
  intro v r Z
  let q : C^∞⟮I, M; ℝ⟯ := ⟨fun y => b y / w y, b.contMDiff.div₀ w.contMDiff hw⟩
  have hb : w*q = b := by ext y; change w y * (b y / w y) = _; field_simp [hw y]
  have hv : w*(q*q) = v := by
    ext y
    change w y * ((b y / w y) * (b y / w y)) = (b y)^2 / w y
    field_simp [hw y]
  have hg : gradFun g (w*q : C^∞⟮I, M; ℝ⟯) x = w x • gradFun g q x + q x • gradFun g w x :=
    gradientFun_mul g (w.contMDiff.mdifferentiableAt (by simp))
      (q.contMDiff.mdifferentiableAt (by simp))
  rw [hb] at hg
  have hZ : Z = w x • gradFun g q x := by
    change gradFun g b x - q x • gradFun g w x = _
    rw [hg, add_sub_cancel_right]
  have he := calibrationOperator_mul_square g f w q x
  rw [hb, hv] at he
  rw [he, hZ]
  simp only [map_smul, smul_apply, smul_eq_mul, normGradSqFun_def]
  change 2*r*_ - r^2*_ - 2*w x*_ = 2*r*_ - r^2*_ - _
  field_simp [hw x]

end RicciFlow.VolumeDichotomy
