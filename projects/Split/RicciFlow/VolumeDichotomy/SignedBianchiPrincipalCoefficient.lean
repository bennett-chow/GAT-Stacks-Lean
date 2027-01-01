/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedQuotient
import RicciFlow.VolumeDichotomy.SignedBianchiAxial

/-! # The exact scalar coefficient in the horizontal div C0 test -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual coefficient has a global smooth representative of its local
germ. The raw denominator is required positive only at the center. -/
theorem exists_bianchi_horizontal_coefficient_germ
    (w b : C^∞⟮I, M; ℝ⟯) (x : M) (hd : 0 < w x - b x / 2) :
    ∃ α : C^∞⟮I, M; ℝ⟯,
      (α : M → ℝ) =ᶠ[𝓝 x] fun y => 8 * w y / (w y - b y / 2) := by
  let d : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun y => w y - b y / 2,w.contMDiff.sub (b.contMDiff.div_const 2)⟩
  obtain ⟨D,hD,he⟩ := exists_positive_smooth_germ isOpen_univ (mem_univ x)
    d.contMDiff.contMDiffOn hd
  let α : C^∞⟮I, M; ℝ⟯ := ⟨fun y => 8 * w y / D y,
    (contMDiff_const.mul w.contMDiff).div₀ D.contMDiff (fun y => (hD y).ne')⟩
  refine ⟨α,?_⟩
  filter_upwards [he] with y hy
  change 8 * w y / D y = 8 * w y / (w y - b y / 2)
  rw [hy]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- Exact differentiated coefficient: no Hessian of b is introduced. -/
theorem bianchi_horizontal_coefficient_differential
    (w b α : C^∞⟮I, M; ℝ⟯) (x : M) (hd : 0 < w x - b x / 2)
    (hα : (α : M → ℝ) =ᶠ[𝓝 x] fun y => 8 * w y / (w y - b y / 2))
    (V : TangentSpace I x) :
    (w x - b x / 2) ^ 2 * mvfderiv I α x V =
      4 * (w x * mvfderiv I b x V - b x * mvfderiv I w x V) := by
  let d : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun y => w y - b y / 2,w.contMDiff.sub (b.contMDiff.div_const 2)⟩
  have hpos : ∀ᶠ y in 𝓝 x, 0 < d y :=
    d.contMDiff.continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds hd)
  have hprod : (fun y => α y * d y) =ᶠ[𝓝 x] fun y => 8 * w y := by
    filter_upwards [hα,hpos] with y hy hdy
    change α y * (w y - b y / 2) = _
    rw [hy]
    exact div_mul_cancel₀ _ hdy.ne'
  have hv := hprod.self_of_nhds
  have hder := mvfderiv_eventuallyEq_congr V hprod
  rw [DifferentialGeometry.Geometry.Operator.mvfderiv_mul V
      (α.contMDiff.mdifferentiableAt (by simp)) (d.contMDiff.mdifferentiableAt (by simp)),
    mvfderiv_const_mul_apply 8 V (w.contMDiff.mdifferentiableAt (by simp))] at hder
  have hfun : (d : M → ℝ) = fun y => w y - (1 / 2 : ℝ) * b y := by
    funext y
    dsimp [d]
    ring
  have hbhalf : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => (1 / 2 : ℝ) * b y) x :=
    (contMDiff_const.mul b.contMDiff).mdifferentiableAt (by simp)
  have hdd : mvfderiv I d x V = mvfderiv I w x V - mvfderiv I b x V / 2 := by
    rw [hfun, _root_.mvfderiv_fun_sub (w.contMDiff.mdifferentiableAt (by simp)) hbhalf]
    change mvfderiv I w x V - mvfderiv I (fun y => (1 / 2 : ℝ) * b y) x V = _
    rw [mvfderiv_const_mul_apply (1 / 2) V (b.contMDiff.mdifferentiableAt (by simp))]
    ring
  rw [hdd] at hder
  change α x * (w x - b x / 2) = 8 * w x at hv
  change α x * (mvfderiv I w x V - mvfderiv I b x V / 2) +
    mvfderiv I α x V * (w x - b x / 2) = 8 * mvfderiv I w x V at hder
  linear_combination (w x - b x / 2) * hder -
    (mvfderiv I w x V - mvfderiv I b x V / 2) * hv

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- Uniform zeroth-order coefficient estimate on a fixed positive denominator band. -/
theorem bianchi_horizontal_coefficient_abs_le
    (w b α : C^∞⟮I, M; ℝ⟯) (x : M) (δ W : ℝ) (hδ : 0 < δ) (hW : 0 ≤ W)
    (hden : δ ≤ w x - b x / 2) (hw : |w x| ≤ W)
    (hα : (α : M → ℝ) =ᶠ[𝓝 x] fun y => 8 * w y / (w y - b y / 2)) :
    |α x| ≤ 8 * W / δ := by
  have hd := hδ.trans_le hden
  rw [hα.self_of_nhds, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
    abs_of_pos hd]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num)) hd.le).trans
    (div_le_div_of_nonneg_left (by positivity) hδ hden)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- The first coefficient derivative is controlled by dw and db, uniformly
on the fixed denominator band, without assuming the desired div C0 estimate. -/
theorem bianchi_horizontal_coefficient_derivative_abs_le
    (w b α : C^∞⟮I, M; ℝ⟯) (x : M) (δ W B : ℝ) (hδ : 0 < δ)
    (hden : δ ≤ w x - b x / 2)
    (hw : |w x| ≤ W) (hb : |b x| ≤ B)
    (hα : (α : M → ℝ) =ᶠ[𝓝 x] fun y => 8 * w y / (w y - b y / 2))
    (V : TangentSpace I x) :
    |mvfderiv I α x V| ≤
      4 * (W * |mvfderiv I b x V| + B * |mvfderiv I w x V|) / δ ^ 2 := by
  have hd := hδ.trans_le hden
  have he := congrArg abs (bianchi_horizontal_coefficient_differential w b α x hd hα V)
  simp only [abs_mul, abs_of_nonneg (sq_nonneg (w x - b x / 2)),
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    at he
  have htri : |w x * mvfderiv I b x V - b x * mvfderiv I w x V| ≤
      |w x| * |mvfderiv I b x V| + |b x| * |mvfderiv I w x V| := by
    simpa only [sub_eq_add_neg, abs_mul, abs_neg] using
      (abs_add_le (w x * mvfderiv I b x V) (-(b x * mvfderiv I w x V)))
  have hnum := htri.trans (add_le_add
    (mul_le_mul_of_nonneg_right hw (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hb (abs_nonneg _)))
  have hsq : δ ^ 2 ≤ (w x - b x / 2) ^ 2 := by nlinarith only [hδ, hden]
  apply (le_div_iff₀ (sq_pos_of_pos hδ)).2
  calc
    _ ≤ (w x - b x / 2) ^ 2 * |mvfderiv I α x V| := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hsq (abs_nonneg (mvfderiv I α x V))
    _ = _ := he
    _ ≤ _ := mul_le_mul_of_nonneg_left hnum (by norm_num)

end RicciFlow.VolumeDichotomy
