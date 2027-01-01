/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldLaplacian
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz

/-! # A compact smooth orbifold test is Lipschitz for the chain length distance -/
open Set Filter Manifold
open scoped ContDiff Manifold NNReal ENNReal Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Connection
noncomputable section
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [MetricSpace X] {A : Atlas X} (g : RiemannianMetric A)

/-- The squared norm of the test gradient vanishes outside its compact support. -/
theorem hasCompactSupport_energy (φ : SmoothFunction A) (hK : HasCompactSupport (φ : X → ℝ)) :
    HasCompactSupport (g.energy φ) := by
  apply HasCompactSupport.intro hK
  intro p hp
  have hpr : Tendsto (A.chart p).project (𝓝 (A.chart p).origin) (𝓝 p) := by
    have hh := (A.chart p).continuous_project.continuousAt (x := (A.chart p).origin)
    simpa only [A.center] using hh.tendsto
  have he := (notMem_tsupport_iff_eventuallyEq.mp hp).comp_tendsto hpr
  have hG := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (g.lift p)) (g.lift p)
    (χ := φ.lift p) he).2
  rw [gradient_eq_gradFun] at hG
  change (g.lift p).inner _ (gradFun _ _ _) (gradFun _ _ _) = 0
  rw [hG,map_zero]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The intrinsic Lipschitz estimate is uniform across charts and their isotropy groups. -/
theorem exists_lipschitzWith_of_smooth_compact (hd : ∀ x y, edist x y = g.lengthEDist x y)
    (φ : SmoothFunction A) (hK : HasCompactSupport (φ : X → ℝ)) :
    ∃ C : ℝ≥0, 0 < C ∧ LipschitzWith C (φ : X → ℝ) := by
  obtain ⟨B,hB⟩ := ((g.hasCompactSupport_energy φ hK).isCompact_range
    (g.gradientEnergy φ).continuous).bddAbove
  let C : ℝ≥0 := ⟨Real.sqrt B+1,by positivity⟩
  have hC : 0 < C := by change 0 < Real.sqrt B+1; positivity
  have hleg (p : X) (u v : (A.chart p).Domain) :
      edist (φ.lift p u) (φ.lift p v) ≤ C * g.chartEDist p u v := by
    apply edist_map_le_of_metric_mfderiv_bound (g.lift p) hC ((φ.lift p).contMDiff.of_le (by simp))
    intro z a
    have hbound := hB (mem_range_self ((A.chart p).project z))
    rw [g.energy_project] at hbound
    have hcs := abs_inner_le_sqrt_mul_sqrt (g.lift p) z (gradFun (g.lift p) (φ.lift p) z) a
    let m : ℝ := mfderiv model 𝓘(ℝ, ℝ) (φ.lift p) z a
    have hm : m = (g.lift p).inner z (gradFun (g.lift p) (φ.lift p) z) a :=
      (inner_gradFun (g.lift p) (φ.lift p) z a).symm
    change ‖m‖ ≤ _
    rw [Real.norm_eq_abs,hm]
    exact hcs.trans (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hbound).trans
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))) (Real.sqrt_nonneg _))
  refine ⟨C,hC,fun x y => ?_⟩
  rw [hd,mul_comm (C : ℝ≥0∞)]
  have hc0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  apply (ENNReal.div_le_iff hc0 ENNReal.coe_ne_top).mp
  apply le_sInf
  intro l hl
  apply (ENNReal.div_le_iff hc0 ENNReal.coe_ne_top).mpr
  change g.ChainCost x y l at hl
  induction hl with
  | refl p => simp
  | @prepend p u v z L _ ih =>
    refine (edist_triangle _ (φ.lift p v) _).trans ?_
    rw [add_mul]
    exact add_le_add ((hleg p u v).trans_eq (mul_comm ..)) ih

end BryantOrbifold.RiemannianMetric
