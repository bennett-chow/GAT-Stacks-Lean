/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ModelCaloricPotential
import RicciFlow.Geometry.Operator.Gradient.Affine

/-! # Unit normalization of a literal single heat coordinate test -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {ε r : ℝ} {Y : ℝ → M → ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {μ : ℝ → Measure M}

/-- Under parabolic scaling the heat coordinate is divided by its radius.
The scalar expectation, the heat equation and the integrated gradient defect
are all those of the original test in its own kernel measure. -/
theorem SingleHeatCoordinateTest.unit_tests (hY : SingleHeatCoordinateTest hn μ ε r Y) :
    let q := (r ^ 2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let v := fun t x => r⁻¹ * Y (t / q) x
    let ν := fun t => μ (t / q)
    (∀ t ∈ Icc (-ε⁻¹) (-ε),
      (∫ x, metricScalarAt (G t) x ∂ν t) ≤ ε ∧ ∀ x,
      HasDerivAt (fun s => v s x) (laplacian (LeviCivita (G t)) (G t) (v t) x) t ∧
      normGradSqFun (G t) (v t) x =
        normGradSqFun (scalarCanonicalMetric hn (t / q)) (Y (t / q)) x) ∧
    (∫ t in Icc (-ε⁻¹) (-ε), ∫ x, |normGradSqFun (G t) (v t) x - 1| ∂ν t) ≤ ε := by
  intro q G v ν
  have hr := hY.radius_pos
  have hr₂ := sq_pos_of_pos hr
  have hq : 0 < q := inv_pos.mpr hr₂
  have htq (t : ℝ) : t/q = t*r^2 := by dsimp only [q]; rw [div_inv_eq_mul]
  have htime {t : ℝ} (ht : t ∈ Icc (-ε⁻¹) (-ε)) :
      t/q ∈ Icc (-ε⁻¹*r^2) (-ε*r^2) := by
    rw [htq]
    exact ⟨mul_le_mul_of_nonneg_right ht.1 hr₂.le,mul_le_mul_of_nonneg_right ht.2 hr₂.le⟩
  have hrow (t : ℝ) (ht : t ∈ Icc (-ε⁻¹) (-ε)) := hY.spatial_smooth _ (htime ht)
  have hgrad (t : ℝ) (ht : t ∈ Icc (-ε⁻¹) (-ε)) (x : M) :
      normGradSqFun (G t) (v t) x =
        normGradSqFun (scalarCanonicalMetric hn (t/q)) (Y (t/q)) x := by
    dsimp only [G,v,localSignScaledMetric]
    rw [normGradSqFun_scaleMetric,normGradSqFun_const_mul _
      ((hrow t ht).mdifferentiable (by simp) x)]
    dsimp only [q]
    field_simp
  constructor
  · intro t ht
    constructor
    · dsimp only [G,localSignScaledMetric,ν]
      simp_rw [metricScalarAt_scaleMetric]
      rw [integral_const_mul]
      simpa only [q,inv_inv,scalarCanonicalScalar] using hY.static_scalar _ (htime ht)
    · intro x
      refine ⟨?_,hgrad t ht x⟩
      let m := scalarCanonicalMetric hn (t/q)
      have hsp := hrow t ht
      have hder := ((hY.heat _ (htime ht) x).comp t ((hasDerivAt_id t).div_const q)).const_mul r⁻¹
      have hx := (gradientFun_contMDiffAt m (hsp.contMDiffAt (x := x))).mdifferentiableAt (by simp)
      change HasDerivAt (fun s => r⁻¹ * Y (s/q) x)
        (laplacian (LeviCivita (G t)) (G t) (r⁻¹ • Y (t/q)) x) t
      rw [laplacian_smul_at _ _ _ (Eventually.of_forall (hsp.mdifferentiable (by simp)))
        ((gradientFun_contMDiffAt (G t) (hsp.contMDiffAt (x := x))).mdifferentiableAt (by simp))]
      change HasDerivAt _ (r⁻¹ * laplacian (LeviCivita (scaleMetric q hq m))
        (scaleMetric q hq m) (Y (t/q)) x) _
      rw [show LeviCivita (scaleMetric q hq m) = LeviCivita m from lcConn_scaleMetric q hq m,
        laplacian_scaleMetric q hq _ m hx]
      convert hder using 1 <;> first | rfl | ring
  · let F := fun t => ∫ x, |normGradSqFun (scalarCanonicalMetric hn t) (Y t) x - 1| ∂μ t
    have hε : -ε⁻¹ ≤ -ε := by
      have h := inv_anti₀ hY.epsilon_pos hY.epsilon_lt_one.le
      rw [inv_one] at h
      linarith [hY.epsilon_lt_one]
    rw [integral_congr_ae (g := fun t => F (t/q)) (ae_restrict_of_forall_mem measurableSet_Icc
      (fun t ht => by simp only [hgrad t ht,ν,F]))]
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hε,
      intervalIntegral.integral_comp_div F hq.ne',htq,htq,smul_eq_mul,
      intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_right hε hr₂.le),
      ← integral_Icc_eq_integral_Ioc]
    simpa only [q,inv_pow] using hY.defect

end RicciFlow.VolumeDichotomy
