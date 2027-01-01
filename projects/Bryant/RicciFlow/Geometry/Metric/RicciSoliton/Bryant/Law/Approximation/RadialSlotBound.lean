/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialRicci

/-! # Intrinsic slot sizes in the radial covariant Ricci estimate -/

noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow

namespace BryantBlueprint
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

omit [T3Space M] in
private theorem exists_unit_decomposition (g : SmoothRiemannianMetric I₄ M)
    (y : M) (v : TangentSpace I₄ y) :
    ∃ u, g.inner y u u = 1 ∧ √(g.inner y v v) • u = v := by
  by_cases h : v = 0
  · obtain ⟨e, he⟩ := BryantComparison.exists_frame g y finrank_euclideanSpace_fin
    exact ⟨e 0, by simpa using he (0 : Fin 4) 0, by simp [h]⟩
  let m := √(g.inner y v v)
  have hm : 0 < m := Real.sqrt_pos.mpr (g.pos y v h)
  refine ⟨m⁻¹ • v, ?_, ?_⟩
  · have hsq : m^2 = g.inner y v v := Real.sq_sqrt (g.pos y v h).le
    rw [(g.inner y).map_smul, smul_apply, (g.inner y v).map_smul, smul_eq_mul, smul_eq_mul, ← hsq]
    field_simp [hm.ne']
  · change m • m⁻¹ • v = v
    rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul]

namespace NormalEndChart
variable (C : NormalEndChart g f)
local notation "L∞" => comap (norm : E₄ → ℝ) atTop

/-- The radial Ricci derivative bound with the actual lengths of its remaining slots. -/
theorem ScaledCurvatureEstimates.gradRicci_radial_slot_bound (hc : C.ScaledCurvatureEstimates)
    (hs : SteadySolitonEquations g f) :
    ∃ K ≥ 0, ∀ᶠ x in L∞, ∀ (a : ℝ) (v w : TangentSpace I₄ (C.chart x)),
      ‖x‖ ^ 2 * |metricNabla0S g (metricRicci g) (C.chart x)
        (Fin.cons (a • gradFun g f (C.chart x)) (vec2 (I := I₄) v w))| ≤
          K * (|a| * √(g.inner (C.chart x) v v) * √(g.inner (C.chart x) w w)) := by
  obtain ⟨K, hK, htail⟩ := hc.gradRicci_radial_decay C hs
  refine ⟨K, hK, ?_⟩
  filter_upwards [htail] with x hx
  intro a v w
  let y := C.chart x
  let X := gradFun g f y
  let T := metricNabla0S g (metricRicci g) y
  let m := √(g.inner y v v)
  let n := √(g.inner y w w)
  obtain ⟨V, hV, hv⟩ := exists_unit_decomposition g y v
  obtain ⟨W, hW, hw⟩ := exists_unit_decomposition g y w
  let c : Fin 3 → ℝ := ![a, m, n]
  let u : Fin 3 → TangentSpace I₄ y := Fin.cons X (vec2 (I := I₄) V W)
  have hu : Fin.cons (a • X) (vec2 (I := I₄) v w) = fun i => c i • u i := by
    funext i; fin_cases i
    · rfl
    · exact hv.symm
    · exact hw.symm
  have h := hx V W hV hW
  change ‖x‖ ^ 2 * |T u| ≤ K at h
  change ‖x‖ ^ 2 * |T (Fin.cons (a • X) (vec2 (I := I₄) v w))| ≤ K * (|a| * m * n)
  rw [hu, T.map_smul_univ]
  simp only [c, Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one, smul_eq_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ m from Real.sqrt_nonneg _),
    abs_of_nonneg (show 0 ≤ n from Real.sqrt_nonneg _)]
  have hab := mul_le_mul_of_nonneg_right h (mul_nonneg (mul_nonneg (abs_nonneg a)
    (Real.sqrt_nonneg (g.inner y v v))) (Real.sqrt_nonneg (g.inner y w w)))
  convert hab using 1; ring

end NormalEndChart
end BryantBlueprint
