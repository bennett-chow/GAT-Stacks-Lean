/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.Bounds.RiemannTensorOperator
import DifferentialGeometry.Geometry.Curvature.SectionalRicciBound

/-! # The exact local Ricci lower coefficient from full curvature norm control -/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Pointwise full-curvature control gives the exact (n-1) coefficient in
the Ricci lower bound. No curvature bound at another point is required. -/
theorem ricci_lower_of_rmNorm_le (g : SmoothRiemannianMetric I M) (x : M)
    (hn : 1 ≤ Module.finrank ℝ E) {K : ℝ}
    (hRm : Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤ K) (v : TangentSpace I x) :
    -(((Module.finrank ℝ E : ℝ) - 1) * K) * g.inner x v v ≤ ricciTensor g x v v := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  by_cases hv : v = 0
  · subst v
    simp
  have hvpos := g.pos x v hv
  obtain ⟨e, hON, hperp⟩ := exists_perp_pos g x v hvpos
  obtain ⟨basis, hONbasis⟩ := exists_orthonormal_basis g x
  have hbound (i : Fin (Module.finrank ℝ E - 1)) :
      -K * g.inner x v v ≤ metricRm04StandardAt g x (e i) v v (e i) := by
    have hCS := abs_apply_le_sqrt_normSq0S g x 4 basis hONbasis
      (metricRm04At g x) (vec4 (e i) v v (e i))
    have hei : g.inner x (e i) (e i) = 1 := by simpa using hON i i
    have hp : (∏ a : Fin 4, Real.sqrt (g.inner x
        (vec4 (e i) v v (e i) a) (vec4 (e i) v v (e i) a))) = g.inner x v v := by
      simp [vec4, Fin.prod_univ_succ, hei, Real.mul_self_sqrt hvpos.le]
    have habs : |metricRm04StandardAt g x (e i) v v (e i)| ≤ K * g.inner x v v := by
      calc
        _ ≤ Real.sqrt (normSq0S g x 4 (metricRm04At g x)) * g.inner x v v := by
          simpa only [metricRm04StandardAt_apply, hp] using hCS
        _ ≤ _ := mul_le_mul_of_nonneg_right hRm hvpos.le
    have h := (abs_le.mp habs).1
    linarith
  rw [← ricci_eq_sum_perp g x v hvpos e hON hperp]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hbound i)
  have hnat : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  calc
    _ = ∑ _i : Fin (Module.finrank ℝ E - 1), -K * g.inner x v v := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hnat]
      ring
    _ ≤ ∑ i : Fin (Module.finrank ℝ E - 1), metricRm04StandardAt g x (e i) v v (e i) := hsum
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [rm04_eq_inner_riem, g.symm]

end RicciFlow.Geometry.Curvature
