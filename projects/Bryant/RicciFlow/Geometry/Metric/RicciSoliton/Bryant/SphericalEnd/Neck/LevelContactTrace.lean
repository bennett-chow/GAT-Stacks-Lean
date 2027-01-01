/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.SuperlevelContact
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.SteadyDistanceSupport
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace

/-!
# The drift trace at inward contact

At a regular level choose its outward unit normal and complete it to a metric
orthonormal frame. The constrained Hessian bound applies in the other three
directions. The radial Hessian of the Calabi support vanishes, giving the
inward distance obstruction from the weighted mean curvature of the level.
-/

open Bundle Set Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T2Space M]

private theorem exists_normal_frame (g : SmoothRiemannianMetric I₄ M) (x : M)
    (n : TangentSpace I₄ x) (hn : g.inner x n n = 1) :
    ∃ e : Fin (Module.finrank ℝ (Euc 4) - 1) → TangentSpace I₄ x, (∀ i, g.inner x n (e i) = 0) ∧
      ∀ F : C^∞⟮I₄, M; ℝ⟯, laplacian (LeviCivita g) g F x =
        hessFun g F x n n + ∑ i, hessFun g F x (e i) (e i) := by
  classical
  obtain ⟨e, he, hperp⟩ := exists_perp_pos g x n (by rw [hn]; norm_num)
  let k := Module.finrank ℝ (Euc 4) - 1
  let V : Fin (k + 1) → TangentSpace I₄ x := Fin.cases n e
  have hV (i j : Fin (k + 1)) : g.inner x (V i) (V j) = if i = j then 1 else 0 := by
    induction i using Fin.cases <;> induction j using Fin.cases
    · simpa [V] using hn
    · simp [V, g.symm x n, hperp, eq_comm (a := (0 : Fin (k + 1)))]
    · simp [V, hperp]
    · simpa [V] using he _ _
  have hLI : LinearIndependent ℝ V := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hin := congrArg ((g.inner x) (V i)) hc
    simpa [map_sum, hV] using hin
  have hdim : Fintype.card (Fin (k + 1)) = Module.finrank ℝ (TangentSpace I₄ x) := by
    change Fintype.card (Fin (k + 1)) = Module.finrank ℝ (Euc 4)
    simp [k]
  let E := basisOfLinearIndependentOfCardEqFinrank' V hLI hdim
  have hE (i : Fin (k + 1)) : E i = V i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' ..) i
  refine ⟨e, fun i => (g.symm x n (e i)).trans (hperp i), fun F => ?_⟩
  have hon (i j : Fin (k + 1)) : g.inner x (E i) (E j) = if i = j then 1 else 0 := by
    rw [hE, hE, hV]
  rw [laplacian_eq_sum_hessFun g F F.contMDiff x E hon, Fin.sum_univ_succ]
  simp only [hE, V, Fin.cases_zero, Fin.cases_succ]
  with_unfolding_all rfl

/-- Weighted mean curvature gives a lower bound for the drift Laplacian of
any smooth upper distance support meeting the smaller-potential side. -/
theorem drift_laplacian_ge_at_superlevel_contact (g : SmoothRiemannianMetric I₄ M)
    (f r : C^∞⟮I₄, M; ℝ⟯) (x : M) (n : TangentSpace I₄ x) {v : ℝ} (hv : 0 < v)
    (hn : g.inner x n n = 1) (hf : gradientFun g f x = v • n)
    (hunit : g.inner x (gradientFun g r x) (gradientFun g r x) = 1)
    (hrad : hessFun g r x (gradientFun g r x) (gradientFun g r x) = 0)
    (hc : ∀ᶠ y in 𝓝 x, f x ≤ f y → r x ≤ r y) :
    (laplacian (LeviCivita g) g f x - hessFun g f x n n) / v + v ≤
      laplacian (LeviCivita g) g r x + g.inner x (gradFun g f x) (gradientFun g r x) := by
  have hfn : mvfderiv I₄ f x n = v := by
    rw [← inner_gradientFun g, hf, map_smul, smul_apply, hn, smul_eq_mul,
      mul_one]
  obtain ⟨b, hb, hd, hh⟩ := exists_nonneg_multiplier_at_superlevel_contact g
    (f.contMDiff.of_le (by norm_num)).contMDiffAt (r.contMDiff.of_le (by norm_num)).contMDiffAt n
    (hfn ▸ hv) hc
  have hgr : gradientFun g r x = (b * v) • n := by
    apply gradientFun_eq_of_flat
    ext w
    change mvfderiv I₄ r x w = g.inner x ((b * v) • n) w
    rw [hd, smul_apply, ← inner_gradientFun g, hf]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hbv : b * v = 1 := by
    rw [hgr] at hunit
    have hsq : (b * v) * (b * v) = 1 := by
      simpa only [map_smul, smul_apply, smul_eq_mul, hn, mul_one] using hunit
    nlinarith [mul_nonneg hb hv.le, sq_nonneg (b * v - 1)]
  rw [hbv, one_smul] at hgr
  rw [hgr] at hrad ⊢
  change _ ≤ _ + g.inner x (gradientFun g f x) n
  rw [inner_gradientFun, hfn]
  obtain ⟨e, he, htrace⟩ := exists_normal_frame g x n hn
  have htan (i : Fin (Module.finrank ℝ (Euc 4) - 1)) : mvfderiv I₄ f x (e i) = 0 := by
    rw [← inner_gradientFun g, hf, map_smul, smul_apply, he, smul_zero]
  have ht (i : Fin (Module.finrank ℝ (Euc 4) - 1)) :
      b * hessFun g f x (e i) (e i) ≤ hessFun g r x (e i) (e i) := by
    simpa only [hessFun_eq_abstract g f.contMDiff, hessFun_eq_abstract g r.contMDiff] using
      hh (e i) (htan i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)
  rw [← Finset.mul_sum] at hsum
  have hbinv : b = v⁻¹ := eq_inv_of_mul_eq_one_left hbv
  rw [htrace f, htrace r, hrad, zero_add, add_sub_cancel_left, div_eq_inv_mul, ← hbinv]
  exact add_le_add_left hsum v

end BryantBlueprint.SphericalEnd
