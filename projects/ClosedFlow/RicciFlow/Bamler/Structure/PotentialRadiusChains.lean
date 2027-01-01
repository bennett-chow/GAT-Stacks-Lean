/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialRadiusSelection
import RicciFlow.Geometry.Metric.FiniteIntrinsicChains

/-! # Potential retention along finite intrinsic chains

This is the finite-chain part of the point selection in Bamler III,
arXiv:2009.03243v2, `Cl_r_pp_point_picking`. It concerns the actual curvature
radius and kernel potential. The analytic one-hop oscillation bound and the
existence of short intrinsic chains remain explicit geometric dependencies;
the radius comparison and retention induction are proved here.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure

private theorem cutoff_weight_abs_sub_le (c u v : ℝ) :
    |min c (max 0 (u - c)) - min c (max 0 (v - c))| ≤ |u - v| := by
  have hm : |max 0 (u - c) - max 0 (v - c)| ≤ |u - v| := by
    simpa only [max_comm, sub_sub_sub_cancel_right] using
      abs_max_sub_max_le_abs (u - c) (v - c) 0
  have hh := abs_min_sub_min_le_max c (max 0 (u - c)) c (max 0 (v - c))
  simp only [sub_self, abs_zero] at hh
  exact hh.trans ((max_eq_right (abs_nonneg
    (max 0 (u - c) - max 0 (v - c)))).le.trans hm)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
/-- The global weighted-radius comparison from compact maximization propagates
half of the selected ORIGINAL curvature radius along every sufficiently short
finite intrinsic chain. Only the actual potential's one-hop oscillation bound
is supplied. The comparison balls are centered at the selected point q. -/
theorem actual_potential_radius_half_bound_along_chain
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (K : KernelFunction M) (s T : ℝ) (pole : M) (F : ℝ)
    {F₀ Fiber : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    [TopologicalSpace Fiber] [ChartedSpace F₀ Fiber] [IsManifold 𝓘(ℝ, F₀) ∞ Fiber]
    (gFiber : SmoothRiemannianMetric 𝓘(ℝ, F₀) Fiber) (ι : Fiber → M) (q : Fiber)
    (hRq : 0 < (curvatureRadius S (ι q) s).toReal)
    (hwq : 0 < kernelPotentialCutoffWeight S.base.metric K s T pole F (ι q))
    (hcompare : ∀ z : Fiber,
      (curvatureRadius S (ι q) s).toReal *
        (kernelPotentialCutoffWeight S.base.metric K s T pole F (ι z) /
          kernelPotentialCutoffWeight S.base.metric K s T pole F (ι q)) ^ 4 ≤
        (curvatureRadius S (ι z) s).toReal)
    {κ L : ℝ} (hκ : 0 < κ) (hκfour : (1 / 2 : ℝ) ≤ κ ^ 4) (hL : 0 ≤ L)
    (hosc : ∀ z z' : Fiber,
      (curvatureRadius S (ι q) s).toReal / 2 ≤ (curvatureRadius S (ι z) s).toReal →
      Real.exp (-F / 4) / 2 < Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4) →
      riemannianEDistOf gFiber z z' < ENNReal.ofReal ((curvatureRadius S (ι q) s).toReal / 20) →
      |Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4) -
        Real.exp (-kernelPotential S.base.metric K s T pole (ι z') / 4)| ≤ L)
    (m : ℕ) (hbudget : (m : ℝ) * L <
      (1 - κ) * kernelPotentialCutoffWeight S.base.metric K s T pole F (ι q))
    (x : ℕ → Fiber) (hx : x 0 = q)
    (hstep : ∀ k < m, riemannianEDistOf gFiber (x k) (x (k + 1)) <
      ENNReal.ofReal ((curvatureRadius S (ι q) s).toReal / 20)) :
    ∀ k ≤ m,
      κ * kernelPotentialCutoffWeight S.base.metric K s T pole F (ι q) <
        kernelPotentialCutoffWeight S.base.metric K s T pole F (ι (x k)) ∧
      (curvatureRadius S (ι q) s).toReal / 2 ≤ (curvatureRadius S (ι (x k)) s).toReal := by
  let R (z : Fiber) := (curvatureRadius S (ι z) s).toReal
  let u (z : Fiber) := Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4)
  let c := Real.exp (-F / 4) / 2
  let w (z : Fiber) := kernelPotentialCutoffWeight S.base.metric K s T pole F (ι z)
  have hretain {k : ℕ} (hk : k ≤ m) (hb : w q - (k : ℝ) * L ≤ w (x k)) :
      κ * w q < w (x k) := by
    have hkm : (k : ℝ) * L ≤ (m : ℝ) * L := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hL
    dsimp only [w] at hb ⊢
    nlinarith only [hbudget, hkm, hb]
  have hhalf {z : Fiber} (hz : κ * w q < w z) : R q / 2 ≤ R z := by
    have hratio : κ ≤ w z / w q := (le_div_iff₀ hwq).mpr hz.le
    have hpow := pow_le_pow_left₀ hκ.le hratio 4
    have hh : R q * (1 / 2 : ℝ) ≤ R q * (w z / w q) ^ 4 :=
      mul_le_mul_of_nonneg_left (hκfour.trans hpow) hRq.le
    exact (by linarith only [hh] : R q / 2 ≤ R q * (w z / w q) ^ 4).trans (hcompare z)
  have hbound : ∀ k, k ≤ m → w q - (k : ℝ) * L ≤ w (x k) := by
    intro k
    induction k with
    | zero => intro _; simp only [Nat.cast_zero, zero_mul, sub_zero, hx, le_refl]
    | succ k ih =>
      intro hk
      have hkm : k ≤ m := Nat.le_of_succ_le hk
      have hb := ih hkm
      have hr := hretain hkm hb
      have hw : 0 < w (x k) := (mul_pos hκ hwq).trans hr
      have hu : c < u (x k) := by
        have hh : 0 < max 0 (u (x k) - c) := hw.trans_le (min_le_right _ _)
        by_contra hn
        rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt hn))] at hh
        exact (lt_irrefl 0) hh
      have hosc' := hosc (x k) (x (k + 1)) (hhalf hr) hu (hstep k (by omega))
      have hcut : |w (x k) - w (x (k + 1))| ≤ L :=
        (cutoff_weight_abs_sub_le c (u (x k)) (u (x (k + 1)))).trans hosc'
      have hdrop := (le_abs_self (w (x k) - w (x (k + 1)))).trans hcut
      push_cast
      nlinarith only [hb, hdrop]
  intro k hk
  have hr := hretain hk (hbound k hk)
  exact ⟨hr, hhalf hr⟩

omit [I.Boundaryless] in
/-- On a genuine closed preconnected intrinsic fiber component, minimizing
geodesics supply all the short chains. Consequently only the analytic one-hop
oscillation estimate remains an input to half-radius propagation over the
entire intrinsic ball CENTERED AT q. -/
theorem actual_potential_radius_half_bound_on_intrinsic_ball
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (K : KernelFunction M) (s T : ℝ) (pole : M) (F : ℝ)
    {F₀ Fiber : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
    [TopologicalSpace Fiber] [ChartedSpace F₀ Fiber] [IsManifold 𝓘(ℝ, F₀) ∞ Fiber]
    [CompactSpace Fiber] [T2Space Fiber] [PreconnectedSpace Fiber]
    (gFiber : SmoothRiemannianMetric 𝓘(ℝ, F₀) Fiber) (ι : Fiber → M) (q : Fiber)
    (hRq : 0 < (curvatureRadius S (ι q) s).toReal)
    (hwq : 0 < kernelPotentialCutoffWeight S.base.metric K s T pole F (ι q))
    (hcompare : ∀ z : Fiber,
      (curvatureRadius S (ι q) s).toReal *
        (kernelPotentialCutoffWeight S.base.metric K s T pole F (ι z) /
          kernelPotentialCutoffWeight S.base.metric K s T pole F (ι q)) ^ 4 ≤
        (curvatureRadius S (ι z) s).toReal)
    {κ L : ℝ} (hκ : 0 < κ) (hκfour : (1 / 2 : ℝ) ≤ κ ^ 4) (hL : 0 ≤ L)
    (hosc : ∀ z z' : Fiber,
      (curvatureRadius S (ι q) s).toReal / 2 ≤ (curvatureRadius S (ι z) s).toReal →
      Real.exp (-F / 4) / 2 < Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4) →
      riemannianEDistOf gFiber z z' < ENNReal.ofReal ((curvatureRadius S (ι q) s).toReal / 20) →
      |Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4) -
        Real.exp (-kernelPotential S.base.metric K s T pole (ι z') / 4)| ≤ L)
    {D₀ : ℝ} (hD : 0 < D₀) (m : ℕ) (hm : 20 * D₀ < (m : ℝ))
    (hbudget : (m : ℝ) * L <
      (1 - κ) * kernelPotentialCutoffWeight S.base.metric K s T pole F (ι q)) :
    ∀ z : Fiber, riemannianEDistOf gFiber q z <
      ENNReal.ofReal (D₀ * (curvatureRadius S (ι q) s).toReal) →
      κ * kernelPotentialCutoffWeight S.base.metric K s T pole F (ι q) <
        kernelPotentialCutoffWeight S.base.metric K s T pole F (ι z) ∧
      (curvatureRadius S (ι q) s).toReal / 2 ≤ (curvatureRadius S (ι z) s).toReal := by
  intro z hz
  obtain ⟨x, hx, hxm, hstep⟩ := RicciFlow.Geometry.Metric.exists_short_intrinsic_chain
    gFiber q z hD hRq hz m hm
  have hh := actual_potential_radius_half_bound_along_chain S K s T pole F gFiber ι q
    hRq hwq hcompare hκ hκfour hL hosc m hbudget x hx hstep m le_rfl
  simpa only [hxm] using hh

end RicciFlow.Bamler.Structure
