/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.FirstContact
import DifferentialGeometry.Analysis.Parabolic.Operator
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import RicciFlow.Analysis.Parabolic.LiYau.QuadraticSource

/-! # Local maximum inequality for a cutoff product -/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- At a positive cutoff contact, the product rule and vanishing spatial
 gradient eliminate the cross term. No global boundedness is assumed. -/
theorem cutoff_product_source_nonneg_at_max
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (X : ℝ → (x : M) → TangentSpace I x)
    {t : ℝ} (ht : 0 < t) {x : M} (hx : I.IsInteriorPoint x)
    (q u : ℝ → M → ℝ)
    (hqt : DifferentiableWithinAt ℝ (fun s => q s x) (Icc 0 t) t)
    (hut : DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 t) t)
    (hqs : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (q t) y)
    (hus : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y)
    (hqg : MDiffAt (T% fun y => gradientFun (G.metric t) (q t) y) x)
    (hug : MDiffAt (T% fun y => gradientFun (G.metric t) (u t) y) x)
    (hqpos : 0 ≤ q t x)
    (hmax : IsLocalMaxOn (fun p : ℝ × M => q p.1 p.2 * u p.1 p.2)
      (Icc 0 t ×ˢ (univ : Set M)) (t, x)) :
    0 ≤ (q t x) ^ 2 * parabolicOperatorWithDrift G t X u t x +
      q t x * u t x * parabolicOperatorWithDrift G t X q t x +
      2 * u t x * (G.metric t).inner x (gradientFun (G.metric t) (q t) x)
        (gradientFun (G.metric t) (q t) x) := by
  let F : ℝ → M → ℝ := fun s y => q s y * u s y
  have hFs : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (F t) y := by
    filter_upwards [hqs, hus] with y hqy huy
    exact hqy.mul huy
  have hFg := mdifferentiableAt_gradientFun_mul (G.metric t) hqs hus hqg hug
  have hneggrad : MDiffAt (T% fun y =>
      gradientFun (I := I) (G.metric t) (fun z => 0 + (0 : ℝ) * t - F t z) y) x := by
    refine (mdifferentiableAt_neg_section hFg).congr_of_eventuallyEq ?_
    filter_upwards [hFs] with y hy
    apply congrArg (fun v => (⟨y, v⟩ : TotalSpace E (TangentSpace I : M → Type _)))
    simp only [gradientFun_sub (G.metric t) mdifferentiableAt_const hy,
      gradientFun_const, zero_sub, Pi.neg_apply]
    rfl
  have hmin : IsLocalMinOn (fun p : ℝ × M => 0 + (0 : ℝ) * p.1 - F p.1 p.2)
      (Icc 0 t ×ˢ (Set.univ : Set M)) (t, x) := by
    filter_upwards [hmax] with p hp
    dsimp only [F]
    linarith only [hp]
  have hψs : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun z => 0 + (0 : ℝ) * t - F t z) y := by
    filter_upwards [hFs] with y hy
    exact mdifferentiableAt_const.sub hy
  have hminP := derivWithin_sub_heatOperatorWithDrift_nonpos_at_spacetime_min
    (I := I) G X (psi := fun s y => 0 + (0 : ℝ) * s - F s y) ht hmin hx
    hψs.self_of_nhds hψs hneggrad
  change parabolicOperatorWithDrift (I := I) G t X
    (fun s y => 0 + (0 : ℝ) * s - F s y) t x ≤ 0 at hminP
  rw [parabolic_affine_sub_nhds t X F 0 0 t x
    ((uniqueDiffOn_Icc ht) t ⟨ht.le, le_rfl⟩) (hqt.mul hut) hFs hFg] at hminP
  have hspace : IsLocalMax (F t) x := by
    have hm := hmax.comp_continuousOn
      (s := Set.univ) (g := fun y : M => (t, y))
      (by intro y hy; exact ⟨⟨ht.le, le_rfl⟩, hy⟩)
      (continuous_const.prodMk continuous_id).continuousOn (Set.mem_univ x)
    rw [isLocalMaxOn_univ_iff] at hm
    filter_upwards [hm] with y hy
    dsimp only [Function.comp_def] at hy
    simpa only [F] using hy
  have hzero := gradientFun_eq_zero_at_spatial_min_of_isInteriorPoint
    (G.metric t) hspace.neg hx hFs.self_of_nhds.neg
  change gradientFun (G.metric t) (-(F t)) x = 0 at hzero
  rw [gradientFun_neg (G.metric t) hFs.self_of_nhds, neg_eq_zero] at hzero
  change gradientFun (G.metric t) (fun y => q t y * u t y) x = 0 at hzero
  rw [gradientFun_mul (G.metric t) hqs.self_of_nhds hus.self_of_nhds] at hzero
  have hcross := congrArg (fun v =>
    (G.metric t).inner x (gradientFun (G.metric t) (q t) x) v) hzero
  simp only [map_add, map_smul, map_zero, smul_eq_mul] at hcross
  have hprod := parabolic_mul_nhds (G := G) t X q u t x hqt hut hqs hus hqg hug
  change parabolicOperatorWithDrift (I := I) G t X F t x = _ at hprod
  have hPF : 0 ≤ parabolicOperatorWithDrift G t X F t x := by
    simpa only [zero_sub, neg_nonpos] using hminP
  have hm := mul_nonneg hqpos hPF
  dsimp only [gradientAt] at hprod
  linear_combination hm + q t x * hprod - 2 * hcross

end RicciFlow.Analysis.Parabolic
