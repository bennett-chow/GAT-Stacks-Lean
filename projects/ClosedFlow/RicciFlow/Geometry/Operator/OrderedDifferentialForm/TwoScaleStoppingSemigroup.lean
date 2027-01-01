/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.SlicingStoppingCostOverlap

/-! # Actual long-band prefix errors from two original stopping scales

The two original physical stopping windows cover the entire evolution
window. Their SAME raw costs therefore produce both original semigroup
errors, before any parabolic scaling or constant matrix action.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Two overlapping physical stopping scales produce the long-band error
for BOTH actual original prefixes. No semigroup error is a supplied budget. -/
theorem IsSolutionOn.two_scale_stopping_cost_controls_prefix_semigroup_errors
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} (hS : IsSolutionOn S)
    (y : Fin 2 → ℝ → M → ℝ)
    (hJ : Icc (-4 : ℝ) (-1 / 2) ⊆ J.regular)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc (-4 : ℝ) (-1 / 2) ×ˢ (univ : Set M)))
    (hheat : ∀ i t, t ∈ Icc (-4 : ℝ) (-1 / 2) → ∀ x : M,
      HasDerivWithinAt (fun r => y i r x)
        (laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (y i t) x)
        (Icc (-4 : ℝ) (-1 / 2)) t)
    {K : KernelFunction M} {a b T ρ η ξ L : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hρ : 0 < ρ) (hη : η ∈ Ioo (0 : ℝ) 1)
    (hξ : ξ ∈ Ioc (0 : ℝ) η) (hL : η⁻¹ ≤ L) (hcover : ξ * L ≤ 1)
    (ha : a ≤ T - L * ρ ^ 2) (hTb : T ≤ b)
    (hband : Icc (-4 : ℝ) (-1 / 2) ⊆ Icc a b)
    (hsub : Icc (T - L * ρ ^ 2) (T - ξ * ρ ^ 2) ⊆ Icc (-4 : ℝ) (-1 / 2))
    (p : M) :
    let g := S.base.metric
    let ν := fun t => conjugateKernelMeasure g K T p t
    let s := T - L * ρ ^ 2
    let errorBand := fun U : ℝ → M → ℝ =>
      ∫ t in (T - η⁻¹ * ρ ^ 2)..(T - η * ρ ^ 2), ∫ x,
        |U t x - kernelEvolution g K s (U s) t x| ∂ν t
    let bound := ρ ^ 2 * (η⁻¹ - η) *
      (twoCoordinateStoppingCost g K y T p (T - L * ρ ^ 2) (T - ξ * L * ρ ^ 2) +
        twoCoordinateStoppingCost g K y T p (T - ρ ^ 2) (T - ξ * ρ ^ 2))
    errorBand (regularizedGradientLength g (y 0) 0) ≤ bound ∧
      errorBand (regularizedOrderedTwoJacobian g y 0) ≤ bound := by
  let g := S.base.metric
  let s := T - L * ρ ^ 2
  let v := T - ρ ^ 2
  let w := T - ξ * L * ρ ^ 2
  let d := T - ξ * ρ ^ 2
  let c := T - η⁻¹ * ρ ^ 2
  let e := T - η * ρ ^ 2
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have hinv : 1 < η⁻¹ := (one_lt_inv₀ hη.1).mpr hη.2
  have hL1 : 1 < L := hinv.trans_le hL
  have hL0 : 0 < L := zero_lt_one.trans hL1
  have hξ1 : ξ < 1 := hξ.2.trans_lt hη.2
  have hsv : s ≤ v := by
    have hh := mul_le_mul_of_nonneg_right hL1.le hρ2.le
    dsimp only [s, v]
    linarith only [hh]
  have hvw : v ≤ w := by
    have hh := mul_le_mul_of_nonneg_right hcover hρ2.le
    dsimp only [v, w]
    linarith only [hh]
  have hwd : w ≤ d := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL1.le hξ.1.le) hρ2.le
    dsimp only [w, d]
    nlinarith only [hh]
  have hsw : s < w := by
    have hh := mul_pos (mul_pos (sub_pos.mpr hξ1) hL0) hρ2
    dsimp only [s, w]
    nlinarith only [hh]
  have hvd : v < d := by
    have hh := mul_pos (sub_pos.mpr hξ1) hρ2
    dsimp only [v, d]
    nlinarith only [hh]
  have hdT : d < T := sub_lt_self T (mul_pos hξ.1 hρ2)
  have heT : e < T := sub_lt_self T (mul_pos hη.1 hρ2)
  have hsc : s ≤ c := sub_le_sub_left (mul_le_mul_of_nonneg_right hL hρ2.le) T
  have hce : c < e := by
    have hh := mul_lt_mul_of_pos_right (hη.2.trans hinv) hρ2
    dsimp only [c, e]
    linarith only [hh]
  have hse : s < e := hsc.trans_lt hce
  have hed : e ≤ d :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hξ.2 hρ2.le) T
  have hshort : Icc s e ⊆ Icc (-4 : ℝ) (-1 / 2) :=
    (Icc_subset_Icc le_rfl hed).trans hsub
  have hover := hS.stopping_cost_le_overlapping_windows y hJ hy hheat hK hg ha
    hsv hvw hwd hsw hvd hdT hTb hband hsub p
  have hmono := hS.stopping_cost_mono_subwindow y hJ hy hheat hK hg ha
    (v := s) le_rfl hse hed hdT hTb hband hsub p
  have hcost := hmono.trans hover
  have hsemi := hS.unregularized_prefix_semigroup_errors_le_stopping_cost y hJ hy hheat
    hK hg ha hse hsc hce.le heT hTb hband hshort p
  dsimp only at hsemi ⊢
  have hfactor : e - c = ρ ^ 2 * (η⁻¹ - η) := by dsimp only [e, c]; ring
  have hbound := mul_le_mul_of_nonneg_left hcost (sub_nonneg.mpr hce.le)
  rw [hfactor] at hbound
  exact ⟨hsemi.1.trans (by simpa only [hfactor] using hbound),
    hsemi.2.trans (by simpa only [hfactor] using hbound)⟩
end DifferentialGeometry.PDE.RicciFlow
