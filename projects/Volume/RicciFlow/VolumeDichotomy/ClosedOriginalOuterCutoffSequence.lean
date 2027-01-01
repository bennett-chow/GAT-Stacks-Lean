/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSliceMetricOuterCutoff
import RicciFlow.VolumeDichotomy.ClosedRegularHeatSingularFlux

/-! # Removing the outer spatial cutoff on the original regular slice

The cutoff equals one at each fixed point for all large radii. Its support
lies in a terminal comparison window and its signed derivative tends to zero
uniformly, with a bound independent of the unit height.
-/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff NNReal ENNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

/-- One exhaustion works for all the transition measures and all the unit
signed gradients on the same prescribed earlier slice. -/
theorem original_outer_cutoffs_with_vanishing_signed_derivative
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q) (full : Q.times = Iic h)
    {H : ℝ≥0} (conc : Q.flow.IsHConcentrated H)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h)
    (w : (closedLimitStrictPast Q full).Slice s) (n : ℕ)
    (V : Opens (SliceManifold (P.originalOpenPairs none).flow s n)) [SigmaCompactSpace V] :
    let F := (P.originalOpenPairs none).flow
    let τ : (P.originalOpenPairs none).times := ⟨s,s.2,full.ge (mem_Iic.mpr s.2.le)⟩
    let g := (SliceManifold.metric F s n).restrictOpen V
    let e (x : V) := SliceManifold.toSlice (F := F) τ.2 x.val
    ∃ (β : ℕ → V → ℝ) (A : ℕ → ℝ≥0) (O : ℕ → ℝ), Tendsto O atTop (𝓝 0) ∧
      (∀ j, 0 ≤ O j) ∧ (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (β j)) ∧ (∀ j x, β j x ∈ Icc 0 1) ∧
      (∀ x, ∀ᶠ j in atTop, β j x = 1) ∧
      (∀ j, ∀ x ∈ support (β j), (⟨s,e x⟩ : (closedLimitStrictPast Q full).SpaceTime) ∈
        closedPastPoleCoverWindow Q full p s (A j)) ∧
      ∀ u : V → ℝ, (∀ x, normGradSqFun g u x = 1) →
        ∀ j x, |g.inner x (gradientFun g u x) (gradientFun g (β j) x)| ≤ O j := by
  intro F τ g e
  let R (j : ℕ) := (j : ℝ≥0) + 1
  let D := 12 * Classical.choose Real.exists_pos_deriv_smoothCutoff_bound
  have hD : 0 < D := mul_pos (by norm_num)
    (Classical.choose_spec Real.exists_pos_deriv_smoothCutoff_bound).1
  obtain ⟨A,cut⟩ := P.original_outer_cutoffs_in_terminal_windows full conc p s w n V
  choose b sm unit low _ window grad using fun j : ℕ => cut (R j) (by dsimp [R]; positivity)
  let β (j : ℕ) (x : V) := 1 - b j x
  let O (j : ℕ) : ℝ := D / (R j : ℝ)
  have small : Tendsto O atTop (𝓝 0) := by
    simpa [O,R,div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul D
  refine ⟨β,fun j => A + 2 * R j,O,small,fun j => div_nonneg hD.le (R j).coe_nonneg,
    fun j => contMDiff_const.sub (sm j),fun j x => ⟨sub_nonneg.mpr (unit j x).2,
    sub_le_self 1 (unit j x).1⟩,?_,window,?_⟩
  · intro x
    let y : (closedLimitStrictPast Q full).Slice s := e x
    obtain ⟨k,hk⟩ := exists_nat_ge (dist w y)
    filter_upwards [eventually_ge_atTop k] with j hj
    have bound : dist w y ≤ (R j : ℝ) :=
      hk.trans ((Nat.cast_le.mpr hj).trans (by dsimp [R]; push_cast; linarith))
    have ed : edist w y ≤ (R j : ℝ≥0∞) := by
      rw [edist_dist,← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal bound
    simp only [β,low j x ed,sub_zero]
  · intro u unitGrad j x
    have deriv := DifferentialGeometry.Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt
      g x (gradientFun g u x) (gradientFun g (b j) x)
    change _ ≤ Real.sqrt (normGradSqFun g u x) * Real.sqrt (normGradSqFun g (b j) x) at deriv
    rw [unitGrad,Real.sqrt_one,one_mul] at deriv
    change |g.inner x _ (gradientFun g (fun y => 1 - b j y) x)| ≤ _
    rw [gradientFun_sub g mdifferentiableAt_const ((sm j).mdifferentiableAt (by simp)),
      gradientFun_const,zero_sub,map_neg,abs_neg]
    exact deriv.trans (grad j x)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
