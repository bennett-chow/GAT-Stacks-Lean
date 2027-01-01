/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostLinearGaussianTailStatement
import RicciFlow.Bamler.Structure.AlmostLinearGaussianTailOneSided

/-! # Gaussian tails of almost linear functions

Bamler III, arXiv:2009.03243v2, `Lem_almost_linear_Gaussian`. The constant is
`C = 2 e ^ 3`, which does not depend on the dimension. For `Z < 3` the bound is
trivial; for `Z ≥ 3` the two one-sided tails are added.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

private local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
private local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

/-- Bamler III, `Lem_almost_linear_Gaussian`. -/
theorem lem124 : Lem124Statement := by
  intro n
  refine ⟨2 * Real.exp 3, by positivity, ?_⟩
  intro Z hZ ε hε
  obtain ⟨A, hA_def⟩ : ∃ A, A = Real.exp (2 * Z ^ 2) * Z ^ 2 / 4 + 1 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    have : 0 ≤ Real.exp (2 * Z ^ 2) * Z ^ 2 / 4 := by positivity
    rw [hA_def]
    linarith
  have hApos : 0 < A := by linarith
  refine ⟨min (1 / A) (ε / (4 * Real.exp 2 * A)), lt_min (by positivity) (by positivity), ?_⟩
  intro E H M _ _ _ _ I _ _ _ _ _ _ _ J S K a b r δ x y hS hK hg hflow hr ha hy hgrad hδ hmean
  have hst : b - r ^ 2 < b := by nlinarith [sq_pos_of_pos hr]
  have hprob := hK.isProbabilityMeasure_conjugate ha hst.le le_rfl x
  -- Small `Z`: the bound exceeds one.
  rcases lt_or_ge Z 3 with hZ3 | hZ3
  · refine (prob_le_one).trans (ENNReal.one_le_ofReal.mpr ?_)
    have h1 : 1 ≤ Real.exp 3 * Real.exp (-Z ^ 2 / 4) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    linarith
  -- The super-Ricci inequality of the actual flow.
  have hSR : ∀ q ∈ Ioo (b - r ^ 2) b, ∀ (z : M) (V : TangentSpace I z),
      -2 * ricciTensor (S.base.metric q) z V V ≤
        deriv (fun u => (S.base.metric u).inner z V V) q := by
    intro q hq z V
    have hh := metricDerivAt S hS ⟨q, hflow ⟨ha.trans_lt hq.1, hq.2⟩⟩ z V V
    change HasDerivAt _ (-2 * metricRicciAt (S.base.metric q) z (vec2 V V)) q at hh
    simpa only [SolutionOn.family_metric,
      DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor] using hh.deriv.ge
  -- The real gradient error.
  let g := S.base.metric
  let s := b - r ^ 2
  let N : M → ℝ := fun z => (g s).inner z (gradientFun (g s) y z) (gradientFun (g s) y z)
  have hNc : Continuous N := normGradSqFun_continuous (g s) hy
  have hDi : Integrable (fun z => |N z - 1|) (conjugateKernelMeasure g K b x s) :=
    (hNc.sub continuous_const).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨D, hD_def⟩ : ∃ D, D = ∫ z, |N z - 1| ∂conjugateKernelMeasure g K b x s := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD_def ▸ integral_nonneg (fun z => abs_nonneg _)
  have hDofReal : ENNReal.ofReal D ≤ ENNReal.ofReal δ := by
    rw [hD_def, ofReal_integral_eq_lintegral_ofReal hDi
      (Eventually.of_forall (fun z => abs_nonneg _))]
    exact hgrad
  have hDbar : D ≤ min (1 / A) (ε / (4 * Real.exp 2 * A)) := by
    rcases le_or_gt 0 δ with h0 | h0
    · exact ((ENNReal.ofReal_le_ofReal_iff h0).mp hDofReal).trans hδ
    · rw [ENNReal.ofReal_of_nonpos h0.le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hDofReal
      exact (le_antisymm hDofReal hD0).symm ▸ (lt_min (by positivity) (by positivity)).le
  have hDA : D ≤ 1 / A := hDbar.trans (min_le_left _ _)
  have hD1 : D ≤ 1 := hDA.trans (by rw [div_le_one hApos]; exact hA1)
  -- The two one-sided tails.
  have hup := conjugateKernel_upper_tail_of_almost_linear hK hg hr (by ring) ha le_rfl hSR x hy
    hD0 hD1 hZ3 hD_def.ge hmean
  have hny : ContMDiff I 𝓘(ℝ, ℝ) ∞ (-y) := hy.neg
  have hnD : (∫ z, |(g s).inner z (gradientFun (g s) (-y) z) (gradientFun (g s) (-y) z) - 1|
      ∂conjugateKernelMeasure g K b x s) ≤ D := by
    rw [hD_def]
    apply le_of_eq
    apply integral_congr_ae
    refine Eventually.of_forall (fun z => ?_)
    simp only [gradientFun_neg (g s) (hy.mdifferentiable (by simp) z), map_neg,
      neg_apply, neg_neg, N]
  have hnmean : (∫ z, (-y) z ∂conjugateKernelMeasure g K b x s) = 0 := by
    simp only [Pi.neg_apply, integral_neg, neg_eq_zero]
    exact hmean
  have hlow := conjugateKernel_upper_tail_of_almost_linear hK hg hr (by ring) ha le_rfl hSR x
    hny hD0 hD1 hZ3 hnD hnmean
  -- The arithmetic.
  obtain ⟨X0, hX0⟩ : ∃ X0, X0 = D * Real.exp (2 * Z ^ 2) * Z ^ 2 / 4 := ⟨_, rfl⟩
  have hX0n : 0 ≤ X0 := by rw [hX0]; positivity
  have hX0A : X0 ≤ D * A := by
    rw [hX0, hA_def]; nlinarith
  have hX01 : X0 ≤ 1 := hX0A.trans (by
    calc D * A ≤ 1 / A * A := mul_le_mul_of_nonneg_right hDA hApos.le
      _ = 1 := by field_simp)
  have hexp : Real.exp X0 ≤ 1 + 2 * X0 := by
    have h := Real.abs_exp_sub_one_le (x := X0) (by rw [abs_of_nonneg hX0n]; exact hX01)
    rw [abs_of_nonneg hX0n] at h
    linarith [le_abs_self (Real.exp X0 - 1)]
  have hside : Real.exp (2 - Z ^ 2 / 4 + D * Real.exp (2 * Z ^ 2) * Z ^ 2 / 4) ≤
      Real.exp 2 * Real.exp (-Z ^ 2 / 4) + 2 * Real.exp 2 * X0 := by
    rw [← hX0, Real.exp_add, Real.exp_sub, div_eq_mul_inv (Real.exp 2), ← Real.exp_neg,
      show -(Z ^ 2 / 4) = -Z ^ 2 / 4 by ring]
    have hz : Real.exp (-Z ^ 2 / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : 0 < Real.exp 2 * Real.exp (-Z ^ 2 / 4) := by positivity
    calc Real.exp 2 * Real.exp (-Z ^ 2 / 4) * Real.exp X0
        ≤ Real.exp 2 * Real.exp (-Z ^ 2 / 4) * (1 + 2 * X0) :=
          mul_le_mul_of_nonneg_left hexp h2.le
      _ ≤ _ := by
          have h3 := mul_le_mul_of_nonneg_left hz
            (by positivity : 0 ≤ 2 * Real.exp 2 * X0)
          linarith
  have hε' : 4 * Real.exp 2 * X0 ≤ ε := by
    have hDε : D ≤ ε / (4 * Real.exp 2 * A) := hDbar.trans (min_le_right _ _)
    have h4 : 0 < 4 * Real.exp 2 := by positivity
    calc 4 * Real.exp 2 * X0 ≤ 4 * Real.exp 2 * (D * A) :=
          mul_le_mul_of_nonneg_left hX0A h4.le
      _ ≤ 4 * Real.exp 2 * (ε / (4 * Real.exp 2 * A) * A) := by gcongr
      _ = ε := by field_simp
  have he23 : Real.exp 2 ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
  have hfin : (conjugateKernelMeasure g K b x s).real {z | Z * r ≤ y z} +
      (conjugateKernelMeasure g K b x s).real {z | Z * r ≤ (-y) z} ≤
      2 * Real.exp 3 * Real.exp (-Z ^ 2 / 4) + ε := by
    have := mul_le_mul_of_nonneg_right he23 (Real.exp_pos (-Z ^ 2 / 4)).le
    linarith
  have hsub : {z | Z * r ≤ |y z|} ⊆ {z | Z * r ≤ y z} ∪ {z | Z * r ≤ (-y) z} := by
    intro z hz
    change Z * r ≤ |y z| at hz
    rcases le_total 0 (y z) with h | h
    · left; change Z * r ≤ y z; rwa [abs_of_nonneg h] at hz
    · right; change Z * r ≤ -y z; rwa [abs_of_nonpos h] at hz
  calc conjugateKernelMeasure g K b x s {z | Z * r ≤ |y z|}
      ≤ conjugateKernelMeasure g K b x s ({z | Z * r ≤ y z} ∪ {z | Z * r ≤ (-y) z}) :=
        measure_mono hsub
    _ ≤ conjugateKernelMeasure g K b x s {z | Z * r ≤ y z} +
        conjugateKernelMeasure g K b x s {z | Z * r ≤ (-y) z} := measure_union_le _ _
    _ = ENNReal.ofReal ((conjugateKernelMeasure g K b x s).real {z | Z * r ≤ y z} +
        (conjugateKernelMeasure g K b x s).real {z | Z * r ≤ (-y) z}) := by
        rw [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg, ofReal_measureReal,
          ofReal_measureReal]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfin

end RicciFlow.Bamler.Structure
