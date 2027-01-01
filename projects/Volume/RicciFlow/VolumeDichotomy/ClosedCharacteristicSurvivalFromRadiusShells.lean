/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicIntegratedShellCost
import RicciFlow.VolumeDichotomy.ClosedCharacteristicLocalizedRadiusCutoff
import RicciFlow.VolumeDichotomy.ClosedCharacteristicSurvivalByPotentialSublevels

/-! # Backward survival from localized positive-radius compactness and shell mass -/
noncomputable section
open Function Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- Integrated mass of order r³√r on the strict radius shell implies almost-everywhere
backward survival. Only open subsets of the shell are tested on each time slab, one
bounded potential sublevel at a time. Transport is used only on the surviving domain. -/
theorem maximal_backward_survival_ae_of_positive_radius_shells
    (G : SmoothRiemannianMetric I M) (τ F : M → ℝ) (sτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (sF : ContMDiff I 𝓘(ℝ) ∞ F) (Z : (x : M) → TangentSpace I x)
    (sZ : ContMDiff I I.tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (conserved : ∀ x, mvfderiv I F x (Z x) = 0)
    (speed : ∀ x, (0 - τ x) * (G.inner x (Z x) (Z x) - 1) ≤ F x)
    {l a b u : ℝ} (la : l < a) (ab : a ≤ b) (bu : b < u) (past : b < 0)
    (μ : Measure M) [SFinite μ] (ν : ℝ → Measure M)
    (R : M → ℝ≥0∞) (initial : ∀ᵐ x ∂μ, τ x = b ∧ 0 < R x)
    (clock : ∀ s ∈ Icc (a - b) 0, ∀ᵐ y ∂ν s, τ y = b + s)
    (transport : ∀ s ∈ Icc (a - b) 0, Measure.map (fun x => maximalIntegralCurve Z x s)
      (μ.restrict {x | s ∈ maximalIntegralCurveInterval Z x}) ≤ ν s)
    (r : ℕ → ℝ) (pos : ∀ n, 0 < r n) (shrink : Tendsto r atTop (𝓝 0))
    (compact : ∀ (k n : ℕ), IsCompact (closure {x | τ x ∈ Ioo l u ∧
      F x < (k : ℝ) + 1 ∧ ENNReal.ofReal (r n) < R x}))
    (D : ℝ) (hD : 0 ≤ D)
    (cut : ∀ n, ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ x, R x ≤ ENNReal.ofReal (r n) → χ x = 0) ∧
      (∀ x, ENNReal.ofReal (2 * r n) ≤ R x → χ x = 1) ∧
      ∀ x, |mvfderiv I χ x (Z x)| ≤ (D / r n ^ 2) * Real.sqrt (G.inner x (Z x) (Z x)))
    (packing : ∀ k : ℕ, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ U : Set M, IsOpen U →
      (∀ y ∈ U, τ y ∈ Icc a b → F y < (k : ℝ) + 1 ∧
        R y ∈ Ioo (ENNReal.ofReal (r n)) (ENNReal.ofReal (2 * r n))) →
      (∫⁻ s in Icc (a - b) 0, ν s U) ≤ ENNReal.ofReal (B * r n ^ 3 * Real.sqrt (r n))) :
    μ {x | a - b ∉ maximalIntegralCurveInterval Z x} = 0 := by
  choose m sm range core localize using fun k : ℕ =>
    exists_localized_radius_cutoff_on_potential_sublevel G τ F sτ sF Z conserved speed la bu past k
  apply maximal_backward_survival_ae_of_localized_cutoff_cost Z sZ μ ν (sub_nonpos.mpr ab)
    transport (fun k x => ENNReal.ofReal |m k x|)
    (fun k => (sm k).continuous.abs.measurable.ennreal_ofReal)
  · filter_upwards [initial] with x hx
    obtain ⟨k,hk⟩ := exists_nat_ge (F x)
    refine ⟨k,?_⟩
    have time : τ x ∈ Icc a b := by rw [hx.1]; exact ⟨ab,le_rfl⟩
    rw [core k x time hk,abs_one,ENNReal.ofReal_one]
    exact zero_lt_one
  · intro k
    obtain ⟨B,volume⟩ := packing k
    choose χ sχ uχ low high bound using cut
    let η (n : ℕ) (x : M) := m k x * χ n x
    have properties (n : ℕ) := localize k R (r n) (D / r n ^ 2)
      (div_nonneg hD (sq_nonneg _)) (compact k n) (χ n) (sχ n) (uχ n) (low n) (high n) (bound n)
    refine ⟨η,fun n => (properties n).1,fun n => (properties n).2.1,?_,?_⟩
    · have small : Tendsto (fun n => ENNReal.ofReal (2 * r n)) atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal (shrink.const_mul 2)
      filter_upwards [initial] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [small.eventually (Iio_mem_nhds hx.2)] with n hn
      rw [show η n x = m k x from (properties n).2.2.1 x hn.le]
    · let C := Real.sqrt (1 + ((k : ℝ) + 1) / (-b))
      have small : Tendsto (fun n => ENNReal.ofReal
          ((D * C) * B * r n * Real.sqrt (r n))) atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal
          ((shrink.const_mul (D * C * B)).mul
            (Real.continuous_sqrt.continuousAt.tendsto.comp shrink))
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
        (.of_forall (fun _ => bot_le))
      filter_upwards [volume] with n shell
      let U := support (fun y => mvfderiv I (η n) y (Z y))
      have op : IsOpen U :=
        (show ContMDiff I 𝓘(ℝ) ∞ (fun y => mvfderiv I (η n) y (Z y)) from
          fun y => mvfderiv_apply_contMDiffAt_of_section (properties n).1.contMDiffAt
            sZ.contMDiffAt).continuous.isOpen_support
      have packed := shell U op (fun y hy ty =>
        ⟨((properties n).2.2.2 y ty hy).1,((properties n).2.2.2 y ty hy).2.1⟩)
      apply characteristic_integrated_shell_cost_le ν _ measurableSet_Icc (fun _ => U)
        (fun _ y => ENNReal.ofReal |mvfderiv I (η n) y (Z y)|)
        (pos n) (mul_nonneg hD (Real.sqrt_nonneg _)) ?_ packed
      intro s hs
      filter_upwards [clock s hs] with y hy
      intro h
      have nonzero : mvfderiv I (η n) y (Z y) ≠ 0 := by
        intro zero
        exact h (by rw [zero,abs_zero,ENNReal.ofReal_zero])
      have time : τ y ∈ Icc a b := by
        rw [hy]
        constructor <;> linarith [hs.1,hs.2]
      obtain ⟨_,_,hb⟩ := (properties n).2.2.2 y time nonzero
      exact ⟨nonzero,ENNReal.ofReal_le_ofReal (hb.trans_eq (by ring))⟩

end RicciFlow.VolumeDichotomy
