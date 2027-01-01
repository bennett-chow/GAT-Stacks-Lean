/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.ChartBlowupWidder
import RicciFlow.Analysis.Heat.EuclideanMoserBound

/-! # Slab bounds for nonnegative Euclidean heat solutions of mass at most one

Part of step A1 of the parabolic blow-up in Bamler III, arXiv:2009.03243v2, proof of
`Thm_NN_in_limit` (c), l.5317–5325. A smooth nonnegative solution `w` of `∂_T w = Δ w` on
`(0, ∞) × ℝ^m` with `∫ w(T) ≤ 1` is bounded on every closed slab `[a, b] × ℝ^m`, `a > 0`
(`slab_bound_of_heat`). The bound is uniform in the space variable because the constant of
the proved Euclidean local maximum principle `euclideanMoserBound` does not depend on the centre
of the cylinder. This is the slab field of `IsConcentratingHeatLimit`.

We also record two integral comparisons used to pass mass and concentration to limits.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric MeasureTheory
open RicciFlow.Analysis.Heat.ParabolicInterior RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Topology ENNReal NNReal ContDiff

namespace RicciFlow.Analysis.Heat.ChartBlowup

variable {m : ℕ}

/-- The Euclidean Laplacian in coordinates of the standard basis, as in `cylinderOperator`. -/
theorem laplacian_eq_sum_fderiv_fderiv (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    Laplacian.laplacian f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin m) ℝ i)
      (EuclideanSpace.basisFun (Fin m) ℝ i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin m) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  rfl

/-- **Slab bound.** A nonnegative solution of `∂_T w = Δ w`, jointly smooth at positive times,
with mass at most one, is bounded on every closed positive-time slab. -/
theorem slab_bound_of_heat {w : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hW : ∀ T : ℝ, 0 < T → ∀ x, ContDiffAt ℝ ∞ (Function.uncurry w) (T, x))
    (heq : ∀ T : ℝ, 0 < T → ∀ x,
      HasDerivAt (fun r => w r x) (Laplacian.laplacian (w T) x) T)
    (hnn : ∀ T : ℝ, 0 < T → ∀ x, 0 ≤ w T x)
    (hmass : ∀ T : ℝ, 0 < T → ∫⁻ x, ENNReal.ofReal (w T x) ≤ 1)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ B : ℝ, ∀ T ∈ Icc a b, ∀ x, |w T x| ≤ B := by
  have ha2 : a / 2 < a := half_lt_self ha
  have hab1 : a < b + 1 := by linarith
  obtain ⟨C, hC⟩ := euclideanMoserBound m (a / 2) a (b + 1) 2 1 1 1 1 1 ha2 hab1
    (by norm_num) one_pos le_rfl
  refine ⟨C, fun T hT x => ?_⟩
  have hpos : ∀ t ∈ Icc (a / 2) (b + 1), 0 < t := fun t ht => lt_of_lt_of_le (half_pos ha) ht.1
  refine hC x univ (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) w isOpen_univ (subset_univ _)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ T ⟨hT.1, hT.2.trans (by linarith)⟩ x
    (mem_closedBall_self zero_le_one)
  · intro q hq
    exact (hW q.1 (hpos q.1 hq.1) q.2).contDiffWithinAt
  · intro i j
    exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · intro t _ y _
    exact Matrix.isHermitian_one
  · intro t _ y _ z
    simp [Matrix.one_apply, sq]
  · intro t _ y _ j hj
    have hconst : ∀ c : ℝ,
        ‖iteratedFDeriv ℝ j (fun _ : EuclideanSpace ℝ (Fin m) => c) y‖ ≤ |c| := by
      intro c
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      · rw [iteratedFDeriv_const_of_ne hj0.ne', Pi.zero_apply, norm_zero]
        exact abs_nonneg c
    refine ⟨fun i l => (hconst _).trans ?_, ?_, ?_⟩
    · rw [Matrix.one_apply]
      split_ifs <;> norm_num
    · rw [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact zero_le_one
    · exact (hconst 0).trans (by norm_num)
  · intro t ht y _
    have hd := (heq t (hpos t ht) y).hasDerivWithinAt (s := Icc (a / 2) (b + 1))
    rw [cylinderOperator, hd.derivWithin ((uniqueDiffOn_Icc (by linarith)) t ht),
      laplacian_eq_sum_fderiv_fderiv, map_zero, zero_mul, sub_zero]
    simp [Matrix.one_apply]
  · intro t ht
    calc ∫⁻ y in ball x 2, ENNReal.ofReal (|w t y| ^ (1 : ℝ))
        = ∫⁻ y in ball x 2, ENNReal.ofReal (w t y) := by
          refine lintegral_congr fun y => ?_
          rw [Real.rpow_one, abs_of_nonneg (hnn t (hpos t ht) y)]
      _ ≤ ∫⁻ y, ENNReal.ofReal (w t y) := setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal 1 := by rw [ENNReal.ofReal_one]; exact hmass t (hpos t ht)

/-- **Integral comparison.** If `f ≤ g + δ` on a measurable set `B`, then
`∫_B f⁺ ≤ ∫_B g⁺ + δ |B|`. -/
theorem setLIntegral_ofReal_le_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B : Set X} (hB : MeasurableSet B) {f g : X → ℝ} {δ : ℝ}
    (h : ∀ x ∈ B, f x ≤ g x + δ) :
    ∫⁻ x in B, ENNReal.ofReal (f x) ∂μ ≤
      ∫⁻ x in B, ENNReal.ofReal (g x) ∂μ + ENNReal.ofReal δ * μ B := by
  calc ∫⁻ x in B, ENNReal.ofReal (f x) ∂μ
      ≤ ∫⁻ x in B, (ENNReal.ofReal (g x) + ENNReal.ofReal δ) ∂μ := by
        refine lintegral_mono_ae ((ae_restrict_iff' hB).2 (Eventually.of_forall fun x hx => ?_))
        calc ENNReal.ofReal (f x) ≤ ENNReal.ofReal (g x + δ) := ENNReal.ofReal_le_ofReal (h x hx)
          _ ≤ ENNReal.ofReal (g x) + ENNReal.ofReal δ := ENNReal.ofReal_add_le
    _ = ∫⁻ x in B, ENNReal.ofReal (g x) ∂μ + ENNReal.ofReal δ * μ B := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]

/-- A small enough uniform error costs at most `ofReal η` on a set of finite measure. -/
theorem exists_ofReal_mul_le {V : ℝ≥0∞} (hV : V ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ * V ≤ ENNReal.ofReal η := by
  refine ⟨η / (V.toReal + 1), by positivity, ?_⟩
  have hV' : V = ENNReal.ofReal V.toReal := (ENNReal.ofReal_toReal hV).symm
  calc ENNReal.ofReal (η / (V.toReal + 1)) * V
      = ENNReal.ofReal (η / (V.toReal + 1)) * ENNReal.ofReal V.toReal := by rw [← hV']
    _ = ENNReal.ofReal (η / (V.toReal + 1) * V.toReal) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [ENNReal.toReal_nonneg (a := V)]

end RicciFlow.Analysis.Heat.ChartBlowup
