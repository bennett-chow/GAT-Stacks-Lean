/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.Kernel.EuclideanGaussianIdentification

/-! # Identification of a concentrating Euclidean heat limit with the Gaussian

Step A2 of the parabolic blow-up in Bamler III, arXiv:2009.03243v2, proof of `Thm_NN_in_limit`
(c), l.5317–5325, in forward time. A blow-up limit `w` of a conjugate heat solution at its
concentration point, read in forward time `T = -σ`, is a classical nonnegative solution of
`∂_T w = Δ w` on `(0, ∞) × ℝ^m` (`IsConcentratingHeatLimit`) with

* mass `∫ w(T) ≤ 1`,
* parabolic concentration at `0`: for every `ε > 0` there is `D` with
  `∫_{B̄(0, D√T)} w(T) ≥ 1 - ε` for all `T > 0`,
* bounds on closed positive-time slabs.

`IsConcentratingHeatLimit.eq_heatKernel` proves `w(T, x) = heatKernel T x`: the concentration
and the mass bound give mass exactly `1` and weak convergence of `w(T) dx` to `δ_0` as `T ↓ 0`,
and the repository's Widder-type uniqueness `eq_heatKernel_of_probability_trace` applies.
`heatKernel_one_eq` evaluates `heatKernel 1 x = (4π)^{-m/2} e^{-‖x‖²/4}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace RicciFlow.Analysis.Heat.ChartBlowup

/-- **Concentration gives weak convergence to a Dirac mass.** If for all `ε, η > 0` eventually
`μ_i(B̄(x₀, η)) ≥ 1 - ε`, then `μ_i → δ_{x₀}` weakly. -/
theorem tendsto_diracProba_of_concentrate {V : Type*} [NormedAddCommGroup V]
    [MeasurableSpace V] [BorelSpace V] {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure V} {x₀ : V}
    (h : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∀ᶠ i in l,
      1 - ENNReal.ofReal ε ≤ (μs i : Measure V) (Metric.closedBall x₀ η)) :
    Tendsto μs l (𝓝 (diracProba x₀)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hdirac : ∫ x, f x ∂(diracProba x₀ : Measure V) = f x₀ := by
    change ∫ x, f x ∂(Measure.dirac x₀) = f x₀
    exact integral_dirac' _ _ f.continuous.stronglyMeasurable
  rw [hdirac, Metric.tendsto_nhds]
  intro ε hε
  set C := ‖f‖ with hC
  have hC0 : 0 ≤ C := norm_nonneg _
  obtain ⟨η, hη, hηf⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt (ε / 2)
    (half_pos hε)
  set ε₂ := ε / (4 * (C + 1)) with hε₂
  have hε₂0 : 0 < ε₂ := by positivity
  filter_upwards [h ε₂ hε₂0 (η / 2) (half_pos hη)] with i hi
  set μ : Measure V := (μs i : Measure V)
  set B := Metric.closedBall x₀ (η / 2) with hB
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  -- the complement has small mass
  have hcompl : μ.real Bᶜ ≤ ε₂ := by
    have hsum : μ B + μ Bᶜ = 1 := by
      rw [measure_add_measure_compl hBm, measure_univ]
    have h1 : 1 ≤ μ B + ENNReal.ofReal ε₂ := tsub_le_iff_right.mp hi
    rw [← hsum] at h1
    exact ENNReal.toReal_le_of_le_ofReal hε₂0.le
      ((ENNReal.add_le_add_iff_left (measure_ne_top μ B)).mp h1)
  -- pointwise bound
  have hpt : ∀ x, |f x - f x₀| ≤ ε / 2 + 2 * C * Bᶜ.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ B
    · rw [indicator_of_notMem (by simpa using hx), mul_zero, add_zero]
      have hd : dist x x₀ < η := lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (half_lt_self hη)
      exact (hηf hd).le
    · rw [indicator_of_mem (by simpa using hx), mul_one]
      have h1 : |f x - f x₀| ≤ |f x| + |f x₀| := abs_sub _ _
      have h2 : |f x| ≤ C := by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x
      have h3 : |f x₀| ≤ C := by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x₀
      linarith
  have hfi : Integrable (fun x => f x) μ := f.integrable μ
  have hind : Integrable (Bᶜ.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hBm.compl
  have hint : ∫ x, f x ∂μ - f x₀ = ∫ x, (f x - f x₀) ∂μ := by
    rw [integral_sub hfi (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [Real.dist_eq, hint]
  calc |∫ x, (f x - f x₀) ∂μ| ≤ ∫ x, |f x - f x₀| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, (ε / 2 + 2 * C * Bᶜ.indicator (fun _ => (1 : ℝ)) x) ∂μ :=
        integral_mono (hfi.sub (integrable_const _)).abs
          ((integrable_const _).add (hind.const_mul _)) hpt
    _ = ε / 2 + 2 * C * μ.real Bᶜ := by
        rw [integral_add (integrable_const _) (hind.const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul, integral_indicator_const _ hBm.compl,
          smul_eq_mul, mul_one]
    _ ≤ ε / 2 + 2 * C * ε₂ := by gcongr
    _ < ε := by
        have : 2 * C * ε₂ ≤ ε / 2 * (C / (C + 1)) := by
          rw [hε₂]; field_simp; ring_nf; nlinarith
        have h2 : ε / 2 * (C / (C + 1)) < ε / 2 := by
          have : C / (C + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          nlinarith
        linarith

/-- **A concentrating Euclidean heat limit** (forward time): a classical nonnegative solution of
`∂_T w = Δ w` on `(0, ∞) × ℝ^m` with mass at most `1`, parabolic concentration at `0`, and
bounds on closed positive-time slabs. -/
structure IsConcentratingHeatLimit (m : ℕ) (w : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) : Prop where
  /-- Joint continuity at positive times. -/
  cont : ContinuousOn (Function.uncurry w) (Ioi 0 ×ˢ univ)
  /-- `C²` slices at positive times. -/
  smooth : ∀ T : ℝ, 0 < T → ContDiff ℝ 2 (w T)
  /-- The heat equation at positive times. -/
  equation : ∀ T : ℝ, 0 < T → ∀ x,
    HasDerivAt (fun r => w r x) (Laplacian.laplacian (w T) x) T
  /-- Nonnegativity. -/
  nonneg : ∀ T : ℝ, 0 < T → ∀ x, 0 ≤ w T x
  /-- Mass at most `1`. -/
  mass_le : ∀ T : ℝ, 0 < T → ∫⁻ x, ENNReal.ofReal (w T x) ≤ 1
  /-- Parabolic concentration at `0`. -/
  concentrate : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 0 < T →
    1 - ENNReal.ofReal ε ≤ ∫⁻ x in Metric.closedBall 0 (D * Real.sqrt T), ENNReal.ofReal (w T x)
  /-- Bounds on closed positive-time slabs. -/
  slab : ∀ a b : ℝ, 0 < a → a ≤ b → ∃ B : ℝ, ∀ T ∈ Icc a b, ∀ x, |w T x| ≤ B

namespace IsConcentratingHeatLimit

variable {m : ℕ} {w : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}

/-- Mass exactly `1`. -/
theorem mass_eq_one (hw : IsConcentratingHeatLimit m w) {T : ℝ} (hT : 0 < T) :
    ∫⁻ x, ENNReal.ofReal (w T x) = 1 := by
  refine le_antisymm (hw.mass_le T hT) (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
  obtain ⟨D, -, hD⟩ := hw.concentrate ε (by exact_mod_cast hε)
  have h1 := (hD T hT).trans (setLIntegral_le_lintegral _ _)
  rw [ENNReal.ofReal_coe_nnreal] at h1
  exact tsub_le_iff_right.mp h1

/-- **The Gaussian identification.** A concentrating Euclidean heat limit is the heat kernel. -/
theorem eq_heatKernel (hm : 0 < m) (hw : IsConcentratingHeatLimit m w) {T : ℝ} (hT : 0 < T)
    (x : EuclideanSpace ℝ (Fin m)) : w T x = heatKernel T x := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hT1 : (0 : ℝ) < T + 1 := by linarith
  have key := eq_heatKernel_of_probability_trace (V := EuclideanSpace ℝ (Fin m)) hT1 (w := w) 0
    (hw.cont.mono (prod_mono Ioo_subset_Ioi_self subset_rfl))
    (fun r hr => hw.smooth r hr.1) (fun r hr => hw.equation r hr.1)
    (fun r hr => hw.nonneg r hr.1) (fun r hr => hw.mass_eq_one hr.1)
    (fun a b ha hab _ => hw.slab a b ha hab)
  refine (key ?_ T ⟨hT, by linarith⟩ x).trans (by rw [sub_zero])
  refine tendsto_diracProba_of_concentrate fun ε hε η hη => ?_
  obtain ⟨D, hD, hDc⟩ := hw.concentrate ε hε
  have h0 : Tendsto (fun a : Ioo (0 : ℝ) (T + 1) => (a : ℝ))
      (Filter.comap Subtype.val (𝓝[>] 0)) (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hsmall : ∀ᶠ a : Ioo (0 : ℝ) (T + 1) in Filter.comap Subtype.val (𝓝[>] 0),
      (a : ℝ) < (η / D) ^ 2 := (tendsto_order.mp h0).2 _ (by positivity)
  filter_upwards [hsmall] with a ha
  have hpos : (0 : ℝ) < a := a.2.1
  have hsq : D * Real.sqrt a ≤ η := by
    have h1 : Real.sqrt a < η / D := by
      rw [show η / D = Real.sqrt ((η / D) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_lt_sqrt hpos.le ha
    have := (lt_div_iff₀' hD).mp h1
    linarith
  refine (hDc a hpos).trans ?_
  change _ ≤ (volume.withDensity fun y => ENNReal.ofReal (w a y)) (Metric.closedBall 0 η)
  rw [withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
  exact lintegral_mono_set (Metric.closedBall_subset_closedBall hsq)

end IsConcentratingHeatLimit

/-- `heatKernel 1 x = (4π)^{-m/2} e^{-‖x‖²/4}` on `ℝ^m`. -/
theorem heatKernel_one_eq (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    heatKernel 1 x = (4 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / 4)) := by
  unfold heatKernel baseHeat baseHeatMass heatScale
  rw [Real.sqrt_one, one_pow, inv_one, one_smul, one_mul, finrank_euclideanSpace_fin,
    show Real.pi / (4 : ℝ)⁻¹ = 4 * Real.pi by field_simp, ← Real.rpow_neg (by positivity),
    neg_div]
  congr 2
  ring

end RicciFlow.Analysis.Heat.ChartBlowup
