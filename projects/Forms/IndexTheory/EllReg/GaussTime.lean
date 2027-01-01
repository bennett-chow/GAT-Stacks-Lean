import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Time integrals of the Gaussian factor

Two one-variable facts used to show that the time-integrated residual of a Gaussian column is
smooth in the centre.

* `contDiff_gaussInt`: `E ↦ ∫_{(0,1]} s^m · gaussCut (E/s) ds` is `C^m`, where `gaussCut` is a smooth
  function equal to `u ↦ exp(-u/2)` for `u ≥ 0`. For `E ≥ 0` the integrand is
  `s^m exp(-E/(2s))`, so this is a `C^m` extension of `E ↦ ∫ s^m exp(-E/(2s)) ds` from `[0, ∞)`.
* `contDiffOn_gaussTime`: the function `(s, E) ↦ s^{-i} exp(-E/(2s))` for `s > 0`, extended by zero
  for `s ≤ 0`, is smooth on `{s > 0} ∪ {E > 0}`.
-/

noncomputable section

open Set Filter MeasureTheory Real
open scoped ContDiff Topology

namespace IndexTheory

namespace EllReg

/-- A smooth function equal to `u ↦ exp (-u / 2)` for `u ≥ 0` and to zero for `u ≤ -1`. -/
def gaussCut (u : ℝ) : ℝ := smoothTransition (u + 1) * exp (-u / 2)

theorem contDiff_gaussCut {n : ℕ∞} : ContDiff ℝ n gaussCut := by
  unfold gaussCut
  exact (smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    ((contDiff_neg.div_const 2).exp)

theorem gaussCut_of_nonneg {u : ℝ} (hu : 0 ≤ u) : gaussCut u = exp (-u / 2) := by
  unfold gaussCut
  rw [smoothTransition.one_of_one_le (by linarith), one_mul]

theorem gaussCut_of_le {u : ℝ} (hu : u ≤ -1) : gaussCut u = 0 := by
  unfold gaussCut
  rw [smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem continuous_iteratedDeriv_gaussCut (j : ℕ) : Continuous (iteratedDeriv j gaussCut) :=
  (contDiff_gaussCut (n := ⊤)).continuous_iteratedDeriv j (by exact_mod_cast le_top)

theorem hasDerivAt_iteratedDeriv_gaussCut (j : ℕ) (u : ℝ) :
    HasDerivAt (iteratedDeriv j gaussCut) (iteratedDeriv (j + 1) gaussCut u) u := by
  rw [iteratedDeriv_succ]
  exact ((contDiff_gaussCut (n := ⊤)).differentiable_iteratedDeriv j
    (by exact_mod_cast WithTop.coe_lt_top _) u).hasDerivAt

private theorem iteratedDeriv_eq_of_eventuallyEq {f g : ℝ → ℝ} {u : ℝ} (j : ℕ)
    (h : f =ᶠ[𝓝 u] g) : iteratedDeriv j f u = iteratedDeriv j g u := by
  rw [← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ]
  exact Filter.EventuallyEq.iteratedDerivWithin_eq (by rwa [nhdsWithin_univ]) h.self_of_nhds

/-- Every derivative of `gaussCut` is bounded. -/
theorem exists_bound_iteratedDeriv_gaussCut (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |iteratedDeriv j gaussCut u| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_iteratedDeriv_gaussCut j).continuousOn
  refine ⟨max C₀ 1, le_max_of_le_right zero_le_one, fun u => ?_⟩
  rcases lt_or_ge 1 u with hu | hu
  · have hev : gaussCut =ᶠ[𝓝 u] fun v => exp ((-1 / 2) * v) := by
      filter_upwards [lt_mem_nhds (show (0 : ℝ) < u by linarith)] with v hv
      rw [gaussCut_of_nonneg hv.le]
      ring_nf
    rw [iteratedDeriv_eq_of_eventuallyEq j hev, iteratedDeriv_exp_const_mul]
    refine le_max_of_le_right ?_
    rw [abs_mul, abs_pow, abs_of_pos (exp_pos _)]
    have h1 : |(-1 / 2 : ℝ)| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) (by norm_num [abs_of_neg])
    have h2 : exp ((-1 / 2) * u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    calc |(-1 / 2 : ℝ)| ^ j * exp ((-1 / 2) * u) ≤ 1 * 1 :=
          mul_le_mul h1 h2 (exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  · rcases lt_or_ge u (-2) with hu' | hu'
    · have hev : gaussCut =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [gt_mem_nhds (show u < -1 by linarith)] with v hv
        exact gaussCut_of_le hv.le
      rw [iteratedDeriv_eq_of_eventuallyEq j hev, iteratedDeriv_const]
      split_ifs <;> simp
    · have := hC₀ u ⟨hu', hu⟩
      rw [Real.norm_eq_abs] at this
      exact le_max_of_le_left this

/-- The integrand family of the time integral and its `E`-derivatives. -/
def gaussInt (m j : ℕ) (E : ℝ) : ℝ :=
  ∫ s in Ioc (0 : ℝ) 1, s ^ (m - j) * iteratedDeriv j gaussCut (E / s)

private theorem aestronglyMeasurable_gaussIntegrand (k j : ℕ) (E : ℝ) :
    AEStronglyMeasurable (fun s : ℝ => s ^ k * iteratedDeriv j gaussCut (E / s))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
  refine Measurable.aestronglyMeasurable ?_
  exact (measurable_id.pow_const k).mul
    ((continuous_iteratedDeriv_gaussCut j).measurable.comp (measurable_const.div measurable_id))

private theorem norm_gaussIntegrand_le {k j : ℕ} {C : ℝ}
    (hC : ∀ u : ℝ, |iteratedDeriv j gaussCut u| ≤ C) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (E : ℝ) :
    ‖s ^ k * iteratedDeriv j gaussCut (E / s)‖ ≤ C := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hs.1]
  calc s ^ k * |iteratedDeriv j gaussCut (E / s)| ≤ 1 * C :=
        mul_le_mul (pow_le_one₀ hs.1.le hs.2) (hC _) (abs_nonneg _) zero_le_one
    _ = C := one_mul C

theorem hasDerivAt_gaussInt {m j : ℕ} (hj : j < m) (E : ℝ) :
    HasDerivAt (gaussInt m j) (gaussInt m (j + 1) E) E := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedDeriv_gaussCut (j + 1)
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have hmem : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)), s ∈ Ioc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  obtain ⟨C', -, hC'⟩ := exists_bound_iteratedDeriv_gaussCut j
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (F := fun E' s => s ^ (m - j) * iteratedDeriv j gaussCut (E' / s))
    (F' := fun E' s => s ^ (m - (j + 1)) * iteratedDeriv (j + 1) gaussCut (E' / s))
    (x₀ := E) (bound := fun _ => C) univ_mem
    (Eventually.of_forall (fun E' => aestronglyMeasurable_gaussIntegrand _ _ E'))
    (Integrable.of_bound (aestronglyMeasurable_gaussIntegrand _ _ E) C'
      (hmem.mono (fun s hs => norm_gaussIntegrand_le hC' hs E)))
    (aestronglyMeasurable_gaussIntegrand _ _ E)
    (hmem.mono (fun s hs E' _ => norm_gaussIntegrand_le hC hs E'))
    (integrable_const C)
    (hmem.mono (fun s hs E' _ => by
      have hs0 : s ≠ 0 := hs.1.ne'
      have hd := ((hasDerivAt_iteratedDeriv_gaussCut j (E' / s)).comp E'
        ((hasDerivAt_id E').div_const s)).const_mul (s ^ (m - j))
      convert! hd using 1
      have hmj : m - j = (m - (j + 1)) + 1 := by omega
      rw [hmj, pow_succ]
      field_simp))
  exact h.2

theorem continuous_gaussInt (m : ℕ) : Continuous (gaussInt m m) := by
  obtain ⟨C, -, hC⟩ := exists_bound_iteratedDeriv_gaussCut m
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have hmem : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)), s ∈ Ioc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  refine continuous_of_dominated (bound := fun _ => C)
    (fun E => aestronglyMeasurable_gaussIntegrand _ _ E)
    (fun E => hmem.mono (fun s hs => norm_gaussIntegrand_le hC hs E)) (integrable_const C)
    (Eventually.of_forall (fun s => ?_))
  exact continuous_const.mul
    ((continuous_iteratedDeriv_gaussCut m).comp (continuous_id.div_const s))

theorem contDiff_gaussInt_aux (m : ℕ) :
    ∀ i j : ℕ, i + j = m → ContDiff ℝ i (gaussInt m j) := by
  intro i
  induction i with
  | zero =>
    intro j hj
    simp only [zero_add] at hj
    subst hj
    exact contDiff_zero.mpr (continuous_gaussInt j)
  | succ i ih =>
    intro j hj
    have hjm : j < m := by omega
    rw [show ((i + 1 : ℕ) : WithTop ℕ∞) = (i : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiff_succ_iff_deriv]
    refine ⟨fun E => (hasDerivAt_gaussInt hjm E).differentiableAt, by simp, ?_⟩
    have hd : deriv (gaussInt m j) = gaussInt m (j + 1) :=
      funext (fun E => (hasDerivAt_gaussInt hjm E).deriv)
    rw [hd]
    exact ih (j + 1) (by omega)

/-- **The time integral of the Gaussian factor is `C^m`.** -/
theorem contDiff_gaussInt (m : ℕ) :
    ContDiff ℝ m (fun E => ∫ s in Ioc (0 : ℝ) 1, s ^ m * gaussCut (E / s)) := by
  have h := contDiff_gaussInt_aux m m 0 (add_zero m)
  convert h using 1
  funext E
  simp [gaussInt]

theorem gaussCut_div {E s : ℝ} (hE : 0 ≤ E) (hs : 0 < s) :
    gaussCut (E / s) = exp (-E / (2 * s)) := by
  rw [gaussCut_of_nonneg (div_nonneg hE hs.le)]
  congr 1
  field_simp

/-- The Gaussian factor `s^{-i} exp(-E/(2s))` for `s > 0`, extended by zero. -/
def gaussTime (i : ℕ) (s E : ℝ) : ℝ := if 0 < s then (s⁻¹) ^ i * exp (-E / (2 * s)) else 0

theorem gaussTime_of_pos (i : ℕ) {s : ℝ} (hs : 0 < s) (E : ℝ) :
    gaussTime i s E = (s⁻¹) ^ i * exp (-E / (2 * s)) := by simp [gaussTime, hs]

theorem gaussTime_of_nonpos (i : ℕ) {s : ℝ} (hs : s ≤ 0) (E : ℝ) : gaussTime i s E = 0 := by
  simp [gaussTime, not_lt.mpr hs]

/-- **Flatness of the Gaussian factor at `s = 0` away from `E = 0`.** -/
theorem contDiffOn_gaussTime (i : ℕ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => gaussTime i q.1 q.2) {q | 0 < q.1 ∨ 0 < q.2} := by
  have hpos : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => gaussTime i q.1 q.2) {q | 0 < q.1} := by
    have h : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (q.1⁻¹) ^ i * exp (-q.2 / (2 * q.1)))
        {q | 0 < q.1} := by
      refine ((contDiffOn_fst.inv (fun q hq => (ne_of_gt hq))).pow i).mul ?_
      refine ContDiffOn.exp ?_
      exact contDiffOn_snd.neg.div (contDiffOn_const.mul contDiffOn_fst)
        (fun q hq => by have : 0 < q.1 := hq; positivity)
    exact h.congr (fun q hq => gaussTime_of_pos i hq q.2)
  have hE : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => gaussTime i q.1 q.2) {q | 0 < q.2} := by
    let P : Polynomial ℝ := Polynomial.X ^ i
    have hg : ContDiff ℝ ∞ (fun x : ℝ => P.eval x⁻¹ * expNegInvGlue x) :=
      expNegInvGlue.contDiff_polynomial_eval_inv_mul P
    have h : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ((q.2 / 2)⁻¹) ^ i *
        (P.eval (2 * q.1 / q.2)⁻¹ * expNegInvGlue (2 * q.1 / q.2))) {q | 0 < q.2} := by
      refine (((contDiffOn_snd.div_const 2).inv (fun q hq => by
        have : 0 < q.2 := hq; positivity)).pow i).mul ?_
      exact hg.comp_contDiffOn ((contDiffOn_const.mul contDiffOn_fst).div contDiffOn_snd
        (fun q hq => ne_of_gt hq))
    refine h.congr (fun q hq => ?_)
    have hq2 : 0 < q.2 := hq
    rcases lt_or_ge 0 q.1 with h1 | h1
    · rw [gaussTime_of_pos i h1]
      have hx : 0 < 2 * q.1 / q.2 := by positivity
      simp only [P, Polynomial.eval_pow, Polynomial.eval_X, expNegInvGlue, not_le.mpr hx,
        ite_false]
      rw [← mul_assoc, ← mul_pow]
      congr 2
      · field_simp
      · field_simp
    · rw [gaussTime_of_nonpos i h1, expNegInvGlue.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hq2.le), mul_zero, mul_zero]
  intro q hq
  rcases hq with hq | hq
  · exact (hpos q hq).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds hq))
  · exact (hE q hq).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_snd).mem_nhds hq))

end EllReg

end IndexTheory
