import IndexTheory.Geometry.CollarModeColumnData
import IndexTheory.Geometry.CollarModeHeatAdj

/-!
Recovered from QSP’s existing `work/della/claude1015/OM/CollarModeColumnDataAdj.lean`.

# Mode data for the strong `Ω⁻` collar columns

The adjoint (`DD*`) copies of the profile-specific parts of `CollarModeColumnData`: derivative
bounds for the adjoint half-line kernel `k^adj_λ` and its cut-off profiles (commutator and time
derivative), and the mode data of the even and odd cylinder, commutator and time-derivative
columns built from `adjProfile`, `adjCommutator` and `adjProfileDt`. The mode data themselves
(`ModeData`) do not involve an orientation.
-/
noncomputable section
open Set MeasureTheory Bundle Manifold DifferentialGeometry TopologicalSpace Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace SpectralEta

/-- **Derivative bounds for the adjoint APS mode kernels in the space variable**: on a compact set of
`u`, `|∂_u^m k_λ(t, u, v)| ≤ C (1 + |λ|)^{m+1} e^{-λ² t}`, uniformly in `λ`. -/
theorem exists_iterDeriv_apsKAdj_le {t : ℝ} (ht : 0 < t) (v : ℝ) (m : ℕ)
    {L : Set ℝ} (hL : IsCompact L) :
    ∃ C, 0 ≤ C ∧ ∀ lam, ∀ u ∈ L, |iteratedDeriv m (fun u => apsHeatKernelAdj lam t u v) u| ≤
      C * (1 + |lam|) ^ (m + 1) * Real.exp (-lam ^ 2 * t) := by
  have hL1 : IsCompact ((fun u => u - v) '' L) := hL.image (continuous_id.sub continuous_const)
  have hL2 : IsCompact ((fun u => u + v) '' L) := hL.image (continuous_id.add continuous_const)
  obtain ⟨S1, hS10, hS1⟩ := exists_abs_iteratedDeriv_freeHeatKernel_le t m hL1
  obtain ⟨S2, hS20, hS2⟩ := exists_abs_iteratedDeriv_freeHeatKernel_le t m hL2
  obtain ⟨CH, hCH0, hCH⟩ := exists_abs_iteratedDeriv_robinTail_le ht hL2 m
  refine ⟨S1 + S2 + CH, by positivity, fun lam u hu => ?_⟩
  have hG := contDiff_freeHeatKernel t
  have g1 : |iteratedDeriv m (freeHeatKernel t) (u - v)| ≤ S1 := hS1 _ ⟨u, hu, rfl⟩
  have g2 : |iteratedDeriv m (freeHeatKernel t) (u + v)| ≤ S2 := hS2 _ ⟨u, hu, rfl⟩
  have e := Real.exp_pos (-lam ^ 2 * t)
  have hpow : 1 ≤ (1 + |lam|) ^ (m + 1) := one_le_pow₀ (by linarith [abs_nonneg lam])
  have hc1 : ContDiffAt ℝ m (fun u => freeHeatKernel t (u - v)) u :=
    ((hG.comp (contDiff_id.sub contDiff_const)).of_le (by simp)).contDiffAt
  have hc2 : ContDiffAt ℝ m (fun u => freeHeatKernel t (u + v)) u :=
    ((hG.comp (contDiff_id.add contDiff_const)).of_le (by simp)).contDiffAt
  rcases le_or_gt 0 lam with hl | hl
  · have hfun : (fun u => apsHeatKernelAdj lam t u v) = fun u =>
        Real.exp (-lam ^ 2 * t) * (freeHeatKernel t (u - v) + freeHeatKernel t (u + v)) -
          |lam| * robinTail t |lam| (u + v) := by
      funext u
      simp only [apsHeatKernelAdj, hl, ↓reduceIte, robinHeatKernel, robinTail]
      ring
    have hc3 : ContDiffAt ℝ m (fun u =>
        Real.exp (-lam ^ 2 * t) * (freeHeatKernel t (u - v) + freeHeatKernel t (u + v))) u :=
      (contDiff_const.mul (((hG.comp (contDiff_id.sub contDiff_const)).add
        (hG.comp (contDiff_id.add contDiff_const))).of_le (by simp))).contDiffAt
    have hc4 : ContDiffAt ℝ m (fun u => |lam| * robinTail t |lam| (u + v)) u :=
      (contDiff_const.mul (((contDiff_robinTail t |lam|).comp
        (contDiff_id.add contDiff_const)).of_le (by simp))).contDiffAt
    rw [hfun, iteratedDeriv_fun_sub hc3 hc4, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_add hc1 hc2,
      iteratedDeriv_comp_sub_const, iteratedDeriv_comp_add_const,
      iteratedDeriv_comp_add_const (f := robinTail t |lam|)]
    have h3 := hCH |lam| (abs_nonneg _) (u + v) ⟨u, hu, rfl⟩
    rw [sq_abs] at h3
    calc |Real.exp (-lam ^ 2 * t) * (iteratedDeriv m (freeHeatKernel t) (u - v) +
          iteratedDeriv m (freeHeatKernel t) (u + v)) -
          |lam| * iteratedDeriv m (robinTail t |lam|) (u + v)|
        ≤ Real.exp (-lam ^ 2 * t) * (S1 + S2) +
            |lam| * (CH * (1 + |lam|) ^ m * Real.exp (-lam ^ 2 * t)) := by
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos e]
            exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add g1 g2)) e.le
          · rw [abs_mul, abs_abs]
            exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ ≤ (S1 + S2 + CH) * (1 + |lam|) ^ (m + 1) * Real.exp (-lam ^ 2 * t) := by
          rw [pow_succ (1 + |lam|) m]
          have ha := abs_nonneg lam
          have hpm : 1 ≤ (1 + |lam|) ^ m := one_le_pow₀ (by linarith)
          have h1 : Real.exp (-lam ^ 2 * t) * (S1 + S2) ≤
              (S1 + S2) * ((1 + |lam|) ^ m * (1 + |lam|)) * Real.exp (-lam ^ 2 * t) := by
            have : 1 ≤ (1 + |lam|) ^ m * (1 + |lam|) := by nlinarith
            nlinarith [mul_nonneg (add_nonneg hS10 hS20) e.le]
          have h2 : |lam| * (CH * (1 + |lam|) ^ m * Real.exp (-lam ^ 2 * t)) ≤
              CH * ((1 + |lam|) ^ m * (1 + |lam|)) * Real.exp (-lam ^ 2 * t) := by
            have hl1 : |lam| ≤ 1 + |lam| := by linarith
            have := mul_le_mul_of_nonneg_left hl1
              (mul_nonneg (mul_nonneg hCH0 (by positivity : (0:ℝ) ≤ (1 + |lam|) ^ m)) e.le)
            nlinarith
          have hr : (S1 + S2 + CH) * ((1 + |lam|) ^ m * (1 + |lam|)) * Real.exp (-lam ^ 2 * t) =
              (S1 + S2) * ((1 + |lam|) ^ m * (1 + |lam|)) * Real.exp (-lam ^ 2 * t) +
                CH * ((1 + |lam|) ^ m * (1 + |lam|)) * Real.exp (-lam ^ 2 * t) := by ring
          rw [hr]
          linarith [h1, h2]
  · have hfun : (fun u => apsHeatKernelAdj lam t u v) = fun u =>
        Real.exp (-lam ^ 2 * t) * (freeHeatKernel t (u - v) - freeHeatKernel t (u + v)) := by
      funext u
      simp only [apsHeatKernelAdj, not_le.mpr hl, ↓reduceIte, dirichletHeatKernel]
    rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub hc1 hc2,
      iteratedDeriv_comp_sub_const, iteratedDeriv_comp_add_const, abs_mul, abs_of_pos e]
    calc Real.exp (-lam ^ 2 * t) * |iteratedDeriv m (freeHeatKernel t) (u - v) -
          iteratedDeriv m (freeHeatKernel t) (u + v)|
        ≤ Real.exp (-lam ^ 2 * t) * (S1 + S2) :=
          mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add g1 g2)) e.le
      _ ≤ (S1 + S2 + CH) * (1 + |lam|) ^ (m + 1) * Real.exp (-lam ^ 2 * t) := by
          nlinarith [mul_nonneg (add_nonneg hS10 hS20) e.le, mul_nonneg hCH0 e.le]

/-- **Cut-off kernel derivatives**: on a compact set of `s`,
`‖∂_s^m [ψ(-s) ∂_u^j k_λ(t, -s, v)]‖ ≤ K (1 + |λ|)^{m+j+1} e^{-λ² t}`, uniformly in `λ`. -/
theorem exists_iterFDeriv_cutoffKAdj_le {t : ℝ} (ht : 0 < t) (v : ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (j m : ℕ) {L : Set ℝ} (hL : IsCompact L) :
    ∃ K, 0 ≤ K ∧ ∀ lam, ∀ s ∈ L,
      ‖iteratedFDeriv ℝ m (fun s => ψ (-s) * iteratedDeriv j (fun u => apsHeatKernelAdj lam t u v) (-s))
        s‖ ≤ K * (1 + |lam|) ^ (m + j + 1) * Real.exp (-lam ^ 2 * t) := by
  have hL' : IsCompact (Neg.neg '' L) := hL.image continuous_neg
  have hψb : ∀ i : ℕ, ∃ B, 0 ≤ B ∧ ∀ s ∈ L, |iteratedDeriv i ψ (-s)| ≤ B := fun i => by
    obtain ⟨B, hB⟩ := hL'.exists_bound_of_continuousOn
      ((hψ.continuous_iteratedDeriv i (by simp)).continuousOn)
    exact ⟨max B 0, le_max_right _ _, fun s hs =>
      (Real.norm_eq_abs _ ▸ hB (-s) ⟨s, hs, rfl⟩).trans (le_max_left _ _)⟩
  have hkb : ∀ i : ℕ, ∃ C, 0 ≤ C ∧ ∀ lam, ∀ s ∈ L,
      |iteratedDeriv i (fun u => apsHeatKernelAdj lam t u v) (-s)| ≤
        C * (1 + |lam|) ^ (i + 1) * Real.exp (-lam ^ 2 * t) := fun i => by
    obtain ⟨C, hC0, hC⟩ := exists_iterDeriv_apsKAdj_le ht v i hL'
    exact ⟨C, hC0, fun lam s hs => hC lam (-s) ⟨s, hs, rfl⟩⟩
  choose B hB0 hB using hψb
  choose C hC0 hC using hkb
  refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * B i * C (m - i + j),
    Finset.sum_nonneg fun i _ => by have := hB0 i; have := hC0 (m - i + j); positivity,
    fun lam s hs => ?_⟩
  have hf : ContDiff ℝ ∞ (fun s => ψ (-s)) := hψ.comp contDiff_neg
  have hg : ContDiff ℝ ∞ (fun s => iteratedDeriv j (fun u => apsHeatKernelAdj lam t u v) (-s)) := by
    rw [iteratedDeriv_eq_iterate]
    exact ((contDiff_apsHeatKernelAdj lam t v).iterate_deriv j).comp contDiff_neg
  have e := Real.exp_pos (-lam ^ 2 * t)
  have h1 : (1 : ℝ) ≤ 1 + |lam| := by linarith [abs_nonneg lam]
  refine (norm_iteratedFDeriv_mul_le hf hg s (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [norm_iteratedFDeriv_comp_neg ψ i s,
    norm_iteratedFDeriv_comp_neg (iteratedDeriv j fun u => apsHeatKernelAdj lam t u v) (m - i) s,
    iteratedDeriv_iteratedDeriv']
  have hb := hB i s hs
  have hk := hC (m - i + j) lam s hs
  have hp : (1 + |lam|) ^ (m - i + j + 1) ≤ (1 + |lam|) ^ (m + j + 1) :=
    pow_le_pow_right₀ h1 (by omega)
  have hc0 := hC0 (m - i + j)
  have hb0 := hB0 i
  have hch : (0 : ℝ) ≤ m.choose i := Nat.cast_nonneg _
  calc (m.choose i : ℝ) * |iteratedDeriv i ψ (-s)| *
        |iteratedDeriv (m - i + j) (fun u => apsHeatKernelAdj lam t u v) (-s)|
      ≤ (m.choose i : ℝ) * B i *
          (C (m - i + j) * (1 + |lam|) ^ (m - i + j + 1) * Real.exp (-lam ^ 2 * t)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb hch) hk (abs_nonneg _) (by positivity)
    _ ≤ (m.choose i : ℝ) * B i *
          (C (m - i + j) * (1 + |lam|) ^ (m + j + 1) * Real.exp (-lam ^ 2 * t)) := by
        gcongr
    _ = (m.choose i : ℝ) * B i * C (m - i + j) * (1 + |lam|) ^ (m + j + 1) *
          Real.exp (-lam ^ 2 * t) := by ring


theorem adjKernelDt_eq (lam v : ℝ) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    adjKernelDt lam v t u =
      deriv (deriv fun y => apsHeatKernelAdj lam t y v) u - lam ^ 2 * apsHeatKernelAdj lam t u v :=
  (hasDerivAt_adjKernelDt lam v ht u).unique (hasDerivAt_apsHeatKernelAdj_time lam ht u v)

/-- Derivative bounds for the cut-off commutator profiles `ψ″(-s) k + 2ψ′(-s) ∂_u k`. -/
theorem exists_iterFDeriv_adjComm_le {t : ℝ} (ht : 0 < t) (v : ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (m : ℕ) {L : Set ℝ} (hL : IsCompact L) :
    ∃ K, 0 ≤ K ∧ ∀ lam, ∀ s ∈ L, ‖iteratedFDeriv ℝ m (adjCommutator ψ lam v t) s‖ ≤
      K * (1 + |lam|) ^ (m + 1 + 1) * Real.exp (-lam ^ 2 * t) := by
  have hψ2 : ContDiff ℝ ∞ (deriv (deriv ψ)) := hψ.iterate_deriv 2
  have hψ1 : ContDiff ℝ ∞ (fun u => 2 * deriv ψ u) := contDiff_const.mul (hψ.iterate_deriv 1)
  obtain ⟨K0, hK00, hK0⟩ := exists_iterFDeriv_cutoffKAdj_le ht v hψ2 0 m hL
  obtain ⟨K1, hK10, hK1⟩ := exists_iterFDeriv_cutoffKAdj_le ht v hψ1 1 m hL
  refine ⟨K0 + K1, by positivity, fun lam s hs => ?_⟩
  have hk := contDiff_apsHeatKernelAdj lam t v
  have hf0 : ContDiff ℝ ∞ (fun s => deriv (deriv ψ) (-s) *
      iteratedDeriv 0 (fun u => apsHeatKernelAdj lam t u v) (-s)) := by
    rw [iteratedDeriv_zero]
    exact (hψ2.comp contDiff_neg).mul (hk.comp contDiff_neg)
  have hf1 : ContDiff ℝ ∞ (fun s => (fun u => 2 * deriv ψ u) (-s) *
      iteratedDeriv 1 (fun u => apsHeatKernelAdj lam t u v) (-s)) := by
    rw [iteratedDeriv_one]
    exact (hψ1.comp contDiff_neg).mul ((hk.iterate_deriv 1).comp contDiff_neg)
  have hfun : adjCommutator ψ lam v t = (fun s => deriv (deriv ψ) (-s) *
      iteratedDeriv 0 (fun u => apsHeatKernelAdj lam t u v) (-s)) + (fun s => (fun u => 2 * deriv ψ u) (-s) *
      iteratedDeriv 1 (fun u => apsHeatKernelAdj lam t u v) (-s)) := by
    funext s
    simp only [adjCommutator, iteratedDeriv_zero, iteratedDeriv_one, Pi.add_apply]
  have e := Real.exp_pos (-lam ^ 2 * t)
  have h1 : (1 : ℝ) ≤ 1 + |lam| := by linarith [abs_nonneg lam]
  have hp : (1 + |lam|) ^ (m + 0 + 1) ≤ (1 + |lam|) ^ (m + 1 + 1) := pow_le_pow_right₀ h1 (by omega)
  rw [hfun, iteratedFDeriv_add_apply (hf0.contDiffAt.of_le (by simp))
    (hf1.contDiffAt.of_le (by simp))]
  refine (norm_add_le _ _).trans ?_
  have a0 := hK0 lam s hs
  have a1 := hK1 lam s hs
  calc _ ≤ K0 * (1 + |lam|) ^ (m + 0 + 1) * Real.exp (-lam ^ 2 * t) +
        K1 * (1 + |lam|) ^ (m + 1 + 1) * Real.exp (-lam ^ 2 * t) := add_le_add a0 a1
    _ ≤ K0 * (1 + |lam|) ^ (m + 1 + 1) * Real.exp (-lam ^ 2 * t) +
        K1 * (1 + |lam|) ^ (m + 1 + 1) * Real.exp (-lam ^ 2 * t) := by gcongr
    _ = (K0 + K1) * (1 + |lam|) ^ (m + 1 + 1) * Real.exp (-lam ^ 2 * t) := by ring

/-- Derivative bounds for the time-derivative profiles `ψ(-s) ∂_t k(t,-s,v)`. -/
theorem exists_iterFDeriv_adjProfileDt_le {t : ℝ} (ht : 0 < t) (v : ℝ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (m : ℕ) {L : Set ℝ} (hL : IsCompact L) :
    ∃ K, 0 ≤ K ∧ ∀ lam, ∀ s ∈ L, ‖iteratedFDeriv ℝ m (adjProfileDt ψ lam v t) s‖ ≤
      K * (1 + |lam|) ^ (m + 2 + 1) * Real.exp (-lam ^ 2 * t) := by
  obtain ⟨K0, hK00, hK0⟩ := exists_iterFDeriv_cutoffKAdj_le ht v hψ 0 m hL
  obtain ⟨K2, hK20, hK2⟩ := exists_iterFDeriv_cutoffKAdj_le ht v hψ 2 m hL
  refine ⟨K0 + K2, by positivity, fun lam s hs => ?_⟩
  have hk := contDiff_apsHeatKernelAdj lam t v
  have hf0 : ContDiff ℝ ∞ (fun s => ψ (-s) *
      iteratedDeriv 0 (fun u => apsHeatKernelAdj lam t u v) (-s)) := by
    rw [iteratedDeriv_zero]
    exact (hψ.comp contDiff_neg).mul (hk.comp contDiff_neg)
  have hf2 : ContDiff ℝ ∞ (fun s => ψ (-s) *
      iteratedDeriv 2 (fun u => apsHeatKernelAdj lam t u v) (-s)) := by
    rw [iteratedDeriv_eq_iterate]
    exact (hψ.comp contDiff_neg).mul ((hk.iterate_deriv 2).comp contDiff_neg)
  have hfun : adjProfileDt ψ lam v t = (fun s => ψ (-s) *
      iteratedDeriv 2 (fun u => apsHeatKernelAdj lam t u v) (-s)) - (fun s => lam ^ 2 *
      (ψ (-s) * iteratedDeriv 0 (fun u => apsHeatKernelAdj lam t u v) (-s))) := by
    funext s
    simp only [adjProfileDt, adjKernelDt_eq lam v ht, iteratedDeriv_zero,
      Pi.sub_apply, iteratedDeriv_succ, iteratedDeriv_zero]
    ring
  have e := Real.exp_pos (-lam ^ 2 * t)
  have h1 : (1 : ℝ) ≤ 1 + |lam| := by linarith [abs_nonneg lam]
  have hl2 : lam ^ 2 ≤ (1 + |lam|) ^ 2 := by nlinarith [sq_abs lam, abs_nonneg lam]
  rw [hfun, iteratedFDeriv_sub_apply (hf2.contDiffAt.of_le (by simp))
    ((contDiff_const.mul hf0).contDiffAt.of_le (by simp))]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_iteratedFDeriv_const_mul]
  have a0 := hK0 lam s hs
  have a2 := hK2 lam s hs
  have hp : (1 + |lam|) ^ 2 * (1 + |lam|) ^ (m + 0 + 1) = (1 + |lam|) ^ (m + 2 + 1) := by
    rw [← pow_add]; congr 1; omega
  calc _ ≤ K2 * (1 + |lam|) ^ (m + 2 + 1) * Real.exp (-lam ^ 2 * t) +
        |lam ^ 2| * (K0 * (1 + |lam|) ^ (m + 0 + 1) * Real.exp (-lam ^ 2 * t)) :=
        add_le_add a2 (mul_le_mul_of_nonneg_left a0 (abs_nonneg _))
    _ ≤ K2 * (1 + |lam|) ^ (m + 2 + 1) * Real.exp (-lam ^ 2 * t) +
        (1 + |lam|) ^ 2 * (K0 * (1 + |lam|) ^ (m + 0 + 1) * Real.exp (-lam ^ 2 * t)) := by
        rw [abs_of_nonneg (sq_nonneg lam)]
        gcongr
    _ = (K0 + K2) * (1 + |lam|) ^ (m + 2 + 1) * Real.exp (-lam ^ 2 * t) := by
        rw [← hp]; ring


theorem contDiff_adjProfileDt {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (lam v : ℝ) {t : ℝ}
    (ht : 0 < t) : ContDiff ℝ ∞ (adjProfileDt ψ lam v t) := by
  have hk := contDiff_apsHeatKernelAdj lam t v
  have hfun : adjProfileDt ψ lam v t = fun s => ψ (-s) *
      (deriv (deriv fun y => apsHeatKernelAdj lam t y v) (-s) - lam ^ 2 * apsHeatKernelAdj lam t (-s) v) := by
    funext s
    simp only [adjProfileDt, adjKernelDt_eq lam v ht]
  rw [hfun]
  exact (hψ.comp contDiff_neg).mul ((((hk.iterate_deriv 2 : ContDiff ℝ ∞ _)).comp contDiff_neg).sub
    (contDiff_const.mul (hk.comp contDiff_neg)))


theorem adjProfileDt_eq_zero_off {ψ : ℝ → ℝ} {R ε : ℝ} (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (lam v t : ℝ) {s : ℝ} (hs : s < -R / 2 ∨ ε < s) :
    adjProfileDt ψ lam v t s = 0 := by
  unfold adjProfileDt
  rcases hs with hs | hs
  · rw [hψ0 (-s) (by linarith), zero_mul]
  · rw [hψε (-s) (by linarith), zero_mul]


end SpectralEta

namespace Collar

section CylColumnFormAdj

open SpectralEta ModeSeries

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

theorem coeffRapid_adjProfile {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) {c : evenSigIdx h oY → ℝ} {C : ℝ} {q : ℕ} (hC : 0 ≤ C)
    (hc : ∀ i, |c i| ≤ C * (evenSigEigenvalue h oY i ^ 2 + 2) ^ q) :
    CoeffRapid (fun i s => c i * adjProfile ψ (evenSigEigenvalue h oY i) u' t s)
      (evenSigEigenvalue h oY) univ := by
  refine coeffRapid_of_poly 0 (summable_modePoly_heat h oY ht) hC hc fun m L hL => ?_
  obtain ⟨K, hK0, hK⟩ := exists_iterFDeriv_cutoffKAdj_le ht u' hψ 0 m hL
  refine ⟨K, hK0, fun i s hs => ?_⟩
  have := hK (evenSigEigenvalue h oY i) s hs
  have hfun : adjProfile ψ (evenSigEigenvalue h oY i) u' t = fun s => ψ (-s) *
      iteratedDeriv 0 (fun u => apsHeatKernelAdj (evenSigEigenvalue h oY i) t u u') (-s) := by
    funext s
    simp [adjProfile]
  rw [hfun]
  simpa using this

/-- Mode data of the even half of the cylinder column at time `t`. -/
theorem modeData_cylEvenAdj {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) (y' : Y) (e : Whitney.Data.EvenFibre WY.n) :
    ModeData h (fun i => evenModeTuple (evenSigForm h oY i)) (evenSigEigenvalue h oY)
      (fun i s => WY.pairCovec h (evenSigForm h oY i) y' e *
        adjProfile ψ (evenSigEigenvalue h oY i) u' t s) :=
  modeData_evenColumn h oY (fun i => contDiff_adjProfile hψ (evenSigEigenvalue h oY i) u' t)
    (fun i => WY.pairCovec h (evenSigForm h oY i) y' e)
    (coeffRapid_adjProfile h oY hψ ht u'
      (exists_abs_pairCovec_le_poly WY h oY e).choose_spec.choose_spec.1
      fun i => (exists_abs_pairCovec_le_poly WY h oY e).choose_spec.choose_spec.2 i y')

/-- Mode data of the odd half of the cylinder column at time `t`. -/
theorem modeData_cylOddAdj {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) (y' : Y) (e' : Whitney.Data.OddFibre WY.n) :
    ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
      (evenSigEigenvalue h oY)
      (fun i s => WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' *
        adjProfile ψ (evenSigEigenvalue h oY i) u' t s) :=
  modeData_oddColumn h oY (fun i => contDiff_adjProfile hψ (evenSigEigenvalue h oY i) u' t)
    (fun i => WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e')
    (coeffRapid_adjProfile h oY hψ ht u'
      (exists_abs_oddPairCovec_le_poly WY h oY e').choose_spec.choose_spec.1
      fun i => (exists_abs_oddPairCovec_le_poly WY h oY e').choose_spec.choose_spec.2 i y')


theorem coeffRapid_adjCommutator {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) {c : evenSigIdx h oY → ℝ} {C : ℝ} {q : ℕ} (hC : 0 ≤ C)
    (hc : ∀ i, |c i| ≤ C * (evenSigEigenvalue h oY i ^ 2 + 2) ^ q) :
    CoeffRapid (fun i s => c i * adjCommutator ψ (evenSigEigenvalue h oY i) u' t s)
      (evenSigEigenvalue h oY) univ :=
  coeffRapid_of_poly 1 (summable_modePoly_heat h oY ht) hC hc fun m L hL => by
    obtain ⟨K, hK0, hK⟩ := exists_iterFDeriv_adjComm_le ht u' hψ m hL
    exact ⟨K, hK0, fun i s hs => hK _ s hs⟩

theorem coeffRapid_adjProfileDt {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) {c : evenSigIdx h oY → ℝ} {C : ℝ} {q : ℕ} (hC : 0 ≤ C)
    (hc : ∀ i, |c i| ≤ C * (evenSigEigenvalue h oY i ^ 2 + 2) ^ q) :
    CoeffRapid (fun i s => c i * adjProfileDt ψ (evenSigEigenvalue h oY i) u' t s)
      (evenSigEigenvalue h oY) univ :=
  coeffRapid_of_poly 2 (summable_modePoly_heat h oY ht) hC hc fun m L hL => by
    obtain ⟨K, hK0, hK⟩ := exists_iterFDeriv_adjProfileDt_le ht u' hψ m hL
    exact ⟨K, hK0, fun i s hs => hK _ s hs⟩

/-- Mode data of the even commutator column. -/
theorem modeData_commEvenAdj {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) (y' : Y) (e : Whitney.Data.EvenFibre WY.n) :
    ModeData h (fun i => evenModeTuple (evenSigForm h oY i)) (evenSigEigenvalue h oY)
      (fun i s => WY.pairCovec h (evenSigForm h oY i) y' e *
        adjCommutator ψ (evenSigEigenvalue h oY i) u' t s) :=
  modeData_evenColumn h oY (fun i => contDiff_adjCommutator hψ (evenSigEigenvalue h oY i) u' t)
    (fun i => WY.pairCovec h (evenSigForm h oY i) y' e)
    (coeffRapid_adjCommutator h oY hψ ht u'
      (exists_abs_pairCovec_le_poly WY h oY e).choose_spec.choose_spec.1
      fun i => (exists_abs_pairCovec_le_poly WY h oY e).choose_spec.choose_spec.2 i y')

/-- Mode data of the odd commutator column. -/
theorem modeData_commOddAdj {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) (y' : Y) (e' : Whitney.Data.OddFibre WY.n) :
    ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
      (evenSigEigenvalue h oY)
      (fun i s => WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' *
        adjCommutator ψ (evenSigEigenvalue h oY i) u' t s) :=
  modeData_oddColumn h oY (fun i => contDiff_adjCommutator hψ (evenSigEigenvalue h oY i) u' t)
    (fun i => WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e')
    (coeffRapid_adjCommutator h oY hψ ht u'
      (exists_abs_oddPairCovec_le_poly WY h oY e').choose_spec.choose_spec.1
      fun i => (exists_abs_oddPairCovec_le_poly WY h oY e').choose_spec.choose_spec.2 i y')

/-- Mode data of the even time-derivative column. -/
theorem modeData_timeEvenAdj {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) (y' : Y) (e : Whitney.Data.EvenFibre WY.n) :
    ModeData h (fun i => evenModeTuple (evenSigForm h oY i)) (evenSigEigenvalue h oY)
      (fun i s => WY.pairCovec h (evenSigForm h oY i) y' e *
        adjProfileDt ψ (evenSigEigenvalue h oY i) u' t s) :=
  modeData_evenColumn h oY
    (fun i => contDiff_adjProfileDt hψ (evenSigEigenvalue h oY i) u' ht)
    (fun i => WY.pairCovec h (evenSigForm h oY i) y' e)
    (coeffRapid_adjProfileDt h oY hψ ht u'
      (exists_abs_pairCovec_le_poly WY h oY e).choose_spec.choose_spec.1
      fun i => (exists_abs_pairCovec_le_poly WY h oY e).choose_spec.choose_spec.2 i y')

/-- Mode data of the odd time-derivative column. -/
theorem modeData_timeOddAdj {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) (y' : Y) (e' : Whitney.Data.OddFibre WY.n) :
    ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
      (evenSigEigenvalue h oY)
      (fun i s => WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' *
        adjProfileDt ψ (evenSigEigenvalue h oY i) u' t s) :=
  modeData_oddColumn h oY
    (fun i => contDiff_adjProfileDt hψ (evenSigEigenvalue h oY i) u' ht)
    (fun i => WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e')
    (coeffRapid_adjProfileDt h oY hψ ht u'
      (exists_abs_oddPairCovec_le_poly WY h oY e').choose_spec.choose_spec.1
      fun i => (exists_abs_oddPairCovec_le_poly WY h oY e').choose_spec.choose_spec.2 i y')

end CylColumnFormAdj

end Collar

end IndexTheory
