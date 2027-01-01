import IndexTheory.Geometry.ModeSeriesEigen3
import IndexTheory.Analysis.APSHalfLineSmooth
import IndexTheory.Analysis.APSModeProfile
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear
import IndexTheory.Geometry.CollarWhitneyMode
import IndexTheory.Geometry.CollarHalfBoundary
import IndexTheory.Geometry.DiracPointwiseGreen
import IndexTheory.Geometry.CollarModeGreen
import IndexTheory.Geometry.APSCylinderUniformBounds
import IndexTheory.Geometry.CollarModeColumn
import IndexTheory.Geometry.APSModeUniformBound
import IndexTheory.Analysis.IntegralSeriesDeriv
import IndexTheory.Geometry.CollarCommutator
import IndexTheory.Analysis.APSKernelDerivBounds
import IndexTheory.Geometry.CollarModeHeat
import IndexTheory.Geometry.CollarNeckTransfer
import IndexTheory.Geometry.CollarNeckWeight

/-!
# Mode data for the strong collar columns

The columns of the carried-over cylinder kernel, its commutator and its time derivative as smooth
mode series on the product collar, with the coefficient bounds the mode-series smoothness theorem
needs and the identification of their Whitney values.
-/
noncomputable section
open Set MeasureTheory Bundle Manifold DifferentialGeometry TopologicalSpace Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace ModeSeries

open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.TensorMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] {ι : Type*}

/-- The zero family has polynomial jet bounds (all jets vanish). -/
theorem jetPolyBounded_zero (g : SmoothRiemannianMetric I M) {k : ℕ} (w : ι → ℝ) :
    JetPolyBounded g (fun _ => (0 : DifferentialForm I M k)) w := by
  intro J
  refine ⟨0, le_rfl, 0, fun i j hj x => ?_⟩
  have h0 : Analysis.smoothFormToTensor g (0 : DifferentialForm I M k) =
      (0 : ℝ) • Analysis.smoothFormToTensor g (0 : DifferentialForm I M k) := by
    rw [map_zero, smul_zero]
  change riemannianFiberNormSq g 0 (k + j) x ((Analysis.Sobolev.iteratedCovGrad g 0 k j
    (Analysis.smoothFormToTensor g (0 : DifferentialForm I M k))).toSection x) ≤ _
  rw [h0, iteratedCovGrad_smul, zero_smul]
  simp only [zero_mul]
  exact (riemannianFiberNormSq_zero g 0 (k + j) x).le

end ModeSeries

namespace SpectralEta

open ModeSeries

/-- **Rapid coefficients from polynomial weights and Gaussian-in-`λ` profiles.** If
`|c_i| ≤ C (λ_i² + 2)^q` and the profiles have `‖∂^m P_i‖ ≤ K (1 + |λ_i|)^{m+1} e^{-λ_i² t}` on
compacts, and `Σ_i (λ_i² + 2)^p e^{-λ_i² t} < ∞` for all `p`, then `c_i P_i` are rapid. -/
theorem coeffRapid_of_poly {ι : Type*} {lam c : ι → ℝ} {P : ι → ℝ → ℝ} {t : ℝ} (j₀ : ℕ)
    (hsum : ∀ p : ℕ, Summable fun i => (lam i ^ 2 + 2) ^ p * Real.exp (-lam i ^ 2 * t))
    {C : ℝ} {q : ℕ} (hC : 0 ≤ C) (hc : ∀ i, |c i| ≤ C * (lam i ^ 2 + 2) ^ q)
    (hP : ∀ (m : ℕ) (L : Set ℝ), IsCompact L → ∃ K, 0 ≤ K ∧ ∀ i, ∀ s ∈ L,
      ‖iteratedFDeriv ℝ m (P i) s‖ ≤ K * (1 + |lam i|) ^ (m + j₀ + 1) * Real.exp (-lam i ^ 2 * t)) :
    CoeffRapid (fun i s => c i * P i s) lam univ := by
  intro m N L hL _
  obtain ⟨K, hK0, hK⟩ := hP m L hL
  have h1 : ∀ i, (1 : ℝ) + |lam i| ≤ lam i ^ 2 + 2 := fun i => by
    nlinarith [sq_abs (lam i), abs_nonneg (lam i)]
  refine ⟨fun i => C * (lam i ^ 2 + 2) ^ q * (K * (1 + |lam i|) ^ (m + j₀ + 1) *
      Real.exp (-lam i ^ 2 * t)), ?_, fun i s hs => ?_⟩
  · refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
      ((hsum (q + (m + j₀ + 1) + N)).mul_left (C * K))
    have hb := h1 i
    have h0 : (0 : ℝ) ≤ 1 + |lam i| := by positivity
    have e := Real.exp_pos (-lam i ^ 2 * t)
    have p1 : (1 + |lam i|) ^ (m + j₀ + 1) ≤ (lam i ^ 2 + 2) ^ (m + j₀ + 1) :=
      pow_le_pow_left₀ h0 hb _
    have p2 : (1 + |lam i|) ^ N ≤ (lam i ^ 2 + 2) ^ N := pow_le_pow_left₀ h0 hb _
    calc C * (lam i ^ 2 + 2) ^ q * (K * (1 + |lam i|) ^ (m + j₀ + 1) *
          Real.exp (-lam i ^ 2 * t)) * (1 + |lam i|) ^ N
        ≤ C * (lam i ^ 2 + 2) ^ q * (K * (lam i ^ 2 + 2) ^ (m + j₀ + 1) *
          Real.exp (-lam i ^ 2 * t)) * (lam i ^ 2 + 2) ^ N := by gcongr
      _ = C * K * ((lam i ^ 2 + 2) ^ (q + (m + j₀ + 1) + N) * Real.exp (-lam i ^ 2 * t)) := by
          rw [pow_add, pow_add]; ring
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_field, norm_mul,
      Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact mul_le_mul (hc i) (hK i s hs) (norm_nonneg _) (by positivity)

end SpectralEta

namespace SpectralEta

theorem kernelTimeDeriv_eq (lam v : ℝ) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    kernelTimeDeriv lam v t u =
      deriv (deriv fun y => apsHeatKernel lam t y v) u - lam ^ 2 * apsHeatKernel lam t u v :=
  (hasDerivAt_kernelTimeDeriv lam v ht u).unique (hasDerivAt_apsHeatKernel_time lam ht u v)

theorem norm_iteratedFDeriv_const_mul (a : ℝ) (f : ℝ → ℝ) (m : ℕ) (s : ℝ) :
    ‖iteratedFDeriv ℝ m (fun s => a * f s) s‖ = |a| * ‖iteratedFDeriv ℝ m f s‖ := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_field, norm_mul,
    Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]

/-- Derivative bounds for the cut-off commutator profiles `ψ″(-s) k + 2ψ′(-s) ∂_u k`. -/
theorem exists_norm_iteratedFDeriv_modeCommutator_le {t : ℝ} (ht : 0 < t) (v : ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (m : ℕ) {L : Set ℝ} (hL : IsCompact L) :
    ∃ K, 0 ≤ K ∧ ∀ lam, ∀ s ∈ L, ‖iteratedFDeriv ℝ m (modeCommutator ψ lam v t) s‖ ≤
      K * (1 + |lam|) ^ (m + 1 + 1) * Real.exp (-lam ^ 2 * t) := by
  have hψ2 : ContDiff ℝ ∞ (deriv (deriv ψ)) := hψ.iterate_deriv 2
  have hψ1 : ContDiff ℝ ∞ (fun u => 2 * deriv ψ u) := contDiff_const.mul (hψ.iterate_deriv 1)
  obtain ⟨K0, hK00, hK0⟩ := exists_norm_iteratedFDeriv_cutoffKernel_le ht v hψ2 0 m hL
  obtain ⟨K1, hK10, hK1⟩ := exists_norm_iteratedFDeriv_cutoffKernel_le ht v hψ1 1 m hL
  refine ⟨K0 + K1, by positivity, fun lam s hs => ?_⟩
  have hk := contDiff_apsHeatKernel lam t v
  have hf0 : ContDiff ℝ ∞ (fun s => deriv (deriv ψ) (-s) *
      iteratedDeriv 0 (fun u => apsHeatKernel lam t u v) (-s)) := by
    rw [iteratedDeriv_zero]
    exact (hψ2.comp contDiff_neg).mul (hk.comp contDiff_neg)
  have hf1 : ContDiff ℝ ∞ (fun s => (fun u => 2 * deriv ψ u) (-s) *
      iteratedDeriv 1 (fun u => apsHeatKernel lam t u v) (-s)) := by
    rw [iteratedDeriv_one]
    exact (hψ1.comp contDiff_neg).mul ((hk.iterate_deriv 1).comp contDiff_neg)
  have hfun : modeCommutator ψ lam v t = (fun s => deriv (deriv ψ) (-s) *
      iteratedDeriv 0 (fun u => apsHeatKernel lam t u v) (-s)) + (fun s => (fun u => 2 * deriv ψ u) (-s) *
      iteratedDeriv 1 (fun u => apsHeatKernel lam t u v) (-s)) := by
    funext s
    simp only [modeCommutator, iteratedDeriv_zero, iteratedDeriv_one, Pi.add_apply]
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
theorem exists_norm_iteratedFDeriv_modeProfileTimeDeriv_le {t : ℝ} (ht : 0 < t) (v : ℝ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (m : ℕ) {L : Set ℝ} (hL : IsCompact L) :
    ∃ K, 0 ≤ K ∧ ∀ lam, ∀ s ∈ L, ‖iteratedFDeriv ℝ m (modeProfileTimeDeriv ψ lam v t) s‖ ≤
      K * (1 + |lam|) ^ (m + 2 + 1) * Real.exp (-lam ^ 2 * t) := by
  obtain ⟨K0, hK00, hK0⟩ := exists_norm_iteratedFDeriv_cutoffKernel_le ht v hψ 0 m hL
  obtain ⟨K2, hK20, hK2⟩ := exists_norm_iteratedFDeriv_cutoffKernel_le ht v hψ 2 m hL
  refine ⟨K0 + K2, by positivity, fun lam s hs => ?_⟩
  have hk := contDiff_apsHeatKernel lam t v
  have hf0 : ContDiff ℝ ∞ (fun s => ψ (-s) *
      iteratedDeriv 0 (fun u => apsHeatKernel lam t u v) (-s)) := by
    rw [iteratedDeriv_zero]
    exact (hψ.comp contDiff_neg).mul (hk.comp contDiff_neg)
  have hf2 : ContDiff ℝ ∞ (fun s => ψ (-s) *
      iteratedDeriv 2 (fun u => apsHeatKernel lam t u v) (-s)) := by
    rw [iteratedDeriv_eq_iterate]
    exact (hψ.comp contDiff_neg).mul ((hk.iterate_deriv 2).comp contDiff_neg)
  have hfun : modeProfileTimeDeriv ψ lam v t = (fun s => ψ (-s) *
      iteratedDeriv 2 (fun u => apsHeatKernel lam t u v) (-s)) - (fun s => lam ^ 2 *
      (ψ (-s) * iteratedDeriv 0 (fun u => apsHeatKernel lam t u v) (-s))) := by
    funext s
    simp only [modeProfileTimeDeriv, kernelTimeDeriv_eq lam v ht, iteratedDeriv_zero,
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

end SpectralEta

namespace SpectralEta

/-- `∂_t` of the free heat kernel: `(x²/4t² - 1/2t) G_t(x)`. -/
theorem hasDerivAt_freeHeatKernel_time {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun τ => freeHeatKernel τ x)
      ((x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * freeHeatKernel t x) t := by
  have hq : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  have h1 : HasDerivAt (fun τ => -x ^ 2 / (4 * τ)) (x ^ 2 / (4 * t ^ 2)) t := by
    have := (hasDerivAt_const t (-x ^ 2)).div ((hasDerivAt_id t).const_mul 4)
      (by simp; positivity)
    convert this using 1
    · funext τ
      rfl
    · simp only [id]
      field_simp
      ring
  have h2 : HasDerivAt (fun τ => Real.sqrt (4 * Real.pi * τ))
      (4 * Real.pi / (2 * Real.sqrt (4 * Real.pi * t))) t := by
    have := (Real.hasDerivAt_sqrt (by positivity : (4 * Real.pi * t) ≠ 0)).comp t
      ((hasDerivAt_id' t).const_mul (4 * Real.pi))
    convert this using 1
    · funext τ
      rfl
    · ring
  have h := (h1.exp).div h2 hq.ne'
  unfold freeHeatKernel
  convert h using 1
  have hs : Real.sqrt (4 * Real.pi * t) ^ 2 = 4 * Real.pi * t := Real.sq_sqrt (by positivity)
  generalize hr : Real.sqrt (4 * Real.pi * t) = r at hs hq ⊢
  have hπ := Real.pi_pos
  have htr : t = r ^ 2 / (4 * Real.pi) := by field_simp; linarith
  rw [htr]
  field_simp

/-- `∂_t` of the Robin tail `e^{a w} erfc(w/(2√t) + a√t)`. -/
theorem hasDerivAt_robinTail_time {t : ℝ} (ht : 0 < t) (a w : ℝ) :
    HasDerivAt (fun τ => robinTail τ a w)
      (Real.exp (a * w) * (-(2 / Real.sqrt Real.pi) *
        Real.exp (-(w / (2 * Real.sqrt t) + a * Real.sqrt t) ^ 2) *
        (-w / (4 * t * Real.sqrt t) + a / (2 * Real.sqrt t)))) t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq := Real.hasDerivAt_sqrt ht.ne'
  have hz : HasDerivAt (fun τ => w / (2 * Real.sqrt τ) + a * Real.sqrt τ)
      (-w / (4 * t * Real.sqrt t) + a / (2 * Real.sqrt t)) t := by
    have h1 := ((hsq.const_mul 2).inv (by positivity : 2 * Real.sqrt t ≠ 0)).const_mul w
    have h2 := hsq.const_mul a
    convert h1.add h2 using 1
    · funext τ; simp [div_eq_mul_inv]
    · have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
      field_simp
      rw [show Real.sqrt t ^ 2 = t from Real.sq_sqrt ht.le]
      ring
  have h := ((hasDerivAt_erfc _).comp t hz).const_mul (Real.exp (a * w))
  unfold robinTail
  convert h using 1
  funext τ
  rfl

/-- **τ-uniform bound for the time derivative of the APS mode kernel** at a fixed point:
`|∂_τ k_λ(τ, u, v)| ≤ C (1 + |λ|)^3 e^{-λ² τ}` for `t₀ ≤ τ ≤ 1`. -/
theorem exists_abs_kernelTimeDeriv_le {t₀ : ℝ} (ht₀ : 0 < t₀) (v A : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ lam τ u, t₀ ≤ τ → τ ≤ 1 → |u| ≤ A →
      |kernelTimeDeriv lam v τ u| ≤ C * (1 + |lam|) ^ 3 * Real.exp (-lam ^ 2 * τ) := by
  set S0 : ℝ := 1 / Real.sqrt (4 * Real.pi * t₀)
  set S1 : ℝ → ℝ := fun x => (x ^ 2 / (4 * t₀ ^ 2) + 1 / (2 * t₀)) * S0
  set Am : ℝ := |A| + |v|
  set S1m : ℝ := (Am ^ 2 / (4 * t₀ ^ 2) + 1 / (2 * t₀)) * S0
  set S2 : ℝ := 2 / Real.sqrt Real.pi * (Am / (4 * t₀ * Real.sqrt t₀) + 1 / (2 * Real.sqrt t₀))
  have hS0 : 0 ≤ S0 := by positivity
  refine ⟨2 * S0 + S1m + S1m + S2, by positivity, fun lam τ u hτ hτ1 hu => ?_⟩
  set w := u + v
  have hS1 : ∀ x, |x| ≤ Am → S1 x ≤ S1m := fun x hx => by
    simp only [S1, S1m]
    have : x ^ 2 ≤ Am ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    gcongr
  have hum : |u - v| ≤ Am :=
    (abs_sub _ _).trans (add_le_add (hu.trans (le_abs_self A)) le_rfl)
  have hwm : |w| ≤ Am := (abs_add_le _ _).trans (add_le_add (hu.trans (le_abs_self A)) le_rfl)
  have hτ0 : 0 < τ := lt_of_lt_of_le ht₀ hτ
  have hsτ : Real.sqrt t₀ ≤ Real.sqrt τ := Real.sqrt_le_sqrt hτ
  have hst0 : 0 < Real.sqrt t₀ := Real.sqrt_pos.mpr ht₀
  -- bounds for the free kernel and its time derivative
  have hG : ∀ x, |freeHeatKernel τ x| ≤ S0 := fun x => by
    unfold freeHeatKernel
    rw [abs_of_nonneg (by positivity)]
    calc Real.exp (-x ^ 2 / (4 * τ)) / Real.sqrt (4 * Real.pi * τ)
        ≤ 1 / Real.sqrt (4 * Real.pi * τ) := by
          gcongr
          exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      _ ≤ S0 := by
          apply one_div_le_one_div_of_le (by positivity)
          exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
  have hdG : ∀ x, |(x ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) * freeHeatKernel τ x| ≤ S1 x := fun x => by
    rw [abs_mul]
    refine mul_le_mul ?_ (hG x) (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    gcongr
  set e := Real.exp (-lam ^ 2 * τ)
  have he : 0 < e := Real.exp_pos _
  have hpow : (1 : ℝ) ≤ (1 + |lam|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg lam])
  have hl2 : lam ^ 2 ≤ (1 + |lam|) ^ 3 := by nlinarith [sq_abs lam, abs_nonneg lam]
  have hl1 : |lam| ≤ (1 + |lam|) ^ 3 := by nlinarith [sq_abs lam, abs_nonneg lam]
  have hexp : HasDerivAt (fun σ => Real.exp (-(lam ^ 2) * σ)) (-(lam ^ 2) * e) τ := by
    have := (Real.hasDerivAt_exp (-(lam ^ 2) * τ)).comp τ
      ((hasDerivAt_id τ).const_mul (-(lam ^ 2)))
    convert this using 1
    · funext σ
      rfl
    · change -(lam ^ 2) * Real.exp (-lam ^ 2 * τ) = Real.exp (-(lam ^ 2) * τ) * (-(lam ^ 2) * 1)
      ring
  have dm := hasDerivAt_freeHeatKernel_time hτ0 (u - v)
  have dp := hasDerivAt_freeHeatKernel_time hτ0 w
  rcases le_or_gt 0 lam with hl | hl
  · have hfun : (fun σ => apsHeatKernel lam σ u v) =
        fun σ => Real.exp (-(lam ^ 2) * σ) * (freeHeatKernel σ (u - v) - freeHeatKernel σ w) := by
      funext σ
      simp only [apsHeatKernel, hl, ↓reduceIte, dirichletHeatKernel, w]
    have hD : HasDerivAt (fun σ => apsHeatKernel lam σ u v)
        (-(lam ^ 2) * e * (freeHeatKernel τ (u - v) - freeHeatKernel τ w) +
          Real.exp (-(lam ^ 2) * τ) * ((((u - v) ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) *
            freeHeatKernel τ (u - v)) - ((w ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) *
              freeHeatKernel τ w))) τ := by
      rw [hfun]
      exact hexp.mul (dm.sub dp)
    rw [(hasDerivAt_kernelTimeDeriv lam v hτ0 u).unique hD]
    have e1 : |-(lam ^ 2) * e * (freeHeatKernel τ (u - v) - freeHeatKernel τ w)| ≤
        lam ^ 2 * e * (2 * S0) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos he]
      gcongr
      exact (abs_sub _ _).trans (by linarith [hG (u - v), hG w])
    have e2 : |Real.exp (-(lam ^ 2) * τ) * ((((u - v) ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) *
        freeHeatKernel τ (u - v)) - ((w ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) * freeHeatKernel τ w))| ≤
        e * (S1 (u - v) + S1 w) := by
      rw [abs_mul, show Real.exp (-(lam ^ 2) * τ) = e from rfl, abs_of_pos he]
      gcongr
      exact (abs_sub _ _).trans (add_le_add (hdG _) (hdG _))
    calc _ ≤ lam ^ 2 * e * (2 * S0) + e * (S1 (u - v) + S1 w) := (abs_add_le _ _).trans
          (add_le_add e1 e2)
      _ ≤ (2 * S0 + S1m + S1m + S2) * (1 + |lam|) ^ 3 * e := by
          have hS2 : 0 ≤ S2 := by positivity
          have hS1' : S1 (u - v) + S1 w ≤ S1m + S1m := add_le_add (hS1 _ hum) (hS1 _ hwm)
          have hS1 : 0 ≤ S1 (u - v) + S1 w := by positivity
          have hP : (0 : ℝ) ≤ (1 + |lam|) ^ 3 := by positivity
          have h1 : lam ^ 2 * e * (2 * S0) ≤ (2 * S0) * (1 + |lam|) ^ 3 * e := by
            calc lam ^ 2 * e * (2 * S0) = lam ^ 2 * (2 * S0 * e) := by ring
              _ ≤ (1 + |lam|) ^ 3 * (2 * S0 * e) :=
                  mul_le_mul_of_nonneg_right hl2 (by positivity)
              _ = _ := by ring
          have h2 : e * (S1 (u - v) + S1 w) ≤ (S1m + S1m) * (1 + |lam|) ^ 3 * e := by
            calc e * (S1 (u - v) + S1 w) = 1 * ((S1 (u - v) + S1 w) * e) := by ring
              _ ≤ (1 + |lam|) ^ 3 * ((S1m + S1m) * e) :=
                  mul_le_mul hpow (mul_le_mul_of_nonneg_right hS1' he.le) (mul_nonneg hS1 he.le)
                    (by positivity)
              _ = _ := by ring
          have h3 : 0 ≤ S2 * ((1 + |lam|) ^ 3 * e) := mul_nonneg hS2 (mul_nonneg hP he.le)
          have hr : (2 * S0 + S1m + S1m + S2) * (1 + |lam|) ^ 3 * e =
              2 * S0 * (1 + |lam|) ^ 3 * e + (S1m + S1m) * (1 + |lam|) ^ 3 * e +
                S2 * ((1 + |lam|) ^ 3 * e) := by ring
          rw [hr]
          linarith
  · set a := |lam| with ha
    have ha0 : 0 ≤ a := abs_nonneg lam
    have ha2 : a ^ 2 = lam ^ 2 := sq_abs lam
    have hn : ¬ 0 ≤ lam := not_le.mpr hl
    have hfun : (fun σ => apsHeatKernel lam σ u v) = fun σ =>
        Real.exp (-(lam ^ 2) * σ) * (freeHeatKernel σ (u - v) + freeHeatKernel σ w) -
          a * robinTail σ a w := by
      funext σ
      simp only [apsHeatKernel, hn, ↓reduceIte, robinHeatKernel, robinTail, w, a]
      ring
    have dR := hasDerivAt_robinTail_time hτ0 a w
    set z' := -w / (4 * τ * Real.sqrt τ) + a / (2 * Real.sqrt τ)
    set z := w / (2 * Real.sqrt τ) + a * Real.sqrt τ
    have hD : HasDerivAt (fun σ => apsHeatKernel lam σ u v)
        (-(lam ^ 2) * e * (freeHeatKernel τ (u - v) + freeHeatKernel τ w) +
          Real.exp (-(lam ^ 2) * τ) * ((((u - v) ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) *
            freeHeatKernel τ (u - v)) + ((w ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) *
              freeHeatKernel τ w)) -
          a * (Real.exp (a * w) * (-(2 / Real.sqrt Real.pi) * Real.exp (-z ^ 2) * z'))) τ := by
      rw [hfun]
      exact (hexp.mul (dm.add dp)).sub (dR.const_mul a)
    rw [(hasDerivAt_kernelTimeDeriv lam v hτ0 u).unique hD]
    have hsτ0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ0
    have hid : Real.exp (a * w) * Real.exp (-z ^ 2) = e * Real.exp (-w ^ 2 / (4 * τ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have hst : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ0.le
      simp only [z]
      rw [← ha2]
      field_simp
      rw [hst]
      ring
    have hg1 : Real.exp (-w ^ 2 / (4 * τ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    have hz' : |z'| ≤ Am / (4 * t₀ * Real.sqrt t₀) + a / (2 * Real.sqrt t₀) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 4 * τ * Real.sqrt τ)]
        exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (mul_le_mul (by linarith) hsτ (le_of_lt hst0) (by positivity))).trans
          (div_le_div_of_nonneg_right hwm (by positivity))
      · rw [abs_div, abs_of_nonneg ha0, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.sqrt τ)]
        exact div_le_div_of_nonneg_left ha0 (by positivity) (by linarith)
    have e1 : |-(lam ^ 2) * e * (freeHeatKernel τ (u - v) + freeHeatKernel τ w)| ≤
        lam ^ 2 * e * (2 * S0) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos he]
      gcongr
      exact (abs_add_le _ _).trans (by linarith [hG (u - v), hG w])
    have e2 : |Real.exp (-(lam ^ 2) * τ) * ((((u - v) ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) *
        freeHeatKernel τ (u - v)) + ((w ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) * freeHeatKernel τ w))| ≤
        e * (S1 (u - v) + S1 w) := by
      rw [abs_mul, show Real.exp (-(lam ^ 2) * τ) = e from rfl, abs_of_pos he]
      gcongr
      exact (abs_add_le _ _).trans (add_le_add (hdG _) (hdG _))
    have e3 : |a * (Real.exp (a * w) * (-(2 / Real.sqrt Real.pi) * Real.exp (-z ^ 2) * z'))| ≤
        e * (2 / Real.sqrt Real.pi * (a * (Am / (4 * t₀ * Real.sqrt t₀)) +
          a ^ 2 / (2 * Real.sqrt t₀))) := by
      have hre : a * (Real.exp (a * w) * (-(2 / Real.sqrt Real.pi) * Real.exp (-z ^ 2) * z')) =
          -(2 / Real.sqrt Real.pi) * a * (Real.exp (a * w) * Real.exp (-z ^ 2)) * z' := by ring
      rw [hre, hid, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity :
        (0:ℝ) < 2 / Real.sqrt Real.pi), abs_of_nonneg ha0, abs_of_pos (by positivity :
        (0:ℝ) < e * Real.exp (-w ^ 2 / (4 * τ)))]
      have hb : e * Real.exp (-w ^ 2 / (4 * τ)) ≤ e := by
        calc e * Real.exp (-w ^ 2 / (4 * τ)) ≤ e * 1 := by gcongr
          _ = e := mul_one e
      calc 2 / Real.sqrt Real.pi * a * (e * Real.exp (-w ^ 2 / (4 * τ))) * |z'|
          ≤ 2 / Real.sqrt Real.pi * a * e *
              (Am / (4 * t₀ * Real.sqrt t₀) + a / (2 * Real.sqrt t₀)) := by
            gcongr
        _ = _ := by ring
    calc _ ≤ lam ^ 2 * e * (2 * S0) + e * (S1 (u - v) + S1 w) +
          e * (2 / Real.sqrt Real.pi * (a * (Am / (4 * t₀ * Real.sqrt t₀)) +
            a ^ 2 / (2 * Real.sqrt t₀))) :=
          (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2)) e3)
      _ ≤ (2 * S0 + S1m + S1m + S2) * (1 + |lam|) ^ 3 * e := by
          have hS1' : S1 (u - v) + S1 w ≤ S1m + S1m := add_le_add (hS1 _ hum) (hS1 _ hwm)
          have hS1 : 0 ≤ S1 (u - v) + S1 w := by positivity
          have hP : (0 : ℝ) ≤ (1 + |lam|) ^ 3 := by positivity
          have hal : a ≤ (1 + |lam|) ^ 3 := hl1
          have ha2l : a ^ 2 ≤ (1 + |lam|) ^ 3 := by rw [ha2]; exact hl2
          have h1 : lam ^ 2 * e * (2 * S0) ≤ (2 * S0) * (1 + |lam|) ^ 3 * e := by
            calc lam ^ 2 * e * (2 * S0) = lam ^ 2 * (2 * S0 * e) := by ring
              _ ≤ (1 + |lam|) ^ 3 * (2 * S0 * e) :=
                  mul_le_mul_of_nonneg_right hl2 (by positivity)
              _ = _ := by ring
          have h2 : e * (S1 (u - v) + S1 w) ≤ (S1m + S1m) * (1 + |lam|) ^ 3 * e := by
            calc e * (S1 (u - v) + S1 w) = 1 * ((S1 (u - v) + S1 w) * e) := by ring
              _ ≤ (1 + |lam|) ^ 3 * ((S1m + S1m) * e) :=
                  mul_le_mul hpow (mul_le_mul_of_nonneg_right hS1' he.le) (mul_nonneg hS1 he.le)
                    (by positivity)
              _ = _ := by ring
          have h3 : e * (2 / Real.sqrt Real.pi * (a * (Am / (4 * t₀ * Real.sqrt t₀)) +
              a ^ 2 / (2 * Real.sqrt t₀))) ≤ S2 * (1 + |lam|) ^ 3 * e := by
            have hX : 0 ≤ Am / (4 * t₀ * Real.sqrt t₀) := by positivity
            have hY : 0 ≤ 1 / (2 * Real.sqrt t₀) := by positivity
            have hc : 0 ≤ 2 / Real.sqrt Real.pi := by positivity
            have i1 : a * (Am / (4 * t₀ * Real.sqrt t₀)) ≤
                (1 + |lam|) ^ 3 * (Am / (4 * t₀ * Real.sqrt t₀)) :=
              mul_le_mul_of_nonneg_right hal hX
            have i2 : a ^ 2 / (2 * Real.sqrt t₀) ≤ (1 + |lam|) ^ 3 * (1 / (2 * Real.sqrt t₀)) := by
              rw [div_eq_mul_one_div]
              exact mul_le_mul_of_nonneg_right ha2l hY
            calc e * (2 / Real.sqrt Real.pi * (a * (Am / (4 * t₀ * Real.sqrt t₀)) +
                  a ^ 2 / (2 * Real.sqrt t₀)))
                ≤ e * (2 / Real.sqrt Real.pi * ((1 + |lam|) ^ 3 * (Am / (4 * t₀ * Real.sqrt t₀)) +
                  (1 + |lam|) ^ 3 * (1 / (2 * Real.sqrt t₀)))) := by gcongr
              _ = S2 * (1 + |lam|) ^ 3 * e := by simp only [S2]; ring
          have hr : (2 * S0 + S1m + S1m + S2) * (1 + |lam|) ^ 3 * e =
              2 * S0 * (1 + |lam|) ^ 3 * e + (S1m + S1m) * (1 + |lam|) ^ 3 * e +
                S2 * (1 + |lam|) ^ 3 * e := by ring
          rw [hr]
          linarith

end SpectralEta

namespace Collar

section PlusWhitney

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

/-- The Whitney vectors of the slices of a collar tuple at `(y, s)`. -/
def whitneySlices
    (Φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) (s : ℝ) (y : Y) :
    Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n :=
  (Whitney.Data.EvenFibre.mk (WY.formVec 0 (slice s Φ.1) y) (WY.formVec 2 (slice s Φ.2.2.1) y),
    Whitney.Data.OddFibre.mk (WY.formVec 1 (slice s Φ.2.1) y) (-WY.formVec 3 (slice s Φ.2.2.2.1) y))

/-- **Whitney value of a pushed-forward `Ω⁺` collar tuple through its slices**: at a neck point
`c(y, t)`, `ι^M(push Φ) = Emb⁺(ι^Y x₀, ι^Y x₂; ι^Y x₁, -ι^Y x₃)` with `x_k = Φ_k|_{s=t}`. -/
theorem formVec4_neckPushT_of_mem_plus {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V)
    {Φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hsupp : TupleNeckSupportedIn c V Φ)
    (hplus : Φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).plus)
    {y : Y} {t : ℝ} (hp : ((y, t) : Y × ℝ) ∈ c.source) (hpV : ((y, t) : Y × ℝ) ∈ V) :
    formVec4 WM (neckPushT c Φ) (c (y, t)) =
      embPlus WY WM h oY c.symm (c (y, t)) (whitneySlices WY Φ t y) := by
  have hplusM := neckPushT_mem_plus hc hsupp hplus
  have hx : c (y, t) ∈ c.target := c.toPartialEquiv.map_source hp
  have hσ : c.symm (c (y, t)) = (y, t) := c.toPartialEquiv.left_inv hp
  set L := (c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ hp).mfderivToContinuousLinearEquiv
    (by simp)
  have key := embPlus_extr_formVec4 WY WM h oY g o c c.open_source c.contMDiffOn hp rfl L
    (fun v => rfl) c.symm c.open_target c.symm.contMDiffOn
    (fun z hz => c.toPartialEquiv.map_target hz) (fun z hz => c.toPartialEquiv.right_inv hz) hx hσ
    (hc.iso _ hpV) (hc.orient _ hp hpV) hplusM
  rw [← key]
  obtain ⟨h0, h1, h2, h3, -⟩ := hsupp
  have e0 := neckSpace_formVec_neckPush WY WM c h0.neckSupported hp
  have e1 := neckSpace_formVec_neckPush WY WM c h1.neckSupported hp
  have e2 := neckSpace_formVec_neckPush WY WM c h2.neckSupported hp
  have e3 := neckSpace_formVec_neckPush WY WM c h3.neckSupported hp
  rw [hσ, extrEven_apply, extrOdd_apply]
  unfold formVec4
  simp only [Whitney.FormFibre4.pr₀_mk, Whitney.FormFibre4.pr₁_mk, Whitney.FormFibre4.pr₂_mk,
    Whitney.FormFibre4.pr₃_mk]
  dsimp only [neckPushT]
  rw [e0, e1, e2, e3]
  rfl

end PlusWhitney

section SeriesWhitney

open ModeSeries

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3) {ι : Type*}

/-- **Whitney slices of a collar mode series**: the Whitney vectors of the slices of
`Σ_i modeForm(a_i, ξ_i)` at `(y, s)` are `Σ_i a_i(s) (V_{ξ_i,ev}(y), V_{ξ_i,odd}(y))`. -/
theorem hasSum_whitneySlices_modeSeriesPlus
    {ξ : ι → DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
      DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3} {w : ι → ℝ} {a : ι → ℝ → ℝ}
    (hd : ModeData h ξ w a) (s : ℝ) (y : Y) :
    HasSum (fun i => a i s • ((WY.pairVec ((ξ i).1, (ξ i).2.2.1) y,
        WY.oddPairVec ((ξ i).2.1, (ξ i).2.2.2) y) :
          Whitney.Data.EvenFibre WY.n × Whitney.Data.OddFibre WY.n))
      (whitneySlices WY (modeSeriesPlus h oY hd) s y) := by
  obtain ⟨s0, s1, s2, s3⟩ := hasSum_slices_modeSeriesPlus h oY hd s y
  have t0 : HasSum (fun i => a i s • WY.ι 0 y ((ξ i).1 y))
      (WY.ι 0 y (slice s (modeSeriesPlus h oY hd).1 y)) := by
    convert s0.mapL (WY.ι 0 y) using 1
    funext i
    exact ((WY.ι 0 y).map_smul (a i s) ((ξ i).1 y)).symm
  have t1 : HasSum (fun i => a i s • WY.ι 1 y ((ξ i).2.1 y))
      (WY.ι 1 y (slice s (modeSeriesPlus h oY hd).2.1 y)) := by
    convert s1.mapL (WY.ι 1 y) using 1
    funext i
    exact ((WY.ι 1 y).map_smul (a i s) ((ξ i).2.1 y)).symm
  have t2 : HasSum (fun i => a i s • WY.ι 2 y ((ξ i).2.2.1 y))
      (WY.ι 2 y (slice s (modeSeriesPlus h oY hd).2.2.1 y)) := by
    convert s2.mapL (WY.ι 2 y) using 1
    funext i
    exact ((WY.ι 2 y).map_smul (a i s) ((ξ i).2.2.1 y)).symm
  have t3' : HasSum (fun i => a i s • WY.ι 3 y ((ξ i).2.2.2 y))
      (-WY.formVec 3 (slice s (modeSeriesPlus h oY hd).2.2.2.1) y) := by
    convert s3.mapL (WY.ι 3 y) using 1
    · funext i
      exact ((WY.ι 3 y).map_smul (a i s) ((ξ i).2.2.2 y)).symm
    · rw [← formVec_neg]
      rfl
  exact (t0.prodMk t2).prodMk (t1.prodMk t3')

end SeriesWhitney

end Collar

namespace Collar

section CylColumnData

open SpectralEta ModeSeries

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

/-- Mode data of the even half of a cylinder column. -/
theorem modeData_evenColumn {P : evenSigIdx h oY → ℝ → ℝ} (hP : ∀ i, ContDiff ℝ ∞ (P i))
    (c : evenSigIdx h oY → ℝ)
    (hr : CoeffRapid (fun i s => c i * P i s) (evenSigEigenvalue h oY) univ) :
    ModeData h (fun i => evenModeTuple (evenSigForm h oY i)) (evenSigEigenvalue h oY)
      (fun i s => c i * P i s) :=
  ⟨jetPolyBounded_evenSig_fst h oY, jetPolyBounded_zero h _, jetPolyBounded_evenSig_snd h oY,
    jetPolyBounded_zero h _, fun i => contDiff_const.mul (hP i), hr⟩

/-- Mode data of the odd half of a cylinder column. -/
theorem modeData_oddColumn {P : evenSigIdx h oY → ℝ → ℝ} (hP : ∀ i, ContDiff ℝ ∞ (P i))
    (c : evenSigIdx h oY → ℝ)
    (hr : CoeffRapid (fun i s => c i * P i s) (evenSigEigenvalue h oY) univ) :
    ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
      (evenSigEigenvalue h oY) (fun i s => c i * P i s) :=
  ⟨jetPolyBounded_zero h _, jetPolyBounded_oddSig_fst h oY, jetPolyBounded_zero h _,
    jetPolyBounded_oddSig_snd h oY, fun i => contDiff_const.mul (hP i), hr⟩

omit [CompactSpace Y] in
/-- `plusOfTuple W` vanishes at `p` when the four components of `W` do. -/
theorem plusOfTuple_vanishes_at
    (W : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3) {p : Y × ℝ}
    (h0 : W.1 p = 0) (h1 : W.2.1 p = 0) (h2 : W.2.2.1 p = 0) (h3 : W.2.2.2 p = 0) :
    TupleVanishesOn (plusOfTuple h oY W) {p} := by
  intro q hq
  rw [mem_singleton_iff] at hq
  subst hq
  have h3' : (-W.2.2.2) q = 0 := by rw [DifferentialForm.neg_apply, h3, smul_zero]
  have z0 : (0 : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) q = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (W.1 + -metricHodgeStarFourForm (productMetric h) (timeFirstOrientation h oY) 0) q = 0
    rw [DifferentialForm.add_apply, h0, DifferentialForm.neg_apply,
      metricHodgeStarFourForm_apply_eq_zero _ _ z0, smul_zero, add_zero]
  · show (W.2.1 + metricHodgeStarThreeForm (productMetric h) (timeFirstOrientation h oY)
      (-W.2.2.2)) q = 0
    rw [DifferentialForm.add_apply, h1, metricHodgeStarThreeForm_apply_eq_zero _ _ h3', add_zero]
  · show (W.2.2.1 + metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h oY)
      W.2.2.1) q = 0
    rw [DifferentialForm.add_apply, h2, metricHodgeStarTwoForm_apply_eq_zero _ _ h2, add_zero]
  · show (-W.2.2.2 + -metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h oY)
      W.2.1) q = 0
    rw [DifferentialForm.add_apply, h3', DifferentialForm.neg_apply,
      metricHodgeStarOneForm_apply_eq_zero _ _ h1, smul_zero, add_zero]
  · show ((0 : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) +
      -metricHodgeStarZeroForm4 (productMetric h) (timeFirstOrientation h oY) W.1) q = 0
    rw [DifferentialForm.add_apply, z0, DifferentialForm.neg_apply,
      metricHodgeStarZeroForm4_apply_eq_zero _ _ h0, smul_zero, add_zero]

/-- A collar mode series vanishes at every point where all its coefficients vanish. -/
theorem modeSeriesPlus_vanishes_at {ι : Type*}
    {ξ : ι → DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
      DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3} {w : ι → ℝ} {a : ι → ℝ → ℝ}
    (hd : ModeData h ξ w a) {p : Y × ℝ} (ha : ∀ i, a i p.2 = 0) :
    TupleVanishesOn (modeSeriesPlus h oY hd) {p} := by
  have hz : ∀ {k : ℕ} (φ : ι → DifferentialForm (𝓡 3) Y k) (hφ : JetPolyBounded h φ w),
      modeSeriesForm h φ w hφ a hd.smooth hd.rapid p = 0 := by
    intro k φ hφ
    rw [modeSeriesForm_apply]
    have : ∀ i, a i p.2 • lift (φ i) p = 0 := fun i => by rw [ha i, zero_smul]
    simp only [this, tsum_zero]
  exact plusOfTuple_vanishes_at h oY (modeSeriesTuple h hd) (hz _ hd.jet₀) (hz _ hd.jet₁)
    (hz _ hd.jet₂) (hz _ hd.jet₃)

end CylColumnData

end Collar

namespace Collar

section CylColumnForm

open SpectralEta ModeSeries

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

/-- Polynomial bound for the even column coefficients `⟨φ_i(y′), e⟩`. -/
theorem exists_abs_pairCovec_le_poly (e : Whitney.Data.EvenFibre WY.n) :
    ∃ C : ℝ, ∃ q : ℕ, 0 ≤ C ∧ ∀ i y',
      |WY.pairCovec h (evenSigForm h oY i) y' e| ≤ C * (evenSigEigenvalue h oY i ^ 2 + 2) ^ q := by
  obtain ⟨Cc, hCc0, hCc⟩ := WY.exists_norm_pairCovec_le h
  obtain ⟨q, B, hB, hρ⟩ := exists_evenModeDensity_le_poly h oY
  refine ⟨Cc * Real.sqrt B * ‖e‖, q, by positivity, fun i y' => ?_⟩
  set X := evenSigEigenvalue h oY i ^ 2 + 2
  have hX : 1 ≤ X ^ q := one_le_pow₀ (by nlinarith [sq_nonneg (evenSigEigenvalue h oY i)])
  have hs : Real.sqrt (evenModeDensity h oY i y') ≤ Real.sqrt B * X ^ q := by
    calc Real.sqrt (evenModeDensity h oY i y') ≤ Real.sqrt (B * X ^ q) := Real.sqrt_le_sqrt (hρ i y')
      _ = Real.sqrt B * Real.sqrt (X ^ q) := Real.sqrt_mul hB _
      _ ≤ Real.sqrt B * X ^ q := by
          gcongr
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith
  rw [← Real.norm_eq_abs]
  calc ‖WY.pairCovec h (evenSigForm h oY i) y' e‖ ≤ ‖WY.pairCovec h (evenSigForm h oY i) y'‖ * ‖e‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (Cc * Real.sqrt (evenModeDensity h oY i y')) * ‖e‖ :=
        mul_le_mul_of_nonneg_right (hCc _ y') (norm_nonneg _)
    _ ≤ (Cc * (Real.sqrt B * X ^ q)) * ‖e‖ := by gcongr
    _ = Cc * Real.sqrt B * ‖e‖ * X ^ q := by ring

/-- Polynomial bound for the odd column coefficients. -/
theorem exists_abs_oddPairCovec_le_poly (e : Whitney.Data.OddFibre WY.n) :
    ∃ C : ℝ, ∃ q : ℕ, 0 ≤ C ∧ ∀ i y',
      |WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e| ≤
        C * (evenSigEigenvalue h oY i ^ 2 + 2) ^ q := by
  obtain ⟨Cc, hCc0, hCc⟩ := WY.exists_norm_oddPairCovec_le h
  obtain ⟨q, B, hB, hρ⟩ := exists_evenModeDensity_le_poly h oY
  refine ⟨Cc * Real.sqrt B * ‖e‖, q, by positivity, fun i y' => ?_⟩
  set X := evenSigEigenvalue h oY i ^ 2 + 2
  have hX : 1 ≤ X ^ q := one_le_pow₀ (by nlinarith [sq_nonneg (evenSigEigenvalue h oY i)])
  have hs : Real.sqrt (evenModeDensity h oY i y') ≤ Real.sqrt B * X ^ q := by
    calc Real.sqrt (evenModeDensity h oY i y') ≤ Real.sqrt (B * X ^ q) := Real.sqrt_le_sqrt (hρ i y')
      _ = Real.sqrt B * Real.sqrt (X ^ q) := Real.sqrt_mul hB _
      _ ≤ Real.sqrt B * X ^ q := by
          gcongr
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith
  have hn := hCc (evenOddStar h oY (evenSigForm h oY i)) y'
  change _ ≤ Cc * Real.sqrt (oddPairDensity h (evenOddStar h oY (evenSigForm h oY i)) y') at hn
  rw [oddPairDensity_evenOddStar] at hn
  rw [← Real.norm_eq_abs]
  calc ‖WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e‖ ≤
        ‖WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y'‖ * ‖e‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (Cc * Real.sqrt (evenModeDensity h oY i y')) * ‖e‖ :=
        mul_le_mul_of_nonneg_right hn (norm_nonneg _)
    _ ≤ (Cc * (Real.sqrt B * X ^ q)) * ‖e‖ := by gcongr
    _ = Cc * Real.sqrt B * ‖e‖ * X ^ q := by ring

/-- The heat weights `Σ_i (λ_i² + 2)^p e^{-λ_i² t}` converge for `t > 0`. -/
theorem summable_modePoly_heat {t : ℝ} (ht : 0 < t) (p : ℕ) :
    Summable fun i => (evenSigEigenvalue h oY i ^ 2 + 2) ^ p *
      Real.exp (-evenSigEigenvalue h oY i ^ 2 * t) := by
  obtain ⟨-, -, -, ⟨c, hc, hgap⟩, ⟨σ, hσ0, hσ⟩⟩ := evenSigEigenvalue_spec h oY
  have hfin : Finite {i // evenSigEigenvalue h oY i = 0} :=
    (evenSigEigenvalue_fiber_finite h oY 0).to_subtype
  obtain ⟨K, n, -, hS⟩ := exists_tsum_modePoly_heat_le (evenSigEigenvalue h oY) hc hgap hσ0 hσ p
  rcases le_or_gt t 1 with ht1 | ht1
  · exact (hS t ht ht1).1
  · refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (hS 1 one_pos le_rfl).1
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [sq_nonneg (evenSigEigenvalue h oY i)]

/-- The cut-off mode profiles `c_i ψ(-s) k_{λ_i}(t, -s, u′)` with polynomial `c_i` are rapid. -/
theorem coeffRapid_modeProfile {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) {c : evenSigIdx h oY → ℝ} {C : ℝ} {q : ℕ} (hC : 0 ≤ C)
    (hc : ∀ i, |c i| ≤ C * (evenSigEigenvalue h oY i ^ 2 + 2) ^ q) :
    CoeffRapid (fun i s => c i * modeProfile ψ (evenSigEigenvalue h oY i) u' t s)
      (evenSigEigenvalue h oY) univ := by
  refine coeffRapid_of_poly 0 (summable_modePoly_heat h oY ht) hC hc fun m L hL => ?_
  obtain ⟨K, hK0, hK⟩ := exists_norm_iteratedFDeriv_cutoffKernel_le ht u' hψ 0 m hL
  refine ⟨K, hK0, fun i s hs => ?_⟩
  have := hK (evenSigEigenvalue h oY i) s hs
  have hfun : modeProfile ψ (evenSigEigenvalue h oY i) u' t = fun s => ψ (-s) *
      iteratedDeriv 0 (fun u => apsHeatKernel (evenSigEigenvalue h oY i) t u u') (-s) := by
    funext s
    simp [modeProfile]
  rw [hfun]
  simpa using this

/-- Mode data of the even half of the cylinder column at time `t`. -/
theorem modeData_cylEven {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) (y' : Y) (e : Whitney.Data.EvenFibre WY.n) :
    ModeData h (fun i => evenModeTuple (evenSigForm h oY i)) (evenSigEigenvalue h oY)
      (fun i s => WY.pairCovec h (evenSigForm h oY i) y' e *
        modeProfile ψ (evenSigEigenvalue h oY i) u' t s) :=
  modeData_evenColumn h oY (fun i => contDiff_modeProfile hψ (evenSigEigenvalue h oY i) u' t)
    (fun i => WY.pairCovec h (evenSigForm h oY i) y' e)
    (coeffRapid_modeProfile h oY hψ ht u'
      (exists_abs_pairCovec_le_poly WY h oY e).choose_spec.choose_spec.1
      fun i => (exists_abs_pairCovec_le_poly WY h oY e).choose_spec.choose_spec.2 i y')

/-- Mode data of the odd half of the cylinder column at time `t`. -/
theorem modeData_cylOdd {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) (y' : Y) (e' : Whitney.Data.OddFibre WY.n) :
    ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
      (evenSigEigenvalue h oY)
      (fun i s => WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' *
        modeProfile ψ (evenSigEigenvalue h oY i) u' t s) :=
  modeData_oddColumn h oY (fun i => contDiff_modeProfile hψ (evenSigEigenvalue h oY i) u' t)
    (fun i => WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e')
    (coeffRapid_modeProfile h oY hψ ht u'
      (exists_abs_oddPairCovec_le_poly WY h oY e').choose_spec.choose_spec.1
      fun i => (exists_abs_oddPairCovec_le_poly WY h oY e').choose_spec.choose_spec.2 i y')

end CylColumnForm

end Collar

namespace Collar

section CylColumnWhitney

open SpectralEta ModeSeries

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

omit [T2Space Y] [CompactSpace Y] in
theorem whitneySlices_add
    (Φ Ψ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4) (s : ℝ) (y : Y) :
    whitneySlices WY (Φ + Ψ) s y = whitneySlices WY Φ s y + whitneySlices WY Ψ s y := by
  have hf : ∀ {k : ℕ} (a b : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k),
      WY.formVec k (slice s (a + b)) y = WY.formVec k (slice s a) y + WY.formVec k (slice s b) y := by
    intro k a b
    unfold Whitney.Data.formVec
    rw [slice_add, DifferentialForm.add_apply]
    exact (WY.ι k y).map_add _ _
  simp only [whitneySlices, Prod.fst_add, Prod.snd_add, hf, neg_add]
  rfl

omit [T2Space Y] [CompactSpace Y] [FiniteDimensional ℝ EM] in
theorem formVec4_neckPushT_eq_zero
    {Φ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4} {V : Set (Y × ℝ)}
    (hΦ : TupleNeckSupportedIn c V Φ) {x : M}
    (hx : x ∈ c.target → TupleVanishesOn Φ {c.symm x}) : formVec4 WM (neckPushT c Φ) x = 0 := by
  have key : ∀ {k : ℕ} {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k},
      NeckSupported c w → (x ∈ c.target → w (c.symm x) = 0) → neckPush c w x = 0 := by
    intro k w hw hx0
    by_cases hxt : x ∈ c.target
    · have e := neckPush_apply_of_mem c hw ⟨x, hxt⟩
      rw [neckPull_apply] at e
      change neckPush c w x = _ at e
      rw [e]
      change (w (c.symm x)).compContinuousLinearMap _ = 0
      rw [hx0 hxt]
      ext v
      rfl
    · exact neckPush_apply_of_not_mem c hxt
  obtain ⟨h0, h1, h2, h3, h4⟩ := hΦ
  have z := fun hxt : x ∈ c.target => hx hxt (c.symm x) rfl
  unfold formVec4 neckPushT
  dsimp only
  rw [key h0.neckSupported fun hxt => (z hxt).1, key h1.neckSupported fun hxt => (z hxt).2.1,
    key h2.neckSupported fun hxt => (z hxt).2.2.1, key h3.neckSupported fun hxt => (z hxt).2.2.2.1,
    key h4.neckSupported fun hxt => (z hxt).2.2.2.2]
  exact Prod.ext (map_zero _) (Prod.ext (map_zero _) (Prod.ext (map_zero _)
    (Prod.ext (map_zero _) (map_zero _))))

omit [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M] in
/-- A collar mode series whose coefficients vanish off `[-R/2, ε]` is neck-supported. -/
theorem tupleNeckSupportedIn_modeSeriesPlus {V : Set (Y × ℝ)} {R ε : ℝ}
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V) {ι : Type*}
    {ξ : ι → DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
      DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3} {w : ι → ℝ} {a : ι → ℝ → ℝ}
    (hd : ModeData h ξ w a) (ha0 : ∀ i s, s < -R / 2 ∨ ε < s → a i s = 0) :
    TupleNeckSupportedIn c V (modeSeriesPlus h oY hd) := by
  have hK : IsCompact ((univ : Set Y) ×ˢ Icc (-R / 2) ε) := isCompact_univ.prod isCompact_Icc
  have hout : ∀ p : Y × ℝ, p ∉ (univ : Set Y) ×ˢ Icc (-R / 2) ε → p.2 < -R / 2 ∨ ε < p.2 := by
    intro p hp
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    exact hp ⟨mem_univ _, hc.1, hc.2⟩
  have hv := fun p hp => modeSeriesPlus_vanishes_at h oY hd (fun i => ha0 i p.2 (hout p hp)) p rfl
  exact ⟨⟨_, hK, hwS, hwV, fun p hp => (hv p hp).1⟩, ⟨_, hK, hwS, hwV, fun p hp => (hv p hp).2.1⟩,
    ⟨_, hK, hwS, hwV, fun p hp => (hv p hp).2.2.1⟩, ⟨_, hK, hwS, hwV, fun p hp => (hv p hp).2.2.2.1⟩,
    ⟨_, hK, hwS, hwV, fun p hp => (hv p hp).2.2.2.2⟩⟩

omit [T2Space Y] [CompactSpace Y] [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M]
  [T2Space M] in
theorem TupleNeckSupportedIn.add {V : Set (Y × ℝ)}
    {Φ Ψ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4}
    (hΦ : TupleNeckSupportedIn c V Φ) (hΨ : TupleNeckSupportedIn c V Ψ) :
    TupleNeckSupportedIn c V (Φ + Ψ) :=
  ⟨hΦ.1.add hΨ.1, hΦ.2.1.add hΨ.2.1, hΦ.2.2.1.add hΨ.2.2.1, hΦ.2.2.2.1.add hΨ.2.2.2.1,
    hΦ.2.2.2.2.add hΨ.2.2.2.2⟩

end CylColumnWhitney

end Collar

namespace SpectralEta

theorem contDiff_modeProfileTimeDeriv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (lam v : ℝ) {t : ℝ}
    (ht : 0 < t) : ContDiff ℝ ∞ (modeProfileTimeDeriv ψ lam v t) := by
  have hk := contDiff_apsHeatKernel lam t v
  have hfun : modeProfileTimeDeriv ψ lam v t = fun s => ψ (-s) *
      (deriv (deriv fun y => apsHeatKernel lam t y v) (-s) - lam ^ 2 * apsHeatKernel lam t (-s) v) := by
    funext s
    simp only [modeProfileTimeDeriv, kernelTimeDeriv_eq lam v ht]
  rw [hfun]
  exact (hψ.comp contDiff_neg).mul ((((hk.iterate_deriv 2 : ContDiff ℝ ∞ _)).comp contDiff_neg).sub
    (contDiff_const.mul (hk.comp contDiff_neg)))

end SpectralEta

namespace Collar

section CylColumnData2

open SpectralEta ModeSeries

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

theorem coeffRapid_modeCommutator {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) {c : evenSigIdx h oY → ℝ} {C : ℝ} {q : ℕ} (hC : 0 ≤ C)
    (hc : ∀ i, |c i| ≤ C * (evenSigEigenvalue h oY i ^ 2 + 2) ^ q) :
    CoeffRapid (fun i s => c i * modeCommutator ψ (evenSigEigenvalue h oY i) u' t s)
      (evenSigEigenvalue h oY) univ :=
  coeffRapid_of_poly 1 (summable_modePoly_heat h oY ht) hC hc fun m L hL => by
    obtain ⟨K, hK0, hK⟩ := exists_norm_iteratedFDeriv_modeCommutator_le ht u' hψ m hL
    exact ⟨K, hK0, fun i s hs => hK _ s hs⟩

theorem coeffRapid_modeProfileTimeDeriv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) {c : evenSigIdx h oY → ℝ} {C : ℝ} {q : ℕ} (hC : 0 ≤ C)
    (hc : ∀ i, |c i| ≤ C * (evenSigEigenvalue h oY i ^ 2 + 2) ^ q) :
    CoeffRapid (fun i s => c i * modeProfileTimeDeriv ψ (evenSigEigenvalue h oY i) u' t s)
      (evenSigEigenvalue h oY) univ :=
  coeffRapid_of_poly 2 (summable_modePoly_heat h oY ht) hC hc fun m L hL => by
    obtain ⟨K, hK0, hK⟩ := exists_norm_iteratedFDeriv_modeProfileTimeDeriv_le ht u' hψ m hL
    exact ⟨K, hK0, fun i s hs => hK _ s hs⟩

/-- Mode data of the even commutator column. -/
theorem modeData_commEven {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) (y' : Y) (e : Whitney.Data.EvenFibre WY.n) :
    ModeData h (fun i => evenModeTuple (evenSigForm h oY i)) (evenSigEigenvalue h oY)
      (fun i s => WY.pairCovec h (evenSigForm h oY i) y' e *
        modeCommutator ψ (evenSigEigenvalue h oY i) u' t s) :=
  modeData_evenColumn h oY (fun i => contDiff_modeCommutator hψ (evenSigEigenvalue h oY i) u' t)
    (fun i => WY.pairCovec h (evenSigForm h oY i) y' e)
    (coeffRapid_modeCommutator h oY hψ ht u'
      (exists_abs_pairCovec_le_poly WY h oY e).choose_spec.choose_spec.1
      fun i => (exists_abs_pairCovec_le_poly WY h oY e).choose_spec.choose_spec.2 i y')

/-- Mode data of the odd commutator column. -/
theorem modeData_commOdd {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) (y' : Y) (e' : Whitney.Data.OddFibre WY.n) :
    ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
      (evenSigEigenvalue h oY)
      (fun i s => WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' *
        modeCommutator ψ (evenSigEigenvalue h oY i) u' t s) :=
  modeData_oddColumn h oY (fun i => contDiff_modeCommutator hψ (evenSigEigenvalue h oY i) u' t)
    (fun i => WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e')
    (coeffRapid_modeCommutator h oY hψ ht u'
      (exists_abs_oddPairCovec_le_poly WY h oY e').choose_spec.choose_spec.1
      fun i => (exists_abs_oddPairCovec_le_poly WY h oY e').choose_spec.choose_spec.2 i y')

/-- Mode data of the even time-derivative column. -/
theorem modeData_timeEven {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) (y' : Y) (e : Whitney.Data.EvenFibre WY.n) :
    ModeData h (fun i => evenModeTuple (evenSigForm h oY i)) (evenSigEigenvalue h oY)
      (fun i s => WY.pairCovec h (evenSigForm h oY i) y' e *
        modeProfileTimeDeriv ψ (evenSigEigenvalue h oY i) u' t s) :=
  modeData_evenColumn h oY
    (fun i => contDiff_modeProfileTimeDeriv hψ (evenSigEigenvalue h oY i) u' ht)
    (fun i => WY.pairCovec h (evenSigForm h oY i) y' e)
    (coeffRapid_modeProfileTimeDeriv h oY hψ ht u'
      (exists_abs_pairCovec_le_poly WY h oY e).choose_spec.choose_spec.1
      fun i => (exists_abs_pairCovec_le_poly WY h oY e).choose_spec.choose_spec.2 i y')

/-- Mode data of the odd time-derivative column. -/
theorem modeData_timeOdd {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 < t)
    (u' : ℝ) (y' : Y) (e' : Whitney.Data.OddFibre WY.n) :
    ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
      (evenSigEigenvalue h oY)
      (fun i s => WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e' *
        modeProfileTimeDeriv ψ (evenSigEigenvalue h oY i) u' t s) :=
  modeData_oddColumn h oY
    (fun i => contDiff_modeProfileTimeDeriv hψ (evenSigEigenvalue h oY i) u' ht)
    (fun i => WY.oddPairCovec h (evenOddStar h oY (evenSigForm h oY i)) y' e')
    (coeffRapid_modeProfileTimeDeriv h oY hψ ht u'
      (exists_abs_oddPairCovec_le_poly WY h oY e').choose_spec.choose_spec.1
      fun i => (exists_abs_oddPairCovec_le_poly WY h oY e').choose_spec.choose_spec.2 i y')

end CylColumnData2

end Collar

namespace SpectralEta

theorem modeProfileTimeDeriv_eq_zero_off {ψ : ℝ → ℝ} {R ε : ℝ} (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (lam v t : ℝ) {s : ℝ} (hs : s < -R / 2 ∨ ε < s) :
    modeProfileTimeDeriv ψ lam v t s = 0 := by
  unfold modeProfileTimeDeriv
  rcases hs with hs | hs
  · rw [hψ0 (-s) (by linarith), zero_mul]
  · rw [hψε (-s) (by linarith), zero_mul]

end SpectralEta

namespace Collar

section CylColumnTime

open SpectralEta ModeSeries

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

/-- Polynomial bound for the Whitney vectors of the even eigenforms. -/
theorem exists_norm_pairVec_le_poly :
    ∃ C : ℝ, ∃ q : ℕ, 0 ≤ C ∧ ∀ i y,
      ‖WY.pairVec (evenSigForm h oY i) y‖ ≤ C * (evenSigEigenvalue h oY i ^ 2 + 2) ^ q := by
  obtain ⟨Cv, hCv0, hCv⟩ := WY.exists_norm_pairVec_le h
  obtain ⟨q, B, hB, hρ⟩ := exists_evenModeDensity_le_poly h oY
  refine ⟨Cv * Real.sqrt B, q, by positivity, fun i y => ?_⟩
  set X := evenSigEigenvalue h oY i ^ 2 + 2
  have hX : 1 ≤ X ^ q := one_le_pow₀ (by nlinarith [sq_nonneg (evenSigEigenvalue h oY i)])
  have hs : Real.sqrt (evenModeDensity h oY i y) ≤ Real.sqrt B * X ^ q := by
    calc Real.sqrt (evenModeDensity h oY i y) ≤ Real.sqrt (B * X ^ q) := Real.sqrt_le_sqrt (hρ i y)
      _ = Real.sqrt B * Real.sqrt (X ^ q) := Real.sqrt_mul hB _
      _ ≤ Real.sqrt B * X ^ q := by
          gcongr
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith
  calc ‖WY.pairVec (evenSigForm h oY i) y‖ ≤ Cv * Real.sqrt (evenModeDensity h oY i y) := hCv _ y
    _ ≤ Cv * (Real.sqrt B * X ^ q) := by gcongr
    _ = Cv * Real.sqrt B * X ^ q := by ring

/-- Polynomial bound for the Whitney vectors of the odd (starred) eigenforms. -/
theorem exists_norm_oddPairVec_le_poly :
    ∃ C : ℝ, ∃ q : ℕ, 0 ≤ C ∧ ∀ i y,
      ‖WY.oddPairVec (evenOddStar h oY (evenSigForm h oY i)) y‖ ≤
        C * (evenSigEigenvalue h oY i ^ 2 + 2) ^ q := by
  obtain ⟨Cv, hCv0, hCv⟩ := WY.exists_norm_oddPairVec_le h
  obtain ⟨q, B, hB, hρ⟩ := exists_evenModeDensity_le_poly h oY
  refine ⟨Cv * Real.sqrt B, q, by positivity, fun i y => ?_⟩
  set X := evenSigEigenvalue h oY i ^ 2 + 2
  have hX : 1 ≤ X ^ q := one_le_pow₀ (by nlinarith [sq_nonneg (evenSigEigenvalue h oY i)])
  have hs : Real.sqrt (evenModeDensity h oY i y) ≤ Real.sqrt B * X ^ q := by
    calc Real.sqrt (evenModeDensity h oY i y) ≤ Real.sqrt (B * X ^ q) := Real.sqrt_le_sqrt (hρ i y)
      _ = Real.sqrt B * Real.sqrt (X ^ q) := Real.sqrt_mul hB _
      _ ≤ Real.sqrt B * X ^ q := by
          gcongr
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith
  have hn := hCv (evenOddStar h oY (evenSigForm h oY i)) y
  change _ ≤ Cv * Real.sqrt (oddPairDensity h (evenOddStar h oY (evenSigForm h oY i)) y) at hn
  rw [oddPairDensity_evenOddStar] at hn
  calc _ ≤ Cv * Real.sqrt (evenModeDensity h oY i y) := hn
    _ ≤ Cv * (Real.sqrt B * X ^ q) := by gcongr
    _ = Cv * Real.sqrt B * X ^ q := by ring

end CylColumnTime

end Collar

end IndexTheory
