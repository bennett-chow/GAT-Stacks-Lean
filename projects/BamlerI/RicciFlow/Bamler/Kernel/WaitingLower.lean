/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.KernelLowerWitness
import RicciFlow.Bamler.Entropy.NashWaitingOscillation
import RicciFlow.Bamler.Kernel.NashLogGradient
import RicciFlow.Geometry.Operator.LogarithmicGradientLower

/-!
# A common kernel lower bound on a terminal ball after waiting

The earlier waiting interval supplies a dimensional scalar bound. The
entropy-average witness then selects one actual source pole. Spatial Nash
control and the logarithmic kernel-gradient estimate propagate its lower
value across the actual terminal ball. The exponent loss depends only on
dimension; no scalar lower bound or analytic estimate is a caller premise.

This is the lower-kernel step in the proof of Bamler I,
arXiv:2008.07093v3, `Thm_upper_volume_bound`, lines 1791–1821.
The earlier pole, kernel and entropy reference stay fixed throughout.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Bamler.HeatKernelBootstrap

/-- The dimensional logarithmic loss in the terminal-ball lower bound.
An absolute logarithm gives a harmless uniform positive envelope for the
witness-to-upper-value ratio. -/
def waitingKernelLogLoss (n : ℕ) : ℝ :=
  let α := (4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(n : ℝ) / 2)
  let J := logGradientKernelBound n (-(n : ℝ) / 6)
  (Real.sqrt (1 + |Real.log (J / α)| + Real.sqrt (2 * (n : ℝ) / 3)) + 2) ^ 2

/-- The dimensional loss is strictly positive in every dimension. -/
theorem waitingKernelLogLoss_pos (n : ℕ) : 0 < waitingKernelLogLoss n := by
  unfold waitingKernelLogLoss
  exact sq_pos_of_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by norm_num))

end RicciFlow.Bamler.HeatKernelBootstrap

namespace RicciFlow.Bamler.Entropy

open RicciFlow.Bamler.HeatKernelBootstrap

private theorem waiting_square_rpow {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) :
    (ρ ^ 2) ^ ((n : ℝ) / 2) = ρ ^ n := by
  rw [← Real.rpow_two, ← Real.rpow_mul hρ]
  rw [show (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by ring, Real.rpow_natCast]

private theorem waiting_witness_prefactor {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (N : ℝ) :
    (4 * Real.pi * ρ ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-N - (n : ℝ) / 2) =
      ((4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(n : ℝ) / 2)) *
        (ρ ^ n)⁻¹ * Real.exp (-N) := by
  rw [Real.mul_rpow (by positivity) (sq_nonneg ρ)]
  simp only [show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring]
  rw [Real.rpow_neg (sq_nonneg ρ), waiting_square_rpow hρ.le,
    show -N - (n : ℝ) / 2 = -N + -((n : ℝ) / 2) by ring, Real.exp_add]
  ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- After the four-scale waiting interval, one actual earlier pole gives a
uniform lower bound throughout the actual terminal ball. The coefficient
in the radius exponent is dimensional. No scalar or estimated analytic
premise is supplied; the original reference is `t - ρ²`. -/
theorem exists_kernel_lower_on_ball_of_waiting_time
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b t ρ B : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (hρ : 0 < ρ) (hpast : a ≤ t - 4 * ρ ^ 2) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (x : M) (hB : 1 ≤ B) :
    ∃ y : M, ∀ z ∈ riemannianBallOf (S.family.metric t) x (B * ρ),
      (ρ ^ Module.finrank ℝ E)⁻¹ *
        Real.exp (-pointedNashEntropy S.family.metric K (t - ρ ^ 2) t x) *
        Real.exp (-waitingKernelLogLoss (Module.finrank ℝ E) * B ^ 2) ≤
          K z t y (t - ρ ^ 2) := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  let : PseudoMetricSpace M := (S.family.metric t).toPseudoMetricSpace
  let n := Module.finrank ℝ E
  let s := t - ρ ^ 2
  let F := (ρ ^ n)⁻¹
  let α := (4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(n : ℝ) / 2)
  let J := logGradientKernelBound n (-(n : ℝ) / 6)
  let ℓ := Real.sqrt (2 * (n : ℝ) / 3)
  let d := 1 + |Real.log (J / α)|
  let N := pointedNashEntropy S.family.metric K s t
  have hρsq : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have hwait : t - 4 * ρ ^ 2 < s := by dsimp only [s]; linarith only [hρsq]
  have hst : s < t := by dsimp only [s]; linarith only [hρsq]
  have has : a ≤ s := hpast.trans hwait.le
  have hΔ : t - s = ρ ^ 2 := sub_sub_cancel t (ρ ^ 2)
  have hF : 0 < F := inv_pos.mpr (pow_pos hρ n)
  have hα : 0 < α := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  have hJ : 1 < J := one_lt_logGradientKernelBound n (-(n : ℝ) / 6)
  have hJpos : 0 < J := zero_lt_one.trans hJ
  have hℓ : 0 ≤ ℓ := Real.sqrt_nonneg _
  have hd : 0 < d := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hBρ : 0 < B * ρ := mul_pos hBpos hρ
  have hR (z : M) : -(n : ℝ) / (6 * ρ ^ 2) ≤ metricScalarAt (S.family.metric s) z := by
    have hh := scalar_lower_bound_from_earlier_slice S hS hwait
      (fun q hq => hcarrier ⟨hpast.trans hq.1, hq.2.trans (hst.le.trans htb)⟩)
      (fun q hq => hflow ⟨hpast.trans_lt hq.1, hq.2.trans_le (hst.le.trans htb)⟩) z
    rw [show 2 * (s - (t - 4 * ρ ^ 2)) = 6 * ρ ^ 2 by dsimp only [s]; ring] at hh
    exact hh.le
  have hscalar : (-(n : ℝ) / (6 * ρ ^ 2)) * (t - s) = -(n : ℝ) / 6 := by
    rw [hΔ]
    field_simp [hρ.ne']
  have hpower : (t - s) ^ ((n : ℝ) / 2) = ρ ^ n := by
    rw [hΔ, waiting_square_rpow hρ.le]
  obtain ⟨y, hy⟩ := exists_kernel_ge_pointedNashEntropy hK has hst htb x
  let u : M → ℝ := fun z => K z t y s
  have hupos (z : M) : 0 < u z := hK.positive s t has hst htb z y
  have hwitness : α * F * Real.exp (-N x) ≤ u x := by
    rw [hΔ, waiting_witness_prefactor hρ n] at hy
    exact hy
  let V := J * F * Real.exp (-N x + ℓ * B)
  let U := Real.exp 1 * V
  have hV : 0 < V := mul_pos (mul_pos hJpos hF) (Real.exp_pos _)
  have hU : 0 < U := mul_pos (Real.exp_pos _) hV
  have hVU : V < U := by
    have he : 1 < Real.exp (1 : ℝ) := Real.one_lt_exp_iff.mpr zero_lt_one
    simpa only [one_mul] using mul_lt_mul_of_pos_right he hV
  have hl := pointedNashEntropy_lipschitz_of_waiting_time S hS hK hg hflow hcarrier
    hρ hpast htb hn
  have hN (z : M) (hz : z ∈ riemannianBallOf (S.family.metric t) x (B * ρ)) :
      -N z ≤ -N x + ℓ * B := by
    have hh := hl.dist_le_mul x z
    change |N x - N z| ≤ (ℓ / ρ) *
      (riemannianEDistOf (S.family.metric t) x z).toReal at hh
    have hdist : (riemannianEDistOf (S.family.metric t) x z).toReal < B * ρ :=
      ENNReal.toReal_lt_of_lt_ofReal hz
    have hbound : N x - N z ≤ ℓ * B := by
      calc
        _ ≤ |N x - N z| := le_abs_self _
        _ ≤ (ℓ / ρ) * (riemannianEDistOf (S.family.metric t) x z).toReal := hh
        _ ≤ (ℓ / ρ) * (B * ρ) :=
          mul_le_mul_of_nonneg_left hdist.le (div_nonneg hℓ hρ.le)
        _ = ℓ * B := by field_simp
    linarith only [hbound]
  let W : M → ℝ := fun z => J * F * Real.exp (-N z)
  have hW (z : M) : 0 < W z := mul_pos (mul_pos hJpos hF) (Real.exp_pos _)
  have hWV (z : M) (hz : z ∈ riemannianBallOf (S.family.metric t) x (B * ρ)) :
      W z ≤ V :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hN z hz)) (mul_nonneg hJpos.le hF.le)
  have hratio (z : M) :
      logGradientKernelBound n ((-(n : ℝ) / (6 * ρ ^ 2)) * (t - s)) *
        Real.exp (-N z) / ((t - s) ^ ((n : ℝ) / 2) * u z) = W z / u z := by
    rw [hscalar, hpower]
    dsimp only [W, J, F]
    ring
  have hlogbase (z : M) : 0 ≤ Real.log (W z / u z) := by
    have hh := kernel_log_entropy_ratio_nonneg S hS hK hg hflow hcarrier
      has hst htb hn (-(n : ℝ) / (6 * ρ ^ 2)) hR z y
    change 0 ≤ Real.log
      (logGradientKernelBound n ((-(n : ℝ) / (6 * ρ ^ 2)) * (t - s)) *
        Real.exp (-N z) / ((t - s) ^ ((n : ℝ) / 2) * u z)) at hh
    rwa [hratio z] at hh
  have huW (z : M) : u z ≤ W z := by
    have hh := Real.exp_le_exp.mpr (hlogbase z)
    rw [Real.exp_zero, Real.exp_log (div_pos (hW z) (hupos z))] at hh
    exact (one_le_div (hupos z)).mp hh
  have hupper (z : M) (hz : z ∈ riemannianBallOf (S.family.metric t) x (B * ρ)) :
      u z < U := ((huW z).trans (hWV z hz)).trans_lt hVU
  let L : ℝ≥0 := ⟨1 / ρ, div_nonneg zero_le_one hρ.le⟩
  have hgrad (z : M) (hz : z ∈ riemannianBallOf (S.family.metric t) x (B * ρ)) :
      normGradSqFun (S.family.metric t) u z ≤
        4 * (L : ℝ) ^ 2 * (u z) ^ 2 * Real.log (U / u z) := by
    have hh := kernel_gradient_div_le_entropy_normalized S hS hK hg hflow hcarrier
      has hst htb hn (-(n : ℝ) / (6 * ρ ^ 2)) hR z y
    change Real.sqrt (normGradSqFun (S.family.metric t) u z) / u z ≤
      (2 / Real.sqrt (t - s)) * Real.sqrt (Real.log
        (logGradientKernelBound n ((-(n : ℝ) / (6 * ρ ^ 2)) * (t - s)) *
          Real.exp (-N z) / ((t - s) ^ ((n : ℝ) / 2) * u z))) at hh
    rw [hratio z, hΔ, Real.sqrt_sq hρ.le] at hh
    have hlog : 0 < Real.log (U / u z) :=
      Real.log_pos ((one_lt_div (hupos z)).mpr (hupper z hz))
    have hlogle : Real.log (W z / u z) ≤ Real.log (U / u z) :=
      Real.log_le_log (div_pos (hW z) (hupos z))
        (div_le_div_of_nonneg_right ((hWV z hz).trans hVU.le) (hupos z).le)
    have hquot := hh.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlogle)
      (div_nonneg (by norm_num) hρ.le))
    have hsqrt : Real.sqrt (normGradSqFun (S.family.metric t) u z) ≤
        ((2 / ρ) * Real.sqrt (Real.log (U / u z))) * u z :=
      (div_le_iff₀ (hupos z)).mp hquot
    have hsquare := (sq_le_sq₀ (Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hρ.le)
        (Real.sqrt_nonneg _)) (hupos z).le)).mpr hsqrt
    rw [Real.sq_sqrt (normGradSqFun_nonneg _ _ _), mul_pow, mul_pow,
      Real.sq_sqrt hlog.le] at hsquare
    calc
      _ ≤ (2 / ρ) ^ 2 * Real.log (U / u z) * (u z) ^ 2 := hsquare
      _ = _ := by
        change _ = 4 * (1 / ρ) ^ 2 * (u z) ^ 2 * Real.log (U / u z)
        ring
  have hux : 0 < u x := hupos x
  have hcenterlog : Real.log (U / u x) ≤ d + ℓ * B := by
    have hlow : 0 < α * F * Real.exp (-N x) := by positivity
    have hh := Real.log_le_log (div_pos hU hux)
      (div_le_div_of_nonneg_left hU.le hlow hwitness)
    have hid : U / (α * F * Real.exp (-N x)) =
        Real.exp (1 + ℓ * B) * (J / α) := by
      dsimp only [U, V]
      rw [Real.exp_add, Real.exp_add]
      field_simp [hα.ne', hF.ne', Real.exp_ne_zero (-N x)]
    rw [hid, Real.log_mul (Real.exp_ne_zero _) (div_ne_zero hJpos.ne' hα.ne'),
      Real.log_exp] at hh
    have ha := le_abs_self (Real.log (J / α))
    dsimp only [d]
    linarith only [hh, ha]
  have hroot : Real.sqrt (Real.log (U / u x)) ≤ Real.sqrt (d + ℓ) * B := by
    have hBB : B ≤ B ^ 2 := by nlinarith only [hB, sq_nonneg (B - 1)]
    have hBsq : 1 ≤ B ^ 2 := hB.trans hBB
    have hpoly : d + ℓ * B ≤ (d + ℓ) * B ^ 2 := by
      have hd' := mul_le_mul_of_nonneg_left hBsq hd.le
      have hl' := mul_le_mul_of_nonneg_left hBB hℓ
      nlinarith only [hd', hl']
    have hsquares : (Real.sqrt (d + ℓ * B)) ^ 2 ≤ (Real.sqrt (d + ℓ) * B) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      exact hpoly
    exact (Real.sqrt_le_sqrt hcenterlog).trans
      ((sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hBpos.le)).mp hsquares)
  have hbase : F * Real.exp (-N x) ≤ U := by
    have he : 1 ≤ Real.exp (ℓ * B) := Real.one_le_exp_iff.mpr (mul_nonneg hℓ hBpos.le)
    have hh : F * Real.exp (-N x) ≤ V := by
      dsimp only [V]
      rw [Real.exp_add]
      calc
        _ ≤ J * (F * Real.exp (-N x)) := le_mul_of_one_le_left (by positivity) hJ.le
        _ ≤ (J * (F * Real.exp (-N x))) * Real.exp (ℓ * B) :=
          le_mul_of_one_le_right (by positivity) he
        _ = _ := by ring
    exact hh.trans hVU.le
  have hregular : ContMDiffOn I 𝓘(ℝ) 1 u
      (riemannianBallOf (S.family.metric t) x (B * ρ)) :=
    (hK.classicalCore.spatialSmooth s t has hst htb y).of_le (by simp) |>.contMDiffOn
  refine ⟨y, ?_⟩
  intro z hz
  have hh := lower_bound_of_logarithmic_gradient_sq_le_on_ball (S.family.metric t)
    hBρ hregular (fun w _ => hupos w) hupper hgrad hz
  have htwo : 2 * (L : ℝ) * (B * ρ) = 2 * B := by
    change 2 * (1 / ρ) * (B * ρ) = 2 * B
    field_simp
  have hsum : Real.sqrt (Real.log (U / u x)) + 2 * (L : ℝ) * (B * ρ) ≤
      (Real.sqrt (d + ℓ) + 2) * B := by rw [htwo]; nlinarith only [hroot]
  have hsquare := (sq_le_sq₀ (by positivity) (by positivity)).mpr hsum
  have hloss :
      (Real.sqrt (Real.log (U / u x)) + 2 * (L : ℝ) * (B * ρ)) ^ 2 ≤
        waitingKernelLogLoss n * B ^ 2 := by
    simpa only [mul_pow, waitingKernelLogLoss, d, ℓ, J, α] using hsquare
  calc
    _ ≤ U * Real.exp (-waitingKernelLogLoss n * B ^ 2) :=
      mul_le_mul_of_nonneg_right hbase (Real.exp_pos _).le
    _ ≤ U * Real.exp
        (-(Real.sqrt (Real.log (U / u x)) + 2 * (L : ℝ) * (B * ρ)) ^ 2) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hU.le
      linarith only [hloss]
    _ ≤ u z := hh

end RicciFlow.Bamler.Entropy
