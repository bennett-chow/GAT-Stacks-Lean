import DifferentialGeometry.Analysis.Calculus.ExponentialAsymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Gaussian tails and a fixed-centre cutoff comparison

A positive lower bound for the phase on the amplitude support makes every
fixed real power times the Gaussian integral tend to zero. The explicit
integrability theorem prevents geometric applications from relying on the
Bochner integral's value on nonintegrable functions.

The final theorem transfers a proved local Gaussian initial limit to another
cutoff/phase agreeing near the centre. It needs only a fixed-centre cutoff;
no smooth dependence on the centre or uniform normal-coordinate radius is
inferred. The actual geometric overlap and positive phase gap remain inputs.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace IndexTheory.SpinCIndex
variable {X B : Type*} [MeasurableSpace X]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

omit [MeasurableSpace X] in
/-- A pointwise norm bound on the actual support of the amplitude. The phase
may have arbitrary values where the amplitude vanishes. -/
theorem norm_rpow_gaussian_smul_le_of_gap
    (e : X → ℝ) (F : X → B) (a : ℝ) {c t : ℝ} (ht : 0 < t)
    (hgap : ∀ y, F y ≠ 0 → c ≤ e y) (y : X) :
    ‖(t ^ a * Real.exp (-e y / t)) • F y‖ ≤
      (t ^ a * Real.exp (-c / t)) * ‖F y‖ := by
  by_cases hy : F y = 0
  · simp only [hy, smul_zero, norm_zero, mul_zero, le_refl]
  · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg
      (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
    gcongr
    exact hgap y hy

/-- Measurability of the phase and an integrable amplitude yield actual
Bochner integrability at every positive time under a lower phase bound. -/
theorem integrable_rpow_gaussian_smul_of_gap
    (μ : Measure X) (e : X → ℝ) (F : X → B) (a : ℝ)
    (he : AEMeasurable e μ) (hF : Integrable F μ) {c t : ℝ} (ht : 0 < t)
    (hgap : ∀ y, F y ≠ 0 → c ≤ e y) :
    Integrable (fun y => (t ^ a * Real.exp (-e y / t)) • F y) μ := by
  have hm : AEStronglyMeasurable (fun y => t ^ a * Real.exp (-e y / t)) μ :=
    (he.neg.div_const t).exp.aestronglyMeasurable.const_mul (t ^ a)
  exact (hF.norm.const_mul (t ^ a * Real.exp (-c / t))).mono' (hm.smul hF.aestronglyMeasurable)
    (Eventually.of_forall (norm_rpow_gaussian_smul_le_of_gap e F a ht hgap))

/-- The Gaussian tail integral is bounded by the scalar Gaussian majorant
times the integral of the amplitude norm. The companion integrability result
justifies its use for a geometric integral. -/
theorem norm_integral_rpow_gaussian_smul_le
    (μ : Measure X) (e : X → ℝ) (F : X → B) (a : ℝ)
    (hF : Integrable F μ) {c t : ℝ} (ht : 0 < t)
    (hgap : ∀ y, F y ≠ 0 → c ≤ e y) :
    ‖∫ y, (t ^ a * Real.exp (-e y / t)) • F y ∂μ‖ ≤
      (t ^ a * Real.exp (-c / t)) * ∫ y, ‖F y‖ ∂μ := by
  have h := norm_integral_le_of_norm_le (hF.norm.const_mul (t ^ a * Real.exp (-c / t)))
    (Eventually.of_forall (norm_rpow_gaussian_smul_le_of_gap e F a ht hgap))
  rwa [integral_const_mul] at h

/-- Every real power is absorbed by a positive Gaussian phase gap. Together
with the integrability theorem this gives a genuine integrable tail limit. -/
theorem tendsto_integral_rpow_gaussian_smul_zero
    (μ : Measure X) (e : X → ℝ) (F : X → B) (a : ℝ)
    (hF : Integrable F μ) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ y, F y ≠ 0 → c ≤ e y) :
    Tendsto (fun t : ℝ => ∫ y, (t ^ a * Real.exp (-e y / t)) • F y ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  have hlim := (Real.tendsto_rpow_mul_exp_neg_div_nhdsGT_zero a hc).mul_const
    (∫ y, ‖F y‖ ∂μ)
  simp only [zero_mul] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact norm_integral_rpow_gaussian_smul_le μ e F a hF ht hgap

/-- A finite polynomial of integrable amplitudes supported away from the
zero phase has vanishing Gaussian integral, even after a negative time power. -/
theorem tendsto_integral_rpow_gaussian_polynomial_zero
    (μ : Measure X) (e : X → ℝ) (F : ℕ → X → B) (a : ℝ) (N : ℕ)
    (he : AEMeasurable e μ) (hF : ∀ k ≤ N, Integrable (F k) μ)
    {c : ℝ} (hc : 0 < c) (hgap : ∀ k ≤ N, ∀ y, F k y ≠ 0 → c ≤ e y) :
    Tendsto (fun t : ℝ => ∫ y, (t ^ a * Real.exp (-e y / t)) •
      (∑ k ∈ Finset.range (N + 1), t ^ k • F k y) ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hterm (k : ℕ) (hk : k ∈ Finset.range (N + 1)) :=
    tendsto_integral_rpow_gaussian_smul_zero μ e (F k) (a + (k : ℝ))
      (hF k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) hc
      (hgap k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hh := tendsto_finsetSum (Finset.range (N + 1)) hterm
  simp only [Finset.sum_const_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← integral_finsetSum _ (fun k hk => integrable_rpow_gaussian_smul_of_gap μ e
    (F k) (a + (k : ℝ)) he (hF k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) ht
      (hgap k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_smul, Real.rpow_add ht, Real.rpow_natCast]
    congr 1
    ring

/-- Transfer a local Gaussian limit through a fixed-centre auxiliary cutoff.
The phases agree on the near amplitude, and the far amplitude has a positive
phase gap. The assumptions imply actual integrability of the full amplitude
at every positive time; no continuity of point evaluation on L2 is involved. -/
theorem tendsto_integral_rpow_gaussian_of_cutoff_comparison
    (μ : Measure X) (e e₀ ρ : X → ℝ) (F : X → B) (a : ℝ)
    (he : AEMeasurable e μ) (hF : Integrable F μ)
    (hρF : Integrable (fun y => ρ y • F y) μ)
    (hnonneg : ∀ y, F y ≠ 0 → 0 ≤ e y)
    (hagree : ∀ y, ρ y • F y ≠ 0 → e y = e₀ y)
    {c : ℝ} (hc : 0 < c)
    (hgap : ∀ y, (1 - ρ y) • F y ≠ 0 → c ≤ e y)
    {v : B}
    (hnear : Tendsto (fun t : ℝ => ∫ y,
      (t ^ a * Real.exp (-e₀ y / t)) • (ρ y • F y) ∂μ) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun t : ℝ => ∫ y, (t ^ a * Real.exp (-e y / t)) • F y ∂μ)
      (𝓝[>] 0) (𝓝 v) := by
  have hfarInt : Integrable (fun y => (1 - ρ y) • F y) μ := by
    convert hF.sub hρF using 1
    ext y
    simp only [sub_smul, one_smul, Pi.sub_apply]
  have hfar := tendsto_integral_rpow_gaussian_smul_zero μ e
    (fun y => (1 - ρ y) • F y) a hfarInt hc hgap
  have hlim := hnear.add hfar
  simp only [add_zero] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hInear : Integrable (fun y =>
      (t ^ a * Real.exp (-e y / t)) • (ρ y • F y)) μ := by
    apply integrable_rpow_gaussian_smul_of_gap μ e (fun y => ρ y • F y) a he hρF ht
    intro y hy
    apply hnonneg y
    intro hz
    exact hy (by rw [hz, smul_zero])
  have hIfar := integrable_rpow_gaussian_smul_of_gap μ e
    (fun y => (1 - ρ y) • F y) a he hfarInt ht hgap
  have heq : (fun y => (t ^ a * Real.exp (-e₀ y / t)) • (ρ y • F y)) =
      (fun y => (t ^ a * Real.exp (-e y / t)) • (ρ y • F y)) := by
    funext y
    by_cases hy : ρ y • F y = 0
    · simp only [hy, smul_zero]
    · rw [hagree y hy]
  rw [heq, ← integral_add hInear hIfar]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [← smul_add, ← add_smul]
    rw [show ρ y + (1 - ρ y) = 1 by ring, one_smul]

end IndexTheory.SpinCIndex
