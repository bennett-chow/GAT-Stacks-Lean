/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.TimeSobolev.WeakMovingMassEnergy
import RicciFlow.Analysis.Parabolic.TimeSobolev.MovingMassContinuousEnergy
import DifferentialGeometry.Analysis.ODE.Gronwall.Integral

/-! # Zero-data uniqueness from actual moving-mass energy -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem moving_mass_zero_of_energy_inequality
    {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {T : ℝ} (hT : 0 < T) (i : X →L[ℝ] L) (hi : DenseRange i)
    (J R : Icc (0 : ℝ) T → L →L[ℝ] L →L[ℝ] ℝ)
    (hJ : Continuous J) (hR : ∀ a b, Continuous (fun t => R t a b))
    {N C B K : ℝ} (hN : 0 ≤ N) (hRb : ∀ t, ‖R t‖ ≤ N)
    (hsym : ∀ t a b, J t a b = J t b a)
    (hd : ∀ (a b : L) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (projIcc 0 T hT.le r) a b)
        (R ⟨t, ht⟩ a b) (Icc 0 T) t)
    (hC : 0 < C) (hco : ∀ t a, C * ‖a‖ ^ 2 ≤ J t a a)
    (hB : 0 ≤ B)
    (hLip : ∀ s t : Icc (0 : ℝ) T, ‖J t - J s‖ ≤ B * |(t : ℝ) - s|)
    (hK : 0 ≤ K) (U : timeL2 X T) (p : timeH1 (X →L[ℝ] ℝ) T)
    (hp : p.toFun =ᵐ[timeMeasure T]
      (fun t => (J (projIcc 0 T hT.le t) (i (U t))).comp i))
    (hp0 : p.toFun 0 = 0)
    (hQ : ∀ᵐ t ∂timeMeasure T,
      2 * p.deriv t (U t) - R (projIcc 0 T hT.le t) (i (U t)) (i (U t)) ≤
        K * J (projIcc 0 T hT.le t) (i (U t)) (i (U t)))
    (v : Icc (0 : ℝ) T → L) (hv : Continuous v)
    (hvp : ∀ t z, J t (v t) (i z) = p.toFun t z) : v = 0
 := by
  obtain ⟨_, hIQ, E, _, hEC, hEA, _, hFTC, _, _⟩ :=
    exists_weak_moving_mass_energy hT i J R hJ hR hN hRb hsym hd U p hp
  have hpos (t : Icc (0 : ℝ) T) (a : L) : 0 ≤ J t a a :=
    (mul_nonneg hC.le (sq_nonneg _)).trans (hco t a)
  have hJB (t : Icc (0 : ℝ) T) : ‖J t - J ⟨0, le_rfl, hT.le⟩‖ ≤ B * (t : ℝ) := by
    simpa only [sub_zero, abs_of_nonneg t.property.1] using hLip ⟨0, le_rfl, hT.le⟩ t
  have hpz : p.toFun 0 = (J ⟨0, le_rfl, hT.le⟩ (0 : L)).comp i := by
    rw [hp0]
    simp only [map_zero, ContinuousLinearMap.zero_comp]
  obtain ⟨hE0, hn⟩ := moving_mass_energy_initial_of_lipschitz hT i hi J hJ hsym hpos hB hJB
    U p hp 0 hpz E hEC hEA
  have hE0' : E 0 = 0 := by simpa using hE0
  have hrate : (fun t => 2 * p.deriv t (U t) -
      R (projIcc 0 T hT.le t) (i (U t)) (i (U t))) ≤ᵐ[timeMeasure T] (fun t => K * E t) := by
    filter_upwards [hQ, hEA] with t ht he
    simpa only [he, mul_assoc] using ht
  have hI : ∀ t ∈ Icc (0 : ℝ) T, E t ≤ 0 + K * ∫ r in (0 : ℝ)..t, E r := by
    intro t ht
    have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have hQt := (intervalIntegrable_iff').mpr
      (IntegrableOn.mono_set hIQ (uIcc_subset_Icc hz ht))
    have hEt : IntervalIntegrable (fun r => K * E r) volume 0 t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.1
        (continuousOn_const.mul (hEC.mono (Icc_subset_Icc le_rfl ht.2)))
    have ha := ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl) hrate
    have hh := intervalIntegral.integral_mono_ae_restrict ht.1 hQt hEt ha
    rw [intervalIntegral.integral_const_mul] at hh
    have hf := hFTC 0 hz t ht
    rw [hE0', sub_zero] at hf
    rw [hf]
    simpa only [zero_add] using hh
  have hzero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : E t = 0 := by
    have hh := DifferentialGeometry.Analysis.ODE.gronwall_integral_le hT.le hK hEC hI t ht
    apply le_antisymm _ (hn t ht)
    simpa only [zero_mul] using hh
  have hvc (b : L) : Continuous (fun t => J t (v t) b) := by fun_prop
  obtain ⟨heq, _⟩ := moving_mass_energy_eq_and_continuous hT i hi J hJ hsym hC hco hB hLip
    U p hp E hEC hEA v hvp hvc
  funext t
  have hh := hco t (v t)
  rw [← heq t, hzero t t.property] at hh
  have hs : ‖v t‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (le_antisymm hh (mul_nonneg hC.le (sq_nonneg _)))).resolve_left hC.ne'
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hs)

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
