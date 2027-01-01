/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Order.FiniteBracketing
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
/-! # Uniform convergence on compact continuity sets under an ordered modulus -/
open Set Filter TopologicalSpace
open scoped Topology
/-- A common one-sided modulus continuous and zero at the origin upgrades pointwise
convergence to uniform convergence on every compact set where the target is continuous.
The compact set and ambient real subset need not be intervals, and the approximating
functions need not be continuous or monotone. -/
theorem Filter.tendstoUniformlyOn_of_pointwise_of_order_modulus
    {I : Set ℝ} {K : Set I} (hK : IsCompact K) (f : ℕ → I → ℝ) (D : I → ℝ)
    (hD : ContinuousOn D K) (ω : ℝ → ℝ)
    (hω : ContinuousAt ω 0) (hω0 : ω 0 = 0)
    (hmod : ∀ n, ∀ s ∈ K, ∀ t ∈ K, s ≤ t →
      f n s ≤ f n t + ω ((t : ℝ) - s))
    (hlim : ∀ t ∈ K, Tendsto (fun n => f n t) atTop (𝓝 (D t))) :
    TendstoUniformlyOn f D atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ₁,hδ₁,hDc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hD) (ε / 3) (by positivity)
  obtain ⟨δ₂,hδ₂,hsmall⟩ := Metric.continuousAt_iff.mp hω (ε / 3) (by positivity)
  obtain ⟨S,hSK,hbr⟩ := hK.exists_finset_order_bracketing (lt_min hδ₁ hδ₂)
  have hsample : ∀ᶠ n in atTop, ∀ t ∈ S, dist (f n t) (D t) < ε / 3 := by
    apply S.eventually_all.mpr
    intro t ht
    exact (Metric.tendsto_atTop.mp (hlim t (hSK t ht)) (ε / 3) (by positivity)) |>
      fun ⟨N,hN⟩ => eventually_atTop.mpr ⟨N,hN⟩
  filter_upwards [hsample] with n hn
  intro t ht
  obtain ⟨p,hp,q,hq,hpt,htq,hwidth⟩ := hbr t ht
  have hpt0 : 0 ≤ (t : ℝ) - p := sub_nonneg.mpr hpt
  have hqt0 : 0 ≤ (q : ℝ) - t := sub_nonneg.mpr htq
  have hptδ : (t : ℝ) - p < min δ₁ δ₂ := lt_of_le_of_lt
    (sub_le_sub_right (show (t : ℝ) ≤ q from htq) _) hwidth
  have hqtδ : (q : ℝ) - t < min δ₁ δ₂ := lt_of_le_of_lt
    (sub_le_sub_left (show (p : ℝ) ≤ t from hpt) _) hwidth
  have hdistp : dist p t < δ₁ := by
    rw [Subtype.dist_eq,Real.dist_eq,abs_sub_comm,abs_of_nonneg hpt0]
    exact hptδ.trans_le (min_le_left _ _)
  have hdistq : dist q t < δ₁ := by
    rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonneg hqt0]
    exact hqtδ.trans_le (min_le_left _ _)
  have hsp : ω ((t : ℝ) - p) < ε / 3 := by
    have hh := hsmall (show dist ((t : ℝ) - p) 0 < δ₂ by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg hpt0]
      exact hptδ.trans_le (min_le_right _ _))
    rw [hω0,Real.dist_eq,sub_zero] at hh
    exact (le_abs_self _).trans_lt hh
  have hsq : ω ((q : ℝ) - t) < ε / 3 := by
    have hh := hsmall (show dist ((q : ℝ) - t) 0 < δ₂ by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg hqt0]
      exact hqtδ.trans_le (min_le_right _ _))
    rw [hω0,Real.dist_eq,sub_zero] at hh
    exact (le_abs_self _).trans_lt hh
  have hdpl := (abs_lt.mp (show |D p - D t| < ε / 3 from hDc p (hSK p hp) t ht hdistp)).1
  have hdqu := (abs_lt.mp (show |D q - D t| < ε / 3 from hDc q (hSK q hq) t ht hdistq)).2
  have hfpl := (abs_lt.mp (show |f n p - D p| < ε / 3 from hn p hp)).1
  have hfqu := (abs_lt.mp (show |f n q - D q| < ε / 3 from hn q hq)).2
  have hlow := hmod n p (hSK p hp) t ht hpt
  have hupp := hmod n t ht q (hSK q hq) htq
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith
