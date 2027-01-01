/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.GaussianIntervalImprovement

/-!
# Universal Gaussian coefficients from an actual uniform seed

A supplied Gaussian seed holds for all positive gaps from one original
source time, all poles, and all actual centers. Interval improvement first
fixes its width. The bounded supremum of the normalized centered values
then removes the seed coefficient, giving both centered and product
estimates with the same explicit universal threshold.

This is the conditional seed-removal step in Bamler I,
arXiv:2008.07093v3, lines 1528--1532. The actual uniform seed is still a
hypothesis; no unconditional Gaussian theorem is claimed here.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

private theorem normalized_gaussian_bound_iff {Δ : ℝ} (hΔ : 0 < Δ)
    (p N q C k : ℝ) :
    k ≤ C * Δ ^ (-p) * Real.exp (-N) * Real.exp (-q) ↔
      Δ ^ p * Real.exp N * Real.exp q * k ≤ C := by
  have hp : 0 < Δ ^ p * Real.exp N * Real.exp q := by positivity
  have he : (Δ ^ p * Real.exp N * Real.exp q) *
      (C * Δ ^ (-p) * Real.exp (-N) * Real.exp (-q)) = C := by
    rw [Real.rpow_neg hΔ.le, Real.exp_neg, Real.exp_neg]
    field_simp [(Real.rpow_pos_of_pos hΔ p).ne',
      Real.exp_ne_zero N, Real.exp_ne_zero q]
  constructor
  · intro h
    have hh := mul_le_mul_of_nonneg_left h hp.le
    rwa [he] at hh
  · intro h
    apply (mul_le_mul_iff_of_pos_left hp).mp
    rw [he]
    exact h

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- A genuine all-time Gaussian seed for the same actual kernel implies
the universal centered and product bounds. Neither seed coefficient nor
seed width occurs in the final threshold. The uniform seed remains an
explicit conditional hypothesis. -/
theorem kernel_gaussian_bounds_of_uniform_seed
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s T ε κ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (hε : 0 < ε) (hκ : 0 ≤ κ) (hdeficit : -Rmin * (T - s) ≤ κ)
    (hseed : ∃ Q₀ : ℝ, 0 < Q₀ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ t ∈ Ioc s T, ∀ x z : M, IsHnCenter S.family.metric K x t s z → ∀ w : M,
        K x t w s ≤ C₀ * (t - s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
          Real.exp (-pointedNashEntropy S.family.metric K s t x) *
          Real.exp (-(riemannianEDistOf (S.family.metric s) z w).toReal ^ 2 /
            (Q₀ * (t - s)))) :
    ∀ t ∈ Ioc s T, ∀ x : M,
      (∀ z : M, IsHnCenter S.family.metric K x t s z → ∀ w : M,
        K x t w s ≤
          gaussianImprovementThreshold (Module.finrank ℝ E) ε (8 + ε) κ *
            (t - s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
            Real.exp (-pointedNashEntropy S.family.metric K s t x) *
            Real.exp (-(riemannianEDistOf (S.family.metric s) z w).toReal ^ 2 /
              ((8 + ε) * (t - s)))) ∧
      (∀ w₁ w₂ : M, K x t w₁ s * K x t w₂ s ≤
        gaussianImprovementThreshold (Module.finrank ℝ E) ε (8 + ε) κ *
          (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
          Real.exp (-2 * pointedNashEntropy S.family.metric K s t x) *
          Real.exp (-(riemannianEDistOf (S.family.metric s) w₁ w₂).toReal ^ 2 /
            ((8 + ε) * (t - s)))) := by
  obtain ⟨Q₀, hQ₀, C₀, hC₀, hseed⟩ := hseed
  let n := Module.finrank ℝ E
  let p := (n : ℝ) / 2
  let Q := 8 + ε
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  let Zmin := gaussianImprovementThreshold n ε Q κ
  have hZmin : 0 < Zmin := zero_lt_one.trans (one_lt_gaussianImprovementThreshold hn hκ)
  let Zseed := max (gaussianImprovementThreshold n ε Q₀ κ) (C₀ / 2)
  have hZseed : gaussianImprovementThreshold n ε Q₀ κ ≤ Zseed := le_max_left _ _
  have hseedcoef : C₀ ≤ 2 * Zseed := by
    have hh : C₀ / 2 ≤ Zseed := le_max_right _ _
    linarith only [hh]
  have hZseedpos : 0 < Zseed := (div_pos hC₀ (by norm_num)).trans_le (le_max_right _ _)
  have hhalf (r : ℝ) (hr : r ∈ Ioc s (s + (T - s) / 2)) : r ∈ Ioc s T := by
    refine ⟨hr.1, ?_⟩
    linarith only [hr.2, hsT]
  have htrialseed (r : ℝ) (hr : r ∈ Ioc s (s + (T - s) / 2))
      (v w c : M) (hc : IsHnCenter S.family.metric K v r s c) :
      K v r w s ≤ 2 * Zseed / (r - s) ^ p *
        Real.exp (-pointedNashEntropy S.family.metric K s r v) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) c w).toReal ^ 2 /
          (Q₀ * (r - s))) := by
    have hh := (hseed r (hhalf r hr) v c hc w).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hseedcoef
            (Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) (-p)))
          (Real.exp_pos _).le) (Real.exp_pos _).le)
    simpa only [p, n, Real.rpow_neg (sub_nonneg.mpr hr.1.le), div_eq_mul_inv] using hh
  have hfixed (t : ℝ) (ht : t ∈ Ioc s T) (x z : M)
      (hz : IsHnCenter S.family.metric K x t s z) (w : M) :
      K x t w s ≤ Zseed * (t - s) ^ (-p) *
        Real.exp (-pointedNashEntropy S.family.metric K s t x) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) z w).toReal ^ 2 /
          (Q * (t - s))) :=
    (kernel_gaussian_improvement_on_interval S hS hK hg hflow hcarrier
      has ht.1 ht.2 hTb hn Rmin hR hε hQ₀ hκ hdeficit hZseed htrialseed x).1 z hz w
  let F (t : ℝ) (x z w : M) : ℝ :=
    (t - s) ^ p * Real.exp (pointedNashEntropy S.family.metric K s t x) *
      Real.exp ((riemannianEDistOf (S.family.metric s) z w).toReal ^ 2 / (Q * (t - s))) *
        K x t w s
  have hnormalize (t : ℝ) (ht : s < t) (x z w : M) (A : ℝ)
      (h : K x t w s ≤ A * (t - s) ^ (-p) *
        Real.exp (-pointedNashEntropy S.family.metric K s t x) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) z w).toReal ^ 2 /
          (Q * (t - s)))) : F t x z w ≤ A := by
    apply (normalized_gaussian_bound_iff (sub_pos.mpr ht) p
      (pointedNashEntropy S.family.metric K s t x)
      ((riemannianEDistOf (S.family.metric s) z w).toReal ^ 2 / (Q * (t - s)))
      A (K x t w s)).mp
    simpa only [neg_div] using h
  let V : Set ℝ := insert 0 {v | ∃ t ∈ Ioc s T, ∃ x z w : M,
    IsHnCenter S.family.metric K x t s z ∧ F t x z w = v}
  have hne : V.Nonempty := ⟨0, Or.inl rfl⟩
  have hbdd : BddAbove V := by
    refine ⟨Zseed, ?_⟩
    rintro v (rfl | ⟨t, ht, x, z, w, hz, rfl⟩)
    · exact hZseedpos.le
    · exact hnormalize t ht.1 x z w Zseed (hfixed t ht x z hz w)
  let M₀ := sSup V
  have hM₀ : 0 ≤ M₀ := le_csSup hbdd (Or.inl rfl)
  have hsup (t : ℝ) (ht : t ∈ Ioc s T) (x z : M)
      (hz : IsHnCenter S.family.metric K x t s z) (w : M) : F t x z w ≤ M₀ :=
    le_csSup hbdd (Or.inr ⟨t, ht, x, z, w, hz, rfl⟩)
  have htrial_of_bound (A : ℝ)
      (hb : ∀ t ∈ Ioc s T, ∀ x z : M,
        IsHnCenter S.family.metric K x t s z → ∀ w : M, F t x z w ≤ 2 * A)
      (r : ℝ) (hr : r ∈ Ioc s (s + (T - s) / 2)) (v w c : M)
      (hc : IsHnCenter S.family.metric K v r s c) :
      K v r w s ≤ 2 * A / (r - s) ^ p *
        Real.exp (-pointedNashEntropy S.family.metric K s r v) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) c w).toReal ^ 2 /
          (Q * (r - s))) := by
    have hh := (normalized_gaussian_bound_iff (sub_pos.mpr hr.1) p
      (pointedNashEntropy S.family.metric K s r v)
      ((riemannianEDistOf (S.family.metric s) c w).toReal ^ 2 / (Q * (r - s)))
      (2 * A) (K v r w s)).mpr (hb r (hhalf r hr) v c hc w)
    simpa only [Real.rpow_neg (sub_nonneg.mpr hr.1.le), div_eq_mul_inv, neg_mul] using hh
  have hMbound : M₀ ≤ 2 * Zmin := by
    by_contra hfail
    have hlarge : 2 * Zmin < M₀ := lt_of_not_ge hfail
    have hA : Zmin ≤ M₀ / 2 := by linarith only [hlarge]
    have htrial := htrial_of_bound (M₀ / 2) (by
      intro t ht x z hz w
      have hh := hsup t ht x z hz w
      linarith only [hh])
    have himproved (t : ℝ) (ht : t ∈ Ioc s T) (x z : M)
        (hz : IsHnCenter S.family.metric K x t s z) (w : M) :
        F t x z w ≤ M₀ / 2 := by
      have hh := (kernel_gaussian_improvement_on_interval S hS hK hg hflow hcarrier
        has ht.1 ht.2 hTb hn Rmin hR hε hQ hκ hdeficit hA htrial x).1 z hz w
      exact hnormalize t ht.1 x z w (M₀ / 2) hh
    have hhalfM : M₀ ≤ M₀ / 2 := by
      apply csSup_le hne
      rintro v (rfl | ⟨t, ht, x, z, w, hz, rfl⟩)
      · exact div_nonneg hM₀ (by norm_num)
      · exact himproved t ht x z hz w
    linarith only [hlarge, hhalfM, hZmin]
  have htrial := htrial_of_bound Zmin (fun t ht x z hz w =>
    (hsup t ht x z hz w).trans hMbound)
  intro t ht x
  exact kernel_gaussian_improvement_on_interval S hS hK hg hflow hcarrier
    has ht.1 ht.2 hTb hn Rmin hR hε hQ hκ hdeficit le_rfl htrial x

end RicciFlow.Bamler.Entropy
