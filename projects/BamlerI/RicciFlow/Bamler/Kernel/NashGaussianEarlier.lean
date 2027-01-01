/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.NashGaussian
import RicciFlow.Bamler.Entropy.NashEarlierPole
import RicciFlow.Analysis.SpecialFunctions.GaussianInterpolation
import RicciFlow.Analysis.Integration.ActualGaussianIntegrability

/-!
# Earlier-pole entropy in the Gaussian heat-kernel bounds

This module proves the extra-past clause of Bamler I,
arXiv:2008.07093v3, `Thm_HK_pointwise_Gaussian` (source line 1316).
Both Gaussian inequalities retain the actual source metric, kernel, and
physical time gap. Their entropy is based at the source pole and the
original earlier reference `s - τ`. No scalar bound on the extra past
interval is supplied: the earlier-pole entropy comparison produces its
own waiting-time scalar estimate.

The coefficient depends only on dimension, the signed scalar-time product,
and positive width slack. The explicit ambient conventions remain compact,
preconnected, boundaryless, and positively dimensional.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.HeatKernelBootstrap

open RicciFlow.Bamler.Entropy

/-- A common coefficient for both earlier-pole Gaussian inequalities.
The larger product absorption budget also covers the point estimate. -/
def earlierGaussianKernelBound (n : ℕ) (u ε : ℝ) : ℝ :=
  (gaussianKernelBound n u (ε / 2)) ^ 2 *
    Real.exp (2 * earlierPoleEntropyOffset n ε +
      (earlierPoleEntropySlope n ε) ^ 2 * (8 + ε / 2) * (8 + ε) / (ε / 2))

/-- The earlier-pole coefficient is positive. -/
theorem earlierGaussianKernelBound_pos {n : ℕ} (hn : 0 < n) (u ε : ℝ) :
    0 < earlierGaussianKernelBound n u ε := by
  exact mul_pos (sq_pos_of_pos (gaussianKernelBound_pos hn u (ε / 2)))
    (Real.exp_pos _)

/-- On positive slack the common coefficient satisfies the source's
large-constant convention. -/
theorem one_lt_earlierGaussianKernelBound {n : ℕ} (hn : 0 < n)
    (u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    1 < earlierGaussianKernelBound n u ε := by
  have hC := one_lt_gaussianKernelBound hn u (ε / 2)
  have hCsq : 1 < (gaussianKernelBound n u (ε / 2)) ^ 2 := by
    nlinarith [sq_nonneg (gaussianKernelBound n u (ε / 2) - 1)]
  have hJ := earlierPoleEntropyOffset_nonneg n hε
  have he : 0 ≤ 2 * earlierPoleEntropyOffset n ε +
      (earlierPoleEntropySlope n ε) ^ 2 * (8 + ε / 2) * (8 + ε) / (ε / 2) := by
    positivity
  exact hCsq.trans_le (le_mul_of_one_le_right (sq_nonneg _)
    (Real.one_le_exp_iff.mpr he))

/-- The coefficient is jointly continuous in the signed scalar-time
parameter and positive width slack. -/
theorem continuousOn_earlierGaussianKernelBound {n : ℕ} (hn : 0 < n) :
    ContinuousOn (fun p : ℝ × ℝ => earlierGaussianKernelBound n p.1 p.2)
      {p | 0 < p.2} := by
  have hbase := (continuousOn_gaussianKernelBound hn).comp
    (f := fun p : ℝ × ℝ => (p.1, p.2 / 2))
    (continuous_fst.prodMk (continuous_snd.div_const 2)).continuousOn
    (by intro p hp; change 0 < p.2 / 2; exact div_pos hp (by norm_num))
  have hL := (continuousOn_earlierPoleEntropySlope n).comp
    (f := fun p : ℝ × ℝ => p.2) continuous_snd.continuousOn
    (by intro p hp; exact hp)
  have hJ := (continuousOn_earlierPoleEntropyOffset n).comp
    (f := fun p : ℝ × ℝ => p.2) continuous_snd.continuousOn
    (by intro p hp; exact hp)
  have hbudget : ContinuousOn (fun p : ℝ × ℝ =>
      (earlierPoleEntropySlope n p.2) ^ 2 * (8 + p.2 / 2) * (8 + p.2) / (p.2 / 2))
      {p | 0 < p.2} := by
    exact (((hL.pow 2).mul (continuous_const.add
      (continuous_snd.div_const 2)).continuousOn).mul
      (continuous_const.add continuous_snd).continuousOn).div
      (continuous_snd.div_const 2).continuousOn
      (by intro p hp; exact (div_pos hp (by norm_num)).ne')
  exact (hbase.pow 2).mul
    (Real.continuous_exp.comp_continuousOn ((hJ.const_mul 2).add hbudget))

end RicciFlow.Bamler.HeatKernelBootstrap

namespace RicciFlow.Bamler.Entropy

open RicciFlow.Bamler.HeatKernelBootstrap

private theorem earlier_point_transfer {k A N P L J d q Q : ℝ}
    (hA : 0 ≤ A) (hq : 0 < q) (hqQ : q < Q)
    (hk : k ≤ A * Real.exp (-N) * Real.exp (-d ^ 2 / q))
    (hN : -N ≤ -P + L * d + J) :
    k ≤ A * Real.exp (J + L ^ 2 * q * Q / (4 * (Q - q))) *
      Real.exp (-P) * Real.exp (-d ^ 2 / Q) := by
  have habs := Real.exp_neg_sq_div_add_mul_le hq hqQ L d
  calc
    k ≤ A * Real.exp (-P + L * d + J) * Real.exp (-d ^ 2 / q) :=
      hk.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hN) hA)
        (Real.exp_pos _).le)
    _ = A * Real.exp J * Real.exp (-P) * Real.exp (-d ^ 2 / q + L * d) := by
      simp only [Real.exp_add]
      ring
    _ ≤ A * Real.exp J * Real.exp (-P) *
        (Real.exp (L ^ 2 * q * Q / (4 * (Q - q))) * Real.exp (-d ^ 2 / Q)) :=
      mul_le_mul_of_nonneg_left habs (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

private theorem earlier_product_transfer {k k' A N P L J d e f q Q : ℝ}
    (hk : 0 ≤ k) (hk' : 0 ≤ k') (hq : 0 < q) (hqQ : q < Q)
    (hfirst : k ≤ A * Real.exp (-N) * Real.exp (-d ^ 2 / q))
    (hsecond : k' ≤ A * Real.exp (-N) * Real.exp (-e ^ 2 / q))
    (hpair : k * k' ≤ A ^ 2 * Real.exp (-2 * N) * Real.exp (-f ^ 2 / q))
    (hN : -N ≤ -P + L * d + J) :
    k * k' ≤ A ^ 2 * Real.exp (2 * J + L ^ 2 * q * Q / (Q - q)) *
      Real.exp (-2 * P) * Real.exp (-f ^ 2 / Q) := by
  have hQ : 0 < Q := hq.trans hqQ
  have hgap : 0 < Q - q := sub_pos.mpr hqQ
  let c := (Q - q) / (q * Q)
  have hc : 0 < c := div_pos hgap (mul_pos hq hQ)
  have he : (A * Real.exp (-N)) ^ 2 = A ^ 2 * Real.exp (-2 * N) := by
    rw [mul_pow, pow_two (Real.exp (-N)), ← Real.exp_add]
    congr 2
    ring
  have hpair' : k * k' ≤ (A * Real.exp (-N)) ^ 2 * Real.exp (-f ^ 2 / q) := by
    rw [he]
    exact hpair
  have hh := Real.mul_le_gaussian_of_three_bounds hk hk' hq hqQ.le
    hfirst hsecond hpair'
  rw [he] at hh
  have hquad := RicciFlow.Analysis.Integration.gaussian_le_linear_exponential
    (A := 2 * L) (d := d) hc
  rw [← Real.exp_add] at hquad
  have hquad' := Real.exp_le_exp.mp hquad
  have hbudget : (2 * L) ^ 2 / (4 * c) = L ^ 2 * q * Q / (Q - q) := by
    dsimp only [c]
    field_simp [hgap.ne', hq.ne', hQ.ne']
    ring
  rw [hbudget] at hquad'
  have hexponent :
      -2 * N + (-f ^ 2 / Q - c * (d ^ 2 + e ^ 2)) ≤
        (2 * J + L ^ 2 * q * Q / (Q - q)) + (-2 * P) + -f ^ 2 / Q := by
    nlinarith [mul_nonneg hc.le (sq_nonneg e)]
  calc
    k * k' ≤ A ^ 2 * Real.exp (-2 * N) *
        Real.exp (-f ^ 2 / Q - c * (d ^ 2 + e ^ 2)) := hh
    _ = A ^ 2 * Real.exp (-2 * N + (-f ^ 2 / Q - c * (d ^ 2 + e ^ 2))) := by
      rw [Real.exp_add]
      ring
    _ ≤ A ^ 2 * Real.exp
        ((2 * J + L ^ 2 * q * Q / (Q - q)) + (-2 * P) + -f ^ 2 / Q) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (sq_nonneg A)
    _ = _ := by simp only [Real.exp_add]; ring

private theorem earlier_physical_budget {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (L : ℝ) :
    (L / Real.sqrt Δ) ^ 2 * ((8 + ε / 2) * Δ) * ((8 + ε) * Δ) /
        (((8 + ε) * Δ) - ((8 + ε / 2) * Δ)) =
      L ^ 2 * (8 + ε / 2) * (8 + ε) / (ε / 2) := by
  rw [show ((8 + ε) * Δ) - ((8 + ε / 2) * Δ) = (ε / 2) * Δ by ring]
  rw [div_pow, Real.sq_sqrt hΔ.le]
  field_simp [hΔ.ne', hε.ne']

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- The extra-past clause of `Thm_HK_pointwise_Gaussian`: both Gaussian
bounds use the entropy based at the source pole and reference `s - τ`.
The only scalar lower bound is at `s`; the past interval needs no scalar
premise. The same coefficient serves every center and both source poles. -/
theorem kernel_gaussian_bounds_earlier_entropy
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t τ ε : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (hpast : a ≤ s - τ) (hst : s < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (hε : 0 < ε) (hscale : ε * (t - s) ≤ τ) (x : M) :
    (∀ z : M, IsHnCenter S.family.metric K x t s z → ∀ y : M,
      K x t y s ≤ earlierGaussianKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) ε *
        (t - s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
        Real.exp (-pointedNashEntropy S.family.metric K (s - τ) s y) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) z y).toReal ^ 2 /
          ((8 + ε) * (t - s)))) ∧
    (∀ y y' : M, K x t y s * K x t y' s ≤
      earlierGaussianKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) ε *
        (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-2 * pointedNashEntropy S.family.metric K (s - τ) s y) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) y y').toReal ^ 2 /
          ((8 + ε) * (t - s)))) := by
  let : ConnectedSpace M :=
    { toPreconnectedSpace := ‹PreconnectedSpace M›, toNonempty := ⟨x⟩ }
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  let n := Module.finrank ℝ E
  let Δ := t - s
  let C := gaussianKernelBound n (Rmin * Δ) (ε / 2)
  let F := Δ ^ (-((n : ℝ) / 2))
  let N := pointedNashEntropy S.family.metric K s t x
  let L := earlierPoleEntropySlope n ε
  let J := earlierPoleEntropyOffset n ε
  let B := L ^ 2 * (8 + ε / 2) * (8 + ε) / (ε / 2)
  let q := (8 + ε / 2) * Δ
  let Q := (8 + ε) * Δ
  have hΔ : 0 < Δ := sub_pos.mpr hst
  have hτ : 0 < τ := (mul_pos hε hΔ).trans_le hscale
  have has : a ≤ s := by linarith only [hpast, hτ]
  have hhalf : 0 < ε / 2 := half_pos hε
  have hC : 1 < C := one_lt_gaussianKernelBound hn (Rmin * Δ) (ε / 2)
  have hCpos : 0 < C := zero_lt_one.trans hC
  have hCsmall : C ≤ C ^ 2 := by nlinarith only [hC, sq_nonneg (C - 1)]
  have hF : 0 < F := Real.rpow_pos_of_pos hΔ _
  have hJ : 0 ≤ J := earlierPoleEntropyOffset_nonneg n hε
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hq : 0 < q := mul_pos (by positivity) hΔ
  have hqQ : q < Q := mul_lt_mul_of_pos_right (by linarith only [hε]) hΔ
  have hFpow : F ^ 2 = Δ ^ (-(n : ℝ)) := by
    dsimp only [F]
    rw [pow_two, ← Real.rpow_add hΔ]
    congr 1
    ring
  have hbudget : (L / Real.sqrt Δ) ^ 2 * q * Q / (Q - q) = B :=
    earlier_physical_budget hΔ hε L
  have hquarter : (L / Real.sqrt Δ) ^ 2 * q * Q / (4 * (Q - q)) = B / 4 := by
    rw [div_mul_eq_div_div_swap, hbudget]
  obtain ⟨hpoint, hproduct⟩ := kernel_gaussian_bounds S hS hK hg hflow hcarrier
    has hst htb hn Rmin hR hhalf x
  have hsingle (z : M) (hz : IsHnCenter S.family.metric K x t s z) (y : M) :
      K x t y s ≤ (C * F) * Real.exp (-N) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) z y).toReal ^ 2 / q) :=
    hpoint z hz y
  have hcomparison (z : M) (hz : IsHnCenter S.family.metric K x t s z) (y : M) :
      -N ≤ -pointedNashEntropy S.family.metric K (s - τ) s y +
        (L / Real.sqrt Δ) * (riemannianEDistOf (S.family.metric s) z y).toReal + J := by
    have hh := neg_pointedNashEntropy_le_earlier_pole S hS hK hg hflow hcarrier
      hpast hst htb hn hε hscale hz y
    simpa only [N, L, J, Δ, n, div_mul_eq_mul_div, mul_div_assoc] using hh
  constructor
  · intro z hz y
    have hh := earlier_point_transfer (mul_nonneg hCpos.le hF.le) hq hqQ
      (hsingle z hz y) (hcomparison z hz y)
    rw [hquarter] at hh
    have hcoeff : C * Real.exp (J + B / 4) ≤ C ^ 2 * Real.exp (2 * J + B) :=
      mul_le_mul hCsmall (Real.exp_le_exp.mpr (by linarith only [hJ, hB]))
        (Real.exp_pos _).le (sq_nonneg C)
    calc
      K x t y s ≤ (C * F) * Real.exp (J + B / 4) *
          Real.exp (-pointedNashEntropy S.family.metric K (s - τ) s y) *
          Real.exp (-(riemannianEDistOf (S.family.metric s) z y).toReal ^ 2 / Q) := hh
      _ = (C * Real.exp (J + B / 4)) * F *
          Real.exp (-pointedNashEntropy S.family.metric K (s - τ) s y) *
          Real.exp (-(riemannianEDistOf (S.family.metric s) z y).toReal ^ 2 / Q) := by ring
      _ ≤ (C ^ 2 * Real.exp (2 * J + B)) * F *
          Real.exp (-pointedNashEntropy S.family.metric K (s - τ) s y) *
          Real.exp (-(riemannianEDistOf (S.family.metric s) z y).toReal ^ 2 / Q) := by
        gcongr
      _ = _ := rfl
  · have hSR (r : ℝ) (hr : r ∈ Ioo a b) (y : M) (v : TangentSpace I y) :
        -2 * ricciTensor (S.family.metric r) y v v ≤
          deriv (fun u => (S.family.metric u).inner y v v) r := by
      have hd := metricDerivAt S hS ⟨r, hflow hr⟩ y v v
      change HasDerivAt _ (-2 * metricRicciAt (S.family.metric r) y (vec2 v v)) r at hd
      simpa only [metricRicciAt_apply_eq_ricciTensor] using hd.deriv.ge
    obtain ⟨z, hz⟩ := hK.exists_isHnCenter hg hSR has hst.le htb x
    intro y y'
    have hpair : K x t y s * K x t y' s ≤ (C * F) ^ 2 *
        Real.exp (-2 * N) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) y y').toReal ^ 2 / q) := by
      rw [mul_pow, hFpow]
      exact (hproduct y y').trans (by gcongr)
    have hh := earlier_product_transfer (hK.positive s t has hst htb x y).le
      (hK.positive s t has hst htb x y').le hq hqQ
      (hsingle z hz y) (hsingle z hz y') hpair (hcomparison z hz y)
    rw [hbudget, mul_pow, hFpow] at hh
    calc
      K x t y s * K x t y' s ≤ C ^ 2 * Δ ^ (-(n : ℝ)) *
          Real.exp (2 * J + B) *
          Real.exp (-2 * pointedNashEntropy S.family.metric K (s - τ) s y) *
          Real.exp (-(riemannianEDistOf (S.family.metric s) y y').toReal ^ 2 / Q) := hh
      _ = _ := by change _ = (C ^ 2 * Real.exp (2 * J + B)) * _ * _ * _; ring

/-- The printed whole-slab scalar hypothesis implies both extra-past
Gaussian inequalities. The earlier reference remains exactly `s - τ`. -/
theorem kernel_gaussian_bounds_earlier_entropy_of_scalar_lower_slab
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t τ ε : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (hpast : a ≤ s - τ) (hst : s < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ r ∈ Icc s t, ∀ y, Rmin ≤ metricScalarAt (S.family.metric r) y)
    (hε : 0 < ε) (hscale : ε * (t - s) ≤ τ) (x : M) :
    (∀ z : M, IsHnCenter S.family.metric K x t s z → ∀ y : M,
      K x t y s ≤ earlierGaussianKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) ε *
        (t - s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
        Real.exp (-pointedNashEntropy S.family.metric K (s - τ) s y) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) z y).toReal ^ 2 /
          ((8 + ε) * (t - s)))) ∧
    (∀ y y' : M, K x t y s * K x t y' s ≤
      earlierGaussianKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) ε *
        (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-2 * pointedNashEntropy S.family.metric K (s - τ) s y) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) y y').toReal ^ 2 /
          ((8 + ε) * (t - s)))) :=
  kernel_gaussian_bounds_earlier_entropy S hS hK hg hflow hcarrier hpast hst htb hn
    Rmin (hR s ⟨le_rfl, hst.le⟩) hε hscale x

end RicciFlow.Bamler.Entropy
