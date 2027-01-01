/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashUniform
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Bamler.Kernel.ForwardMassRiccati

/-!
# Polynomial scalar dependence in the entropy-normalized kernel bound

The midpoint scalar bound is universal, so the recent kernel bound has a
dimension-only coefficient. Nash scale monotonicity restores the original
entropy reference, and composition with the sharp later-volume mass gives
the source's polynomial dependence on the original scalar lower bound.

This is the additional coefficient statement in Bamler I,
arXiv:2008.07093v3, `Thm_HK_Linfty_bound`. The initial-slice scalar theorem
and the printed whole-slab scalar variant are both retained. The present
geometric setting is compact, connected, boundaryless and positive dimensional.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.HeatKernelBootstrap

/-- The coefficient in the polynomial scalar bound depends only on dimension.
Its normalization includes the exact Riccati antiderivative factor. -/
def polynomialKernelBound (n : ℕ) : ℝ :=
  kernelBound n ((n : ℝ) / 2) * (2 / (n : ℝ)) ^ ((n : ℝ) / 2)

theorem polynomialKernelBound_pos {n : ℕ} (hn : 0 < n) :
    0 < polynomialKernelBound n := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  exact mul_pos (kernelBound_pos hn (by positivity))
    (Real.rpow_pos_of_pos (div_pos (by norm_num) hn') _)

end RicciFlow.Bamler.HeatKernelBootstrap

namespace RicciFlow.Bamler.Entropy

open RicciFlow.Bamler.HeatKernelBootstrap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An initial scalar lower bound gives the source's polynomial coefficient.
The same actual kernel and original entropy reference `s` occur throughout,
and the dimensional coefficient is defined before all geometric data. -/
theorem kernel_le_entropy_normalized_polynomial
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) (x w : M) :
    K x t w s ≤
      polynomialKernelBound (Module.finrank ℝ E) *
        ((Module.finrank ℝ E : ℝ) - Rmin * (t - s)) ^ ((Module.finrank ℝ E : ℝ) / 2) /
          (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-pointedNashEntropy S.family.metric K s t x) := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  let n : ℝ := Module.finrank ℝ E
  let Δ := t - s
  let m := s + Δ / 2
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hΔ : 0 < Δ := sub_pos.mpr hst
  have hms : m - s = Δ / 2 := by dsimp only [m]; ring
  have htm : t - m = Δ / 2 := by dsimp only [m, Δ]; ring
  have hsm : s < m := sub_pos.mp (by rw [hms]; exact half_pos hΔ)
  have hmt : m < t := sub_pos.mp (by rw [htm]; exact half_pos hΔ)
  have ham : a ≤ m := has.trans hsm.le
  have hmb : m ≤ b := hmt.le.trans htb
  have hcar : Icc s t ⊆ D.carrier :=
    fun q hq => hcarrier ⟨has.trans hq.1, hq.2.trans htb⟩
  have hreg : Ioo s t ⊆ D.regular :=
    fun q hq => hflow ⟨has.trans_lt hq.1, hq.2.trans_le htb⟩
  have hRmid (y : M) : -n / Δ ≤ metricScalarAt (S.family.metric m) y := by
    have h := scalar_lower_bound_from_earlier_slice S hS hsm
      (fun q (hq : q ∈ Icc s m) => hcar ⟨hq.1, hq.2.trans hmt.le⟩)
      (fun q (hq : q ∈ Ioo s m) => hreg ⟨hq.1, hq.2.trans hmt⟩) y
    rw [show 2 * (m - s) = Δ by rw [hms]; ring] at h
    exact h.le
  have hdeficit : max 0 (-(-n / Δ) * (t - m)) = n / 2 := by
    have he : -(-n / Δ) * (t - m) = n / 2 := by
      rw [htm]
      field_simp [hΔ.ne']
    rw [he, max_eq_right (by positivity : 0 ≤ n / 2)]
  have hflowt : Ioo a t ⊆ D.regular :=
    fun q hq => hflow ⟨hq.1, hq.2.trans_le htb⟩
  have hcart : Icc a t ⊆ D.carrier :=
    fun q hq => hcarrier ⟨hq.1, hq.2.trans htb⟩
  have hmono := pointedNashEntropy_antitoneOn_scale S hS hK hg htb hflowt hcart hn x
  have hrecent : t - m ∈ Ioc 0 (t - a) :=
    ⟨sub_pos.mpr hmt, sub_le_sub_left ham t⟩
  have horiginal : t - s ∈ Ioc 0 (t - a) :=
    ⟨sub_pos.mpr hst, sub_le_sub_left has t⟩
  have hN : pointedNashEntropy S.family.metric K s t x ≤
      pointedNashEntropy S.family.metric K m t x := by
    simpa only [sub_sub_cancel] using
      hmono hrecent horiginal (sub_le_sub_left hsm.le t)
  let C := kernelBound (Module.finrank ℝ E) (n / 2) /
    (Δ / 2) ^ (n / 2) * Real.exp (-pointedNashEntropy S.family.metric K s t x)
  have hC : 0 < C :=
    mul_pos (div_pos (kernelBound_pos hn (by positivity))
      (Real.rpow_pos_of_pos (half_pos hΔ) _)) (Real.exp_pos _)
  have hmid (z : M) : K x t z m ≤ C := by
    have h := kernel_le_entropy_normalized S hS hK hg hflow hcarrier
      ham hmt htb hn (-n / Δ) hRmid x z
    rw [hdeficit, htm] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg hN))
      (div_nonneg (kernelBound_pos hn (by positivity)).le
        (Real.rpow_pos_of_pos (half_pos hΔ) _).le))
  let d := 1 - (2 / n) * Rmin * (Δ / 2)
  have hdpos : 0 < d := by
    have h := (scalar_lower_bound_slab S hS hcar hreg hR m ⟨hsm.le, hmt.le⟩).1
    simpa only [n, d, hms] using h
  have hmass : (∫ z, K z m w s ∂sliceVolume S.family.metric m) ≤ d ^ (n / 2) := by
    have h := RicciFlow.Bamler.kernel_later_mass_le_rpow_of_initial_scalar_lower
      S hS hK hg hflow hcarrier has hsm hmb hR w
    simpa only [n, d, hms] using h
  have hd : d = (n - Rmin * Δ) / n := by
    dsimp only [d]
    field_simp [hn'.ne']
  have hnum : 0 < n - Rmin * Δ := by
    have h := mul_pos hdpos hn'
    rwa [hd, div_mul_cancel₀ _ hn'.ne'] at h
  have hpower :
      d ^ (n / 2) / (Δ / 2) ^ (n / 2) =
        (2 / n) ^ (n / 2) * (n - Rmin * Δ) ^ (n / 2) / Δ ^ (n / 2) := by
    rw [← Real.div_rpow hdpos.le (half_pos hΔ).le]
    have he : d / (Δ / 2) = ((2 / n) * (n - Rmin * Δ)) / Δ := by
      rw [hd]
      field_simp [hn'.ne', hΔ.ne']
    rw [he, Real.div_rpow (mul_nonneg (by positivity) hnum.le) hΔ.le,
      Real.mul_rpow (by positivity : 0 ≤ 2 / n) hnum.le]
  have hφ : Continuous (fun z => K x t z m) :=
    (hK.smooth.contMDiff_spatial ham hmt htb).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun z => K x t z m * K z m w s)
      (sliceVolume S.family.metric m) := by
    simpa only [mul_comm] using hK.integrableLater s m has hsm hmb w
      (fun z => K x t z m) hφ
  have hiMass : Integrable (fun z => K z m w s) (sliceVolume S.family.metric m) := by
    simpa only [mul_one] using hK.integrableLater s m has hsm hmb w
      (fun _ => 1) continuous_const
  calc
    K x t w s = ∫ z, K x t z m * K z m w s ∂sliceVolume S.family.metric m :=
      hK.composition s m t has hsm hmt htb x w
    _ ≤ ∫ z, C * K z m w s ∂sliceVolume S.family.metric m :=
      integral_mono hi (hiMass.const_mul C)
        (fun z => mul_le_mul_of_nonneg_right (hmid z)
          (hK.positive s m has hsm hmb z w).le)
    _ = C * ∫ z, K z m w s ∂sliceVolume S.family.metric m := by
      rw [integral_const_mul]
    _ ≤ C * d ^ (n / 2) := mul_le_mul_of_nonneg_left hmass hC.le
    _ = kernelBound (Module.finrank ℝ E) (n / 2) *
        (d ^ (n / 2) / (Δ / 2) ^ (n / 2)) *
          Real.exp (-pointedNashEntropy S.family.metric K s t x) := by
      dsimp only [C]
      ring
    _ = _ := by
      rw [hpower]
      dsimp only [polynomialKernelBound, n, Δ]
      ring

/-- The polynomial coefficient in `Thm_HK_Linfty_bound` under the printed
whole-slab scalar hypothesis. The dimensional coefficient is independent
of geometry, collapsedness, scalar lower bound, endpoints and both poles. -/
theorem kernel_le_entropy_normalized_polynomial_of_scalar_lower_slab
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ q ∈ Icc s t, ∀ y, Rmin ≤ metricScalarAt (S.family.metric q) y)
    (x w : M) :
    K x t w s ≤
      polynomialKernelBound (Module.finrank ℝ E) *
        ((Module.finrank ℝ E : ℝ) - Rmin * (t - s)) ^ ((Module.finrank ℝ E : ℝ) / 2) /
          (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-pointedNashEntropy S.family.metric K s t x) :=
  kernel_le_entropy_normalized_polynomial S hS hK hg hflow hcarrier has hst htb hn Rmin
    (hR s ⟨le_rfl, hst.le⟩) x w

end RicciFlow.Bamler.Entropy
