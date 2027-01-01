/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashSplit
import RicciFlow.Bamler.Kernel.BootstrapNormalization
import RicciFlow.Bamler.Kernel.BootstrapOscillationScaling

/-!
# Affine improvement of the actual entropy-normalized heat kernel

For a fixed initial time and terminal horizon, an all-pole bootstrap bound
improves by a factor of one half, up to a dimension/scalar-deficit constant.
The proof constructs the midpoint, recent time, and one actual center, and
uses the same kernel and original entropy reference in every estimate.

This is the affine step in Bamler I, arXiv:2008.07093v3, proof of
`Thm_HK_Linfty_bound`. Existence of a finite initial coefficient and its
supremum absorption are separate ingredients.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An all-pole entropy-normalized bound on `(s,T]` improves to a universal
constant plus half of its starting coefficient. The scalar bound is at the
original reference time `s`, and the allowed numerical dependency is only
the dimension and an upper bound for `-Rmin * (T-s)`. -/
theorem kernel_normalized_affine_improvement
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (κ : ℝ) (hκ : 0 ≤ κ) (hdeficit : -Rmin * (T - s) ≤ κ)
    {Z : ℝ} (hZ : 0 ≤ Z)
    (hbootstrap : ∀ q ∈ Ioc s T, ∀ y w,
      (q - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (pointedNashEntropy S.family.metric K s q y) * |K y q w s| ≤ Z) :
    ∀ t ∈ Ioc s T, ∀ x w,
      (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (pointedNashEntropy S.family.metric K s t x) * |K x t w s| ≤
      kernelBound (Module.finrank ℝ E) κ / 2 + Z / 2 := by
  let n := Module.finrank ℝ E
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  have hKsT := hK.restrict hg has hsT hTb
  have hgsT := hg.mono has hTb
  have hflowsT : Ioo s T ⊆ D.regular := fun _ hq =>
    hflow ⟨has.trans_lt hq.1, hq.2.trans_le hTb⟩
  have hcarriersT : Icc s T ⊆ D.carrier := fun _ hq =>
    hcarrier ⟨has.trans hq.1, hq.2.trans hTb⟩
  have hSR (q : ℝ) (hq : q ∈ Ioo s T) (y : M) (v : TangentSpace I y) :
      -2 * ricciTensor (S.family.metric q) y v v ≤
        deriv (fun u => (S.family.metric u).inner y v v) q := by
    have h := metricDerivAt S hS ⟨q, hflowsT hq⟩ y v v
    change HasDerivAt _ (-2 * metricRicciAt (S.family.metric q) y (vec2 v v)) q at h
    simpa only [metricRicciAt_apply_eq_ricciTensor] using h.deriv.ge
  have hslice (q : ℝ) (hq : q ∈ Ioc s T) (y w : M) :
      |K y q w s| ≤ (Z / (q - s) ^ ((n : ℝ) / 2)) *
        Real.exp (-pointedNashEntropy S.family.metric K s q y) := by
    have hp : 0 < (q - s) ^ ((n : ℝ) / 2) :=
      Real.rpow_pos_of_pos (sub_pos.mpr hq.1) _
    have he := Real.exp_pos (pointedNashEntropy S.family.metric K s q y)
    have hb : |K y q w s| ≤
        Z / ((q - s) ^ ((n : ℝ) / 2) *
          Real.exp (pointedNashEntropy S.family.metric K s q y)) :=
      (le_div_iff₀ (mul_pos hp he)).mpr
        (by simpa only [mul_comm, mul_left_comm, mul_assoc] using hbootstrap q hq y w)
    calc
      _ ≤ Z / ((q - s) ^ ((n : ℝ) / 2) *
          Real.exp (pointedNashEntropy S.family.metric K s q y)) := hb
      _ = (Z / (q - s) ^ ((n : ℝ) / 2)) *
          Real.exp (-pointedNashEntropy S.family.metric K s q y) := by
        rw [Real.exp_neg]
        simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm]
  intro t ht x w
  let Δ := t - s
  let δ := (1 - timeScale n κ ^ 2) * Δ
  let ε := timeScale n κ ^ 2 * Δ
  let m := s + Δ / 2
  let r := s + δ
  let N := pointedNashEntropy S.family.metric K s t x
  have hΔ : 0 < Δ := sub_pos.mpr ht.1
  have hgap := timeScale_gap_bounds hn hκ hΔ
  have hms : m - s = Δ / 2 := by dsimp only [m]; ring
  have hrs : r - s = δ := by dsimp only [r]; ring
  have htr : t - r = ε := by dsimp only [r, δ, ε, Δ]; ring
  have hrm : r - m = δ - Δ / 2 := by dsimp only [r, m]; ring
  have hsm : s < m := by
    apply sub_pos.mp
    rw [hms]
    exact half_pos hΔ
  have hmr : m < r := by
    apply sub_pos.mp
    rw [hrm]
    exact sub_pos.mpr hgap.2.2.1
  have hrt : r < t := by
    apply sub_pos.mp
    rw [htr]
    exact hgap.1
  have hsr := hsm.trans hmr
  have hmT : m ≤ T := (hmr.trans hrt).le.trans ht.2
  have hrT : r ≤ T := hrt.le.trans ht.2
  have hRt : -Rmin * Δ ≤ κ :=
    scalar_deficit_le_on_subinterval hκ hdeficit hΔ.le (sub_le_sub_right ht.2 s)
  let Bm := Z / (m - s) ^ ((n : ℝ) / 2)
  let Br := Z / (r - s) ^ ((n : ℝ) / 2)
  have hBm : 0 ≤ Bm := div_nonneg hZ (Real.rpow_pos_of_pos (sub_pos.mpr hsm) _).le
  have hBr : 0 ≤ Br := div_nonneg hZ (Real.rpow_pos_of_pos (sub_pos.mpr hsr) _).le
  have hboundm (y : M) : |K y m w s| ≤ Bm *
      Real.exp (-pointedNashEntropy S.family.metric K s m y) :=
    hslice m ⟨hsm, hmT⟩ y w
  have hboundr (y : M) : |K y r w s| ≤ Br *
      Real.exp (-pointedNashEntropy S.family.metric K s r y) :=
    hslice r ⟨hsr, hrT⟩ y w
  obtain ⟨z, hz⟩ := hKsT.exists_isHnCenter hgsT hSR hsr.le hrt.le ht.2 x
  have hsplit := kernel_le_center_split_of_entropy_bounds S hS hKsT hgsT
    hflowsT hcarriersT le_rfl hsm hmr hrt ht.2 hn Rmin hR w
    hBm hBr hboundm hboundr hz (one_lt_tailScale n)
  let ρ := Real.sqrt (tailScale n * (Hn n * ε))
  let V := (1 - (tailScale n)⁻¹) *
    (4 * Real.pi * Real.exp 1 * ε) ^ ((n : ℝ) / 2) *
    Real.exp (N - Real.sqrt (((n : ℝ) - 2 * ε * Rmin) / (tailScale n - 1)))
  let C := (Z / (Δ / 2) ^ ((n : ℝ) / 2)) / Real.sqrt (2 * (δ - Δ / 2)) *
    Real.exp (2 * (δ - Δ / 2) * ((n : ℝ) / (2 * (Δ / 2)) - Rmin) +
      Real.sqrt ((n : ℝ) / (2 * δ) - Rmin) *
        (Real.sqrt (Hn n * ε) + ρ) - N)
  let F := (Z / δ ^ ((n : ℝ) / 2)) * Real.sqrt ((tailScale n)⁻¹) *
    Real.exp (-N + 2 * ε * ((n : ℝ) / (2 * δ) - Rmin))
  let W := Δ ^ ((n : ℝ) / 2) * Real.exp N
  have hsplit' : K x t w s ≤ Real.exp (-Rmin * δ) / V + 2 * C * ρ + F := by
    simpa only [Bm, Br, hms, hrs, htr, hrm] using hsplit
  have hmass : W * (Real.exp (-Rmin * δ) / V) ≤ kernelBound n κ / 2 :=
    normalized_volume_average_le N hn hκ hΔ hRt
  have hosc : W * (2 * C * ρ) ≤ Z / 4 :=
    normalized_oscillation_le N hn hκ hΔ hRt hZ
  have htail : W * F ≤ Z / 8 := normalized_tail_le N hn hκ hΔ hRt hZ
  have hW : 0 < W := mul_pos (Real.rpow_pos_of_pos hΔ _) (Real.exp_pos N)
  have hKpos := hKsT.positive s t le_rfl ht.1 ht.2 x w
  change W * |K x t w s| ≤ kernelBound n κ / 2 + Z / 2
  rw [abs_of_pos hKpos]
  calc
    _ ≤ W * (Real.exp (-Rmin * δ) / V + 2 * C * ρ + F) :=
      mul_le_mul_of_nonneg_left hsplit' hW.le
    _ = W * (Real.exp (-Rmin * δ) / V) + W * (2 * C * ρ) + W * F := by ring
    _ ≤ kernelBound n κ / 2 + Z / 4 + Z / 8 :=
      add_le_add (add_le_add hmass hosc) htail
    _ ≤ kernelBound n κ / 2 + Z / 2 := by linarith only [hZ]

end RicciFlow.Bamler.Entropy
