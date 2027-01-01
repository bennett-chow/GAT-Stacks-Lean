/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.GaussianBootstrapAlgebra
import RicciFlow.Bamler.Kernel.GaussianPhysicalScaling
import RicciFlow.Bamler.Kernel.NashGaussianProduct
import RicciFlow.Bamler.Kernel.NashGaussianTrial
import RicciFlow.Bamler.Variance.CenterDistanceComparison
import RicciFlow.Geometry.Metric.SetDistanceApproximation

/-!
# Actual-kernel Gaussian product improvement

The earlier Gaussian trial is used at the selected physical intermediate
slice. All remaining numerical ingredients are produced from the same
actual kernel: the terminal Nash bound, center-ball split, concentration,
center existence and transport, and approximate pairs in the two level sets.
The original source slice is retained in every Nash entropy and source
pole distance. No rescaled metric or replacement kernel is introduced.

This is the conditional improvement step of Bamler I,
arXiv:2008.07093v3, `Lem_Gaussian_estimate`. An initial Gaussian seed and
finite coefficient descent remain separate obligations.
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

private theorem normalized_distance_sq {Δ : ℝ} (hΔ : 0 < Δ) (d c : ℝ) :
    (d / Real.sqrt Δ) ^ 2 / c = d ^ 2 / (c * Δ) := by
  rw [div_pow, Real.sq_sqrt hΔ.le]
  ring

private theorem half_power_sq {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    (u ^ ((n : ℝ) / 2)) ^ 2 = u ^ n := by
  calc
    _ = u ^ (((n : ℝ) / 2) * 2) := by
      rw [Real.rpow_mul hu, Real.rpow_two]
    _ = _ := by rw [div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast]

private theorem trial_coefficient_normalization {Δ θ W Z : ℝ}
    (hΔ : 0 < Δ) (hθ : 0 < θ) (hW : 0 < W) (n : ℕ) :
    (Δ ^ ((n : ℝ) / 2) / W) ^ 2 *
        (4 * (2 * Z / (θ * Δ) ^ ((n : ℝ) / 2)) *
          (2 * Z / (θ * Δ) ^ ((n : ℝ) / 2)) * W ^ 2) =
      16 * Z ^ 2 / θ ^ n := by
  rw [← half_power_sq hθ.le n, Real.mul_rpow hθ.le hΔ.le]
  have hΔp := (Real.rpow_pos_of_pos hΔ ((n : ℝ) / 2)).ne'
  have hθp := (Real.rpow_pos_of_pos hθ ((n : ℝ) / 2)).ne'
  field_simp [hW.ne', hΔp, hθp]
  ring

private theorem gaussian_weight_normalization {Δ : ℝ} (hΔ : 0 < Δ)
    (n : ℕ) (N : ℝ) :
    (Δ ^ ((n : ℝ) / 2) / Real.exp (-N)) ^ 2 *
      (Δ ^ (-(n : ℝ)) * Real.exp (-2 * N)) = 1 := by
  have he : Real.exp (-2 * N) = Real.exp (-N) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he, div_pow, half_power_sq hΔ.le n, Real.rpow_neg hΔ.le,
    Real.rpow_natCast]
  field_simp [(pow_pos hΔ n).ne', Real.exp_ne_zero (-N)]

private theorem normalized_split {k C F J B L E q : ℝ}
    (hJ : 0 ≤ J) (hC : 0 ≤ C) (hF : 0 ≤ F) (hB : 0 ≤ B)
    (hk : k ≤ 4 * C ^ 2 * Real.exp (-q) + 8 * C * F + 4 * F ^ 2)
    (hnear : J * C ≤ B * Real.exp L) (hfar : J * F ≤ B * Real.exp E) :
    J ^ 2 * k ≤ 4 * B ^ 2 * Real.exp (2 * L - q) +
      8 * B ^ 2 * Real.exp (L + E) + 4 * B ^ 2 * Real.exp (2 * E) := by
  have hc := pow_le_pow_left₀ (mul_nonneg hJ hC) hnear 2
  have hf := pow_le_pow_left₀ (mul_nonneg hJ hF) hfar 2
  have hcf := mul_le_mul hnear hfar (mul_nonneg hJ hF)
    (mul_nonneg hB (Real.exp_pos _).le)
  calc
    _ ≤ J ^ 2 * (4 * C ^ 2 * Real.exp (-q) + 8 * C * F + 4 * F ^ 2) :=
      mul_le_mul_of_nonneg_left hk (sq_nonneg J)
    _ = 4 * (J * C) ^ 2 * Real.exp (-q) +
        8 * ((J * C) * (J * F)) + 4 * (J * F) ^ 2 := by ring
    _ ≤ 4 * (B * Real.exp L) ^ 2 * Real.exp (-q) +
        8 * ((B * Real.exp L) * (B * Real.exp E)) + 4 * (B * Real.exp E) ^ 2 := by
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc (by norm_num)) (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_left hcf (by norm_num)))
        (mul_le_mul_of_nonneg_left hf (by norm_num))
    _ = _ := by
      have he₁ : Real.exp L * Real.exp L * Real.exp (-q) = Real.exp (2 * L - q) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have he₂ : Real.exp L * Real.exp E = Real.exp (L + E) := (Real.exp_add _ _).symm
      have he₃ : Real.exp E * Real.exp E = Real.exp (2 * E) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ = 4 * B ^ 2 * (Real.exp L * Real.exp L * Real.exp (-q)) +
            8 * B ^ 2 * (Real.exp L * Real.exp E) +
              4 * B ^ 2 * (Real.exp E * Real.exp E) := by ring
        _ = _ := by rw [he₁, he₂, he₃]

private theorem normalized_empty {k₁ k₂ F J B U E : ℝ}
    (hJ : 0 ≤ J) (hk₂ : 0 ≤ k₂) (hB : 0 ≤ B)
    (hsmall : k₁ ≤ 2 * F) (hother : J * k₂ ≤ U)
    (hfar : J * F ≤ B * Real.exp E) :
    J ^ 2 * (k₁ * k₂) ≤ 2 * B * U * Real.exp E := by
  have h₁ : J * k₁ ≤ 2 * (B * Real.exp E) := by
    have hh := mul_le_mul_of_nonneg_left hsmall hJ
    nlinarith only [hh, hfar]
  have hh := mul_le_mul h₁ hother (mul_nonneg hJ hk₂)
    (show 0 ≤ 2 * (B * Real.exp E) by positivity)
  nlinarith only [hh]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An earlier Gaussian trial at the selected physical intermediate slice
improves the terminal two-pole coefficient. Every remaining premise of the
numerical improvement is produced from the actual Ricci flow and kernel.
All Nash entropies and Gaussian source distances retain reference `s`. -/
theorem kernel_mul_le_gaussian_of_early_trial
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t ε Q κ α Z : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (hε : 0 < ε) (hQ : 0 < Q) (hκ : 0 ≤ κ) (hα : 0 < α)
    (hdeficit : -Rmin * (t - s) ≤ κ)
    (hZ : gaussianProductThreshold (Module.finrank ℝ E) ε Q κ α ≤ Z)
    (htrial : let r := s + gaussianTimeParameter ε Q κ * (t - s)
      ∀ v w c : M, IsHnCenter S.family.metric K v r s c →
        K v r w s ≤ 2 * Z / (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-pointedNashEntropy S.family.metric K s r v) *
          Real.exp (-(riemannianEDistOf (S.family.metric s) c w).toReal ^ 2 /
            (Q * (r - s)))) (x w₁ w₂ : M) :
    K x t w₁ s * K x t w₂ s ≤
      α * Z * (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-2 * pointedNashEntropy S.family.metric K s t x) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) w₁ w₂).toReal ^ 2 /
          ((8 + ε / 2) * (t - s))) := by
  let : ConnectedSpace M :=
    { toPreconnectedSpace := ‹PreconnectedSpace M›, toNonempty := ⟨x⟩ }
  let n := Module.finrank ℝ E
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  let Δ := t - s
  let θ := gaussianTimeParameter ε Q κ
  let r := s + θ * Δ
  let a₀ := (n : ℝ) / 2 + κ
  let U := kernelBound n κ
  let B := U / θ ^ ((n : ℝ) / 2)
  let W := Real.exp (-pointedNashEntropy S.family.metric K s t x)
  let J := Δ ^ ((n : ℝ) / 2) / W
  let d := (riemannianEDistOf (S.family.metric s) w₁ w₂).toReal / Real.sqrt Δ
  let ρ := 10 * Real.sqrt Δ * d
  let L := Real.sqrt (a₀ / θ) * (Real.sqrt (Hn n) + 10 * d)
  let A := (n : ℝ) / (2 * (r - s)) - Rmin
  let h := Real.sqrt (Hn n * (t - r))
  let B₀ := kernelBound n (max 0 (-Rmin * (r - s))) / (r - s) ^ ((n : ℝ) / 2)
  let L₀ := Real.sqrt A * (h + ρ)
  let C := B₀ * W * Real.exp L₀
  let F := B₀ * W * Real.exp (2 * (t - r) * A - (max (ρ - h) 0) ^ 2 / (8 * (t - r)))
  let P := J ^ 2 * (K x t w₁ s * K x t w₂ s)
  have hΔ : 0 < Δ := sub_pos.mpr hst
  have hθs := gaussianTimeParameter_bounds hε hQ hκ
  have hθ : 0 < θ := hθs.1
  have hθ1 : θ < 1 := by have hh : θ ≤ 1 / 2 := hθs.2.1; linarith only [hh]
  have hearly : r - s = θ * Δ := by dsimp only [r]; ring
  have hrecent : t - r = (1 - θ) * Δ := by dsimp only [r, Δ]; ring
  have hsr : s < r := by dsimp only [r]; linarith only [mul_pos hθ hΔ]
  have hrt : r < t := by
    have hh : 0 < t - r := by rw [hrecent]; exact mul_pos (sub_pos.mpr hθ1) hΔ
    exact sub_pos.mp hh
  have hW : 0 < W := Real.exp_pos _
  have hJ : 0 < J := div_pos (Real.rpow_pos_of_pos hΔ _) hW
  have hU : 0 < U := kernelBound_pos hn hκ
  have hB : 0 < B := div_pos hU (Real.rpow_pos_of_pos hθ _)
  have hB₀ : 0 < B₀ := div_pos (kernelBound_pos hn (le_max_left _ _))
    (Real.rpow_pos_of_pos (sub_pos.mpr hsr) _)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hZpos : 0 < Z :=
    (zero_lt_one.trans (one_lt_gaussianProductThreshold hn hκ hα)).trans_le hZ
  have hsqrt : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have hd : 0 ≤ d := div_nonneg ENNReal.toReal_nonneg hsqrt.le
  have hSR (u : ℝ) (hu : u ∈ Ioo a b) (y : M) (v : TangentSpace I y) :
      -2 * ricciTensor (S.family.metric u) y v v ≤
        deriv (fun q => (S.family.metric q).inner y v v) u := by
    have hh := metricDerivAt S hS ⟨u, hflow hu⟩ y v v
    change HasDerivAt _ (-2 * metricRicciAt (S.family.metric u) y (vec2 v v)) u at hh
    simpa only [metricRicciAt_apply_eq_ricciTensor] using hh.deriv.ge
  have hSRsr (u : ℝ) (hu : u ∈ Ioo s r) (y : M) (v : TangentSpace I y) :
      -2 * ricciTensor (S.family.metric u) y v v ≤
        deriv (fun q => (S.family.metric q).inner y v v) u :=
    hSR u ⟨has.trans_lt hu.1, hu.2.trans_le (hrt.le.trans htb)⟩ y v
  obtain ⟨z, hz⟩ := hK.exists_isHnCenter hg hSR (has.trans hsr.le) hrt.le htb x
  let U₁ := {v | K x t w₁ s / 2 ≤ K v r w₁ s} ∩
    riemannianBallOf (S.family.metric r) z ρ
  let U₂ := {v | K x t w₂ s / 2 ≤ K v r w₂ s} ∩
    riemannianBallOf (S.family.metric r) z ρ
  let Sdist := riemannianSetDist (S.family.metric r) U₁ U₂
  let sdist := Sdist / Real.sqrt Δ
  have hsdist : 0 ≤ sdist := div_nonneg
    (riemannianSetDist_nonneg (S.family.metric r) U₁ U₂) hsqrt.le
  have hk (w : M) : 0 ≤ K x t w s := (hK.positive s t has hst htb x w).le
  have hnorm (w : M) : J * K x t w s ≤ U := by
    have hh := kernel_normalized_le_universal S hS hK hg hflow hcarrier
      has hst htb hn Rmin hR κ hκ hdeficit t ⟨hst, le_rfl⟩ x w
    rw [abs_of_pos (hK.positive s t has hst htb x w)] at hh
    simpa only [J, W, Real.exp_neg, div_inv_eq_mul, mul_assoc] using hh
  have hP : P ≤ U ^ 2 := by
    have hh := mul_le_mul (hnorm w₁) (hnorm w₂) (mul_nonneg hJ.le (hk w₂)) hU.le
    dsimp only [P]
    nlinarith only [hh]
  have hBcoef : Δ ^ ((n : ℝ) / 2) * B₀ ≤ B := by
    dsimp only [B₀, B, U]
    rw [hearly]
    exact gaussian_physical_kernel_coefficient_le hn hκ hΔ hθ hθ1.le hdeficit
  have hL : L₀ ≤ L := by
    dsimp only [L₀, A, h, ρ, L]
    rw [hearly, hrecent]
    exact gaussian_physical_near_exponent_le n
      hκ hΔ hθ hθ1.le hdeficit (Hn_pos n).le hd
  have hCnorm : J * C ≤ B * Real.exp L := by
    calc
      _ = (Δ ^ ((n : ℝ) / 2) * B₀) * Real.exp L₀ := by
        dsimp only [J, C]
        field_simp [hW.ne']
      _ ≤ _ := mul_le_mul hBcoef (Real.exp_le_exp.mpr hL) (Real.exp_pos _).le hB.le
  have hFnorm (hlarge : Real.sqrt (Hn n) ≤ d) :
      J * F ≤ B * Real.exp (2 * a₀ / θ - 81 * d ^ 2 / 8) := by
    have he : 2 * (t - r) * A - (max (ρ - h) 0) ^ 2 / (8 * (t - r)) ≤
        2 * a₀ / θ - 81 * d ^ 2 / 8 := by
      dsimp only [A, ρ, h]
      rw [hearly, hrecent]
      exact gaussian_physical_far_exponent_le n
        hκ hΔ hθ hθ1 hdeficit (Hn_pos n).le hlarge
    calc
      _ = (Δ ^ ((n : ℝ) / 2) * B₀) *
          Real.exp (2 * (t - r) * A - (max (ρ - h) 0) ^ 2 / (8 * (t - r))) := by
        dsimp only [J, F]
        field_simp [hW.ne']
      _ ≤ _ := mul_le_mul hBcoef (Real.exp_le_exp.mpr he) (Real.exp_pos _).le hB.le
  have hsplit (hlarge : Real.sqrt (Hn n) ≤ d) :
      P ≤ 4 * B ^ 2 * Real.exp (2 * L - sdist ^ 2 / (8 * (1 - θ))) +
        (8 * B ^ 2 * Real.exp (L + 2 * a₀ / θ - 81 * d ^ 2 / 8) +
          4 * B ^ 2 * Real.exp (4 * a₀ / θ - 81 * d ^ 2 / 4)) := by
    have hh := kernel_mul_le_level_set_distance_add_gaussian_tail S hS hK hg
      hflow hcarrier has hsr hrt htb hn Rmin hR w₁ w₂ hz ρ
    have hsep : -Sdist ^ 2 / (8 * (t - r)) = -sdist ^ 2 / (8 * (1 - θ)) := by
      dsimp only [sdist]
      rw [hrecent, show 8 * ((1 - θ) * Δ) = (8 * (1 - θ)) * Δ by ring]
      simpa only [neg_div] using congrArg (fun u : ℝ => -u)
        (normalized_distance_sq hΔ Sdist (8 * (1 - θ))).symm
    change K x t w₁ s * K x t w₂ s ≤
      4 * C ^ 2 * Real.exp (-Sdist ^ 2 / (8 * (t - r))) + 8 * C * F + 4 * F ^ 2 at hh
    rw [hsep, neg_div] at hh
    have hnormsplit := normalized_split hJ.le hC hF hB.le hh hCnorm (hFnorm hlarge)
    have he₁ : L + (2 * a₀ / θ - 81 * d ^ 2 / 8) =
        L + 2 * a₀ / θ - 81 * d ^ 2 / 8 := by ring
    have he₂ : 2 * (2 * a₀ / θ - 81 * d ^ 2 / 8) =
        4 * a₀ / θ - 81 * d ^ 2 / 4 := by ring
    rw [he₁, he₂] at hnormsplit
    dsimp only [P]
    linarith only [hnormsplit]
  have htrialnorm (hlarge : Real.sqrt (Hn n) ≤ d) :
      (P ≤ 2 * B * U * Real.exp (2 * a₀ / θ) * Real.exp (-d ^ 2)) ∨
      (∀ η : ℝ, 0 < η → ∃ ℓ e₁ e₂ : ℝ,
        0 ≤ ℓ ∧ 0 ≤ e₁ ∧ 0 ≤ e₂ ∧ ℓ < sdist + η ∧
          d ≤ ℓ + e₁ + e₂ + 2 * Real.sqrt (Hn n * θ) ∧
          P ≤ 16 * Z ^ 2 / θ ^ n *
            Real.exp (2 * L - (e₁ ^ 2 + e₂ ^ 2) / (Q * θ))) := by
    have hweak : 2 * B * U * Real.exp (2 * a₀ / θ - 81 * d ^ 2 / 8) ≤
        2 * B * U * Real.exp (2 * a₀ / θ) * Real.exp (-d ^ 2) := by
      calc
        _ ≤ 2 * B * U * Real.exp (2 * a₀ / θ - d ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg d]))
            (by positivity)
        _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring
    by_cases h₁ : 2 * F < K x t w₁ s
    · by_cases h₂ : 2 * F < K x t w₂ s
      · right
        have hU₁ : U₁.Nonempty := half_value_set_nonempty_of_gaussian_tail_lt
          S hS hK hg hflow hcarrier has hsr hrt htb hn Rmin hR w₁ hz ρ h₁
        have hU₂ : U₂.Nonempty := half_value_set_nonempty_of_gaussian_tail_lt
          S hS hK hg hflow hcarrier has hsr hrt htb hn Rmin hR w₂ hz ρ h₂
        intro η hη
        obtain ⟨v₁, hv₁, v₂, hv₂, _, hvdist⟩ :=
          exists_pair_riemannianDist_lt_setDist_add (S.family.metric r) hU₁ hU₂
            (mul_pos hη hsqrt)
        obtain ⟨c₁, hc₁⟩ := hK.exists_isHnCenter hg hSR has hsr.le (hrt.le.trans htb) v₁
        obtain ⟨c₂, hc₂⟩ := hK.exists_isHnCenter hg hSR has hsr.le (hrt.le.trans htb) v₂
        let ℓ := (riemannianEDistOf (S.family.metric r) v₁ v₂).toReal / Real.sqrt Δ
        let e₁ := (riemannianEDistOf (S.family.metric s) c₁ w₁).toReal / Real.sqrt Δ
        let e₂ := (riemannianEDistOf (S.family.metric s) c₂ w₂).toReal / Real.sqrt Δ
        refine ⟨ℓ, e₁, e₂, div_nonneg ENNReal.toReal_nonneg hsqrt.le,
          div_nonneg ENNReal.toReal_nonneg hsqrt.le,
          div_nonneg ENNReal.toReal_nonneg hsqrt.le, ?_, ?_, ?_⟩
        · apply (div_lt_iff₀ hsqrt).mpr
          have he : (sdist + η) * Real.sqrt Δ = Sdist + η * Real.sqrt Δ := by
            dsimp only [sdist]
            field_simp [hsqrt.ne']
          rw [he]
          exact hvdist
        · have hh := hc₁.source_dist_le_of_center_transport hK hg has
            (hrt.le.trans htb) hSRsr hc₂ w₁ w₂
          have hr : Real.sqrt (Hn n * (r - s)) / Real.sqrt Δ =
              Real.sqrt (Hn n * θ) := by
            rw [hearly, show Hn n * (θ * Δ) = (Hn n * θ) * Δ by ring,
              Real.sqrt_mul (mul_nonneg (Hn_pos n).le hθ.le)]
            field_simp [hsqrt.ne']
          have hdiv := div_le_div_of_nonneg_right hh hsqrt.le
          simp only [add_div, mul_div_assoc] at hdiv
          rw [hr] at hdiv
          dsimp only [d, ℓ, e₁, e₂]
          linarith only [hdiv]
        · let Ce := 2 * Z / (r - s) ^ ((n : ℝ) / 2)
          let q₁ := (riemannianEDistOf (S.family.metric s) c₁ w₁).toReal ^ 2 / (Q * (r - s))
          let q₂ := (riemannianEDistOf (S.family.metric s) c₂ w₂).toReal ^ 2 / (Q * (r - s))
          have hCe : 0 ≤ Ce := by dsimp only [Ce]; positivity
          have ht₁ : K v₁ r w₁ s ≤ Ce *
              Real.exp (-pointedNashEntropy S.family.metric K s r v₁) * Real.exp (-q₁) := by
            simpa only [neg_div] using htrial v₁ w₁ c₁ hc₁
          have ht₂ : K v₂ r w₂ s ≤ Ce *
              Real.exp (-pointedNashEntropy S.family.metric K s r v₂) * Real.exp (-q₂) := by
            simpa only [neg_div] using htrial v₂ w₂ c₂ hc₂
          have hh := kernel_mul_le_of_early_pointwise_bounds S hS hK hg hflow hcarrier
            has hsr hrt.le htb hn Rmin hR hz hv₁ hv₂ hCe hCe ht₁ ht₂
          change K x t w₁ s * K x t w₂ s ≤
            4 * Ce * Ce * W ^ 2 * Real.exp (2 * L₀ - q₁ - q₂) at hh
          have hcoef : J ^ 2 * (4 * Ce * Ce * W ^ 2) = 16 * Z ^ 2 / θ ^ n := by
            dsimp only [J, Ce]
            rw [hearly]
            exact trial_coefficient_normalization hΔ hθ hW n
          have hq₁ : q₁ = e₁ ^ 2 / (Q * θ) := by
            dsimp only [q₁, e₁]
            rw [hearly, normalized_distance_sq hΔ, mul_assoc]
          have hq₂ : q₂ = e₂ ^ 2 / (Q * θ) := by
            dsimp only [q₂, e₂]
            rw [hearly, normalized_distance_sq hΔ, mul_assoc]
          calc
            P ≤ J ^ 2 * (4 * Ce * Ce * W ^ 2 * Real.exp (2 * L₀ - q₁ - q₂)) :=
              mul_le_mul_of_nonneg_left hh (sq_nonneg J)
            _ = (16 * Z ^ 2 / θ ^ n) * Real.exp (2 * L₀ - q₁ - q₂) := by
              rw [← mul_assoc, hcoef]
            _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
              rw [hq₁, hq₂]
              simp only [div_eq_mul_inv]
              nlinarith only [hL])) (by positivity)
      · left
        have hh := normalized_empty hJ.le (hk w₁) hB.le
          (le_of_not_gt h₂) (hnorm w₁) (hFnorm hlarge)
        have hh' : P ≤ 2 * B * U * Real.exp (2 * a₀ / θ - 81 * d ^ 2 / 8) := by
          dsimp only [P]
          simpa only [mul_comm (K x t w₂ s) (K x t w₁ s)] using hh
        exact hh'.trans hweak
    · left
      exact (normalized_empty hJ.le (hk w₂) hB.le
        (le_of_not_gt h₁) (hnorm w₂) (hFnorm hlarge)).trans hweak
  have hfinal := gaussian_product_improvement hn hε hQ hκ hα hZ hd hsdist hP
    hsplit htrialnorm
  have hdist : -d ^ 2 / (8 + ε / 2) =
      -(riemannianEDistOf (S.family.metric s) w₁ w₂).toReal ^ 2 /
        ((8 + ε / 2) * Δ) := by
    dsimp only [d]
    rw [neg_div, normalized_distance_sq hΔ, ← neg_div]
  rw [hdist] at hfinal
  have hweight : J ^ 2 * (Δ ^ (-(n : ℝ)) *
      Real.exp (-2 * pointedNashEntropy S.family.metric K s t x)) = 1 :=
    gaussian_weight_normalization hΔ n _
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hJ)).mp
  calc
    J ^ 2 * (K x t w₁ s * K x t w₂ s) ≤
        α * Z * Real.exp (-(riemannianEDistOf (S.family.metric s) w₁ w₂).toReal ^ 2 /
          ((8 + ε / 2) * Δ)) := hfinal
    _ = J ^ 2 * (α * Z * Δ ^ (-(n : ℝ)) *
        Real.exp (-2 * pointedNashEntropy S.family.metric K s t x) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) w₁ w₂).toReal ^ 2 /
          ((8 + ε / 2) * Δ))) := by
      calc
        _ = (α * Z * Real.exp
            (-(riemannianEDistOf (S.family.metric s) w₁ w₂).toReal ^ 2 /
              ((8 + ε / 2) * Δ))) *
              (J ^ 2 * (Δ ^ (-(n : ℝ)) *
                Real.exp (-2 * pointedNashEntropy S.family.metric K s t x))) := by
          rw [hweight, mul_one]
        _ = _ := by ring

end RicciFlow.Bamler.Entropy
