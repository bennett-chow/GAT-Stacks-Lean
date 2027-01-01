/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalLiYau.Local
import RicciFlow.Analysis.Parabolic.LocalLiYau.Constant

/-! # Dimension-only local Li--Yau estimates -/
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis.CutoffProfile
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Local Li--Yau with a dimension-only constant and the actual local Ricci
hypothesis. All geometric cutoffs and the space-time maximum are internal. -/
theorem local_li_yau_estimate
    {D : RealTimeInterval} (g : SmoothRiemannianMetric I M)
    (hc : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ univ))
    (hslice : ∀ t : ℝ, t ∈ D.carrier → ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hpos : ∀ t : ℝ, t ∈ D.carrier → ∀ x : M, 0 < u t x)
    (hpde : ∀ t : ℝ, t ∈ D.regular → ∀ x : M,
      HasDerivAt (fun s => u s x) (laplacian (LeviCivita g) g (u t) x) t)
    {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ D.regular)
    {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r)) (-κ))
    (x : M) (hx : x ∈ riemannianClosedBallOf g o r) :
    liYauQuantityWithParameter g 2 (fun τ z => Real.log (u τ z)) T x ≤
      localLiYauConstant (Module.finrank ℝ E) * (1 / T + κ + (r⁻¹) ^ 2) := by
  let d := Module.finrank ℝ E
  let A := Classical.choose exists_deriv_sq
  let C := derivBound
  let L := localLiYauConstant d
  have hA : 0 ≤ A := (Classical.choose_spec exists_deriv_sq).1
  have hsq : ∀ z : ℝ, deriv value z ^ 2 ≤ A * value z :=
    (Classical.choose_spec exists_deriv_sq).2
  have hC : 0 ≤ C := derivBound_nonneg
  have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hn)
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := le_trans zero_le_one hd
  have hcast : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hn), Nat.cast_one]
  have hraw := local_li_yau_explicit g hc hn u hu hslice hpos hpde hT hslab
    hκ hr hA hsq o hRic x hx
  rw [hcast] at hraw
  have hcoef := RicciFlow.Analysis.Elliptic.cheng_yau_coefficient_bound
    (r := r) hd hC (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA) hκ
  have hcoef2 := mul_le_mul_of_nonneg_left hcoef (by norm_num : (0 : ℝ) ≤ 2)
  have hcut : (2 + 2 * (d : ℝ)) * ((2 / r) ^ 2 * A) ≤
      ((d : ℝ) + 2) * ((2 / r) ^ 2 * (2 * A)) := by
    have hnon := mul_nonneg (sq_nonneg (2 / r)) hA
    nlinarith only [hnon]
  have hcut2 := mul_le_mul_of_nonneg_left hcut (by positivity : 0 ≤ 2 * (d : ℝ))
  have hL : 2 * (d : ℝ) ≤ L := by
    have hp : 0 ≤ 5 * (d : ℝ) * C + 8 * ((d : ℝ) + 2) * A := by positivity
    have hmul := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤
      2 + 5 * (d : ℝ) * C + 8 * ((d : ℝ) + 2) * A by linarith)
      (by positivity : 0 ≤ 2 * (d : ℝ))
    simpa only [mul_one, L, localLiYauConstant, A, C] using hmul
  have htcoef := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ 1 / T)
  have hbound : 2 * (d : ℝ) *
      (1 / T + ((2 / r) * C * (2 * ((d : ℝ) - 1) / r +
        ((d : ℝ) - 1) * Real.sqrt κ) + (2 / r) ^ 2 * C) +
        (2 + 2 * (d : ℝ)) * ((2 / r) ^ 2 * A) + 2 * κ) ≤
      L * (1 / T + κ + (r⁻¹) ^ 2) := by
    dsimp only [L, localLiYauConstant] at htcoef ⊢
    change _ ≤ 2 * (d : ℝ) *
      (2 + 5 * (d : ℝ) * C + 8 * ((d : ℝ) + 2) * A) * _
    nlinarith only [hcoef2, hcut2, htcoef]
  exact hraw.trans hbound

/-- On the local geometric time scale, the curvature and radius terms are
absorbed into inverse time. This is the differential form used by heat Harnack. -/
theorem local_li_yau_short_time
    {D : RealTimeInterval} (g : SmoothRiemannianMetric I M)
    (hc : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ univ))
    (hslice : ∀ t : ℝ, t ∈ D.carrier → ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hpos : ∀ t : ℝ, t ∈ D.carrier → ∀ x : M, 0 < u t x)
    (hpde : ∀ t : ℝ, t ∈ D.regular → ∀ x : M,
      HasDerivAt (fun s => u s x) (laplacian (LeviCivita g) g (u t) x) t)
    {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ D.regular)
    {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r)) (-κ))
    (hscale : T * (κ + (r⁻¹) ^ 2) ≤ 1)
    (x : M) (hx : x ∈ riemannianClosedBallOf g o r) :
    normGradSqFun g (fun y => Real.log (u T y)) x / 2 -
      localLiYauConstant (Module.finrank ℝ E) / T ≤
      deriv (fun s => Real.log (u s x)) T := by
  have hb := local_li_yau_estimate g hc hn u hu hslice hpos hpde hT hslab hκ hr o hRic x hx
  have hL := (localLiYauConstant_pos (lt_of_lt_of_le (by decide : 0 < 2) hn)).le
  have hsmall : κ + (r⁻¹) ^ 2 ≤ 1 / T :=
    (le_div_iff₀ hT).2 (by simpa only [mul_comm] using hscale)
  have hmul := mul_le_mul_of_nonneg_left hsmall hL
  change normGradSqFun g (fun y => Real.log (u T y)) x -
    2 * deriv (fun s => Real.log (u s x)) T ≤ _ at hb
  simp only [div_eq_mul_inv] at hb hmul ⊢
  nlinarith only [hb, hmul]

end RicciFlow.Analysis.Parabolic
