/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.LocalChengYau
import RicciFlow.Analysis.Elliptic.ChengYauConstant
import RicciFlow.Analysis.Elliptic.LowerSupportChengYau

/-! # Local Cheng--Yau estimate from the actual local Ricci bound -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis.CutoffProfile
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Elliptic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The local Cheng--Yau estimate with a strictly positive dimension-only
constant. All geometric cutoffs and support estimates are proved internally.
No global Ricci, connectedness, noncollapsing or injectivity hypothesis is added. -/
theorem local_cheng_yau_gradient_estimate
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r)
    (o : M) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o (2 * r)))
    (hpos : ∀ y ∈ riemannianBallOf g o (2 * r), 0 < u y)
    (hharm : ∀ y ∈ riemannianBallOf g o (2 * r), laplacian (LeviCivita g) g u y = 0)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r)) (-κ))
    (x : M) (hx : x ∈ riemannianClosedBallOf g o r) :
    Real.sqrt (g.inner x (gradientFun g (fun z => Real.log (u z)) x)
      (gradientFun g (fun z => Real.log (u z)) x)) ≤
      localHarmonicGradientConstant (Module.finrank ℝ E) * (1 / r + Real.sqrt κ) := by
  let d := Module.finrank ℝ E
  let A := Classical.choose exists_deriv_sq
  have hA : 0 ≤ A := (Classical.choose_spec exists_deriv_sq).1
  have hsq : ∀ z : ℝ, deriv value z ^ 2 ≤ A * value z :=
    (Classical.choose_spec exists_deriv_sq).2
  have hC := derivBound_nonneg
  have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hn)
  have hcast : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hn), Nat.cast_one]
  have hraw := local_cheng_yau_squared_explicit g hc hn hκ hr hA hsq o hu hpos hharm hRic x hx
  rw [hcast] at hraw
  have hcoef := cheng_yau_coefficient_bound (r := r) hd hC hA hκ
  have hb := hraw.trans hcoef
  let C := localHarmonicGradientConstant d
  have hCpos : 0 < C := localHarmonicGradientConstant_pos
    (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hCsq : C ^ 2 = (d : ℝ) * (2 + 5 * (d : ℝ) * derivBound + 4 * ((d : ℝ) + 2) * A) := by
    apply Real.sq_sqrt
    positivity
  rw [← hCsq] at hb
  have hv : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  have hs : κ + (r⁻¹) ^ 2 ≤ (1 / r + Real.sqrt κ) ^ 2 := by
    have hh := Real.sq_sqrt hκ
    rw [one_div]
    nlinarith [mul_nonneg hv (Real.sqrt_nonneg κ)]
  have hfinal : g.inner x (gradientFun g (fun z => Real.log (u z)) x)
      (gradientFun g (fun z => Real.log (u z)) x) ≤ (C * (1 / r + Real.sqrt κ)) ^ 2 := by
    have hh := hb.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg C))
    convert hh using 1
    ring
  calc
    _ ≤ Real.sqrt ((C * (1 / r + Real.sqrt κ)) ^ 2) := Real.sqrt_le_sqrt hfinal
    _ = _ := Real.sqrt_sq (by positivity)

end RicciFlow.Analysis.Elliptic
