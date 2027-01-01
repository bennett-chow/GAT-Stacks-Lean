/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.RadialImage

/-! # Exact radial Lipschitz control inside an original observation ball -/

noncomputable section

open Set Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- In a ball carrying the gradient bound, comparison from the center costs
the actual distance to the endpoint, even arbitrarily close to the boundary. -/
theorem abs_sub_le_radial_dist_mul_of_gradient_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (x : M)
    {R C : ℝ} (hC : 0 ≤ C) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (riemannianBallOf g x R))
    (hgrad : ∀ y ∈ riemannianBallOf g x R, Real.sqrt (normGradSqFun g f y) ≤ C)
    {z : M} (hz : z ∈ riemannianBallOf g x R) :
    |f z - f x| ≤ (riemannianEDistOf g x z).toReal * C := by
  let d := (riemannianEDistOf g x z).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hdR : d < R := (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g x z)).mp hz
  apply le_of_forall_pos_le_add
  intro ε hε
  let s := min ((R - d) / 2) (ε / (C + 1))
  have hs : 0 < s := lt_min (by linarith) (div_pos hε (by positivity))
  have hsub := riemannianBallOf_mono g x (show d + s ≤ R by
    have := min_le_left ((R - d) / 2) (ε / (C + 1))
    dsimp [s]; linarith)
  have hz' : z ∈ riemannianBallOf g x (d + s) :=
    (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g x z)).mpr
      (lt_add_of_pos_right d hs)
  have hh := abs_sub_le_radius_mul_of_gradient_bound g hg x (add_pos_of_nonneg_of_pos hd hs) hC
    (hf.mono hsub) (fun y hy => hgrad y (hsub hy)) hz'
  have hcost := (le_div_iff₀ (by positivity : 0 < C + 1)).mp
    (show s ≤ ε / (C + 1) from min_le_right ..)
  exact hh.trans (by change (d + s) * C ≤ d * C + ε; nlinarith)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
/-- The radius-R ball about any point of the closed B_R(p) lies in B_{2R}(p). -/
theorem riemannianBallOf_subset_double_of_mem_closedBall {g : SmoothRiemannianMetric I M}
    {p x : M} {R : ℝ} (hR : 0 ≤ R) (hx : x ∈ riemannianClosedBallOf g p R) :
    riemannianBallOf g x R ⊆ riemannianBallOf g p (2 * R) := by
  intro y hy
  apply (riemannianEDistOf_triangle g p x y).trans_lt
  apply (ENNReal.add_lt_add_of_le_of_lt (riemannianEDistOf_ne_top g p x) hx hy).trans_le
  rw [← ENNReal.ofReal_add hR hR, two_mul]

end DifferentialGeometry
