/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.CanonicalConnection
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Exact heat residual of natural powers of a signed function -/

set_option autoImplicit false
noncomputable section
open Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Parabolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The intrinsic heat chain rule for every natural power at least two.
The base may vanish or change sign. Only joint C2 regularity at the
selected point is required; no flow equation or heat equation is assumed. -/
theorem heat_residual_pow_add_two_at (g : SmoothRiemannianMetric I M)
    {u : ℝ → M → ℝ} {t : ℝ} {x : M}
    (hu : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (Function.uncurry u) (t, x)) (n : ℕ) :
    deriv (fun r => u r x ^ (n + 2)) t -
      laplacian (LeviCivita g) g (fun y => u t y ^ (n + 2)) x =
      (n + 2 : ℝ) * u t x ^ (n + 1) *
        (deriv (fun r => u r x) t - laplacian (LeviCivita g) g (u t) x) -
      (n + 2 : ℝ) * (n + 1) * u t x ^ n * normGradSqFun g (u t) x := by
  have hs : ContMDiffAt I 𝓘(ℝ) 2 (u t) x :=
    hu.comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  have ht : DifferentiableAt ℝ (fun r => u r x) t :=
    (hu.comp t (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt
      (by norm_num)
  have hn := ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hs).mono
    (fun y hy => hy.mdifferentiableAt (by norm_num))
  have hg := (gradientFun_contMDiffAt_one g hs).mdifferentiableAt one_ne_zero
  have hnat : n + 2 - 1 = n + 1 := by omega
  have hd : deriv (fun z : ℝ => z ^ (n + 2)) = fun z => (n + 2 : ℝ) * z ^ (n + 1) := by
    funext z
    simp only [deriv_pow_field, hnat, Nat.cast_add, Nat.cast_ofNat]
  have hdd (z : ℝ) : HasDerivAt (deriv (fun w : ℝ => w ^ (n + 2)))
      ((n + 2 : ℝ) * (n + 1) * z ^ n) z := by
    rw [hd]
    convert (hasDerivAt_pow (n + 1) z).const_mul (n + 2 : ℝ) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have hlap := laplacian_comp_at (LeviCivita g) g
    (fun z => (hasDerivAt_pow (n + 2) z).differentiableAt) (hdd (u t x)).differentiableAt hn hg
  rw [(hdd (u t x)).deriv, hd] at hlap
  have htime := (ht.hasDerivAt.pow (n + 2)).deriv
  simp only [Pi.pow_def, hnat, Nat.cast_add, Nat.cast_ofNat] at htime
  rw [htime, hlap]
  change _ - _ = (n + 2 : ℝ) * u t x ^ (n + 1) *
    (deriv (fun r => u r x) t - laplacian (LeviCivita g) g (u t) x) -
    (n + 2 : ℝ) * (n + 1) * u t x ^ n *
      g.inner x (gradientFun g (u t) x) (gradientFun g (u t) x)
  ring

end RicciFlow.Analysis.Parabolic
