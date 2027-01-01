/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Laplacian.Comparison
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Formula
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

/-!
# Two-point parabolic support comparison

The analytic comparison step of ER-DIST-energy-barrier. The actual geometric
upper support is a separate producer; this module does not assert its existence.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Topology ContDiff

/-- At a minimum relative to the past, a genuine time derivative is nonpositive. -/
theorem IsLocalMinOn.deriv_nonpos_Iic {f : ℝ → ℝ} {t : ℝ}
    (h : IsLocalMinOn f (Iic t) t) (hf : DifferentiableAt ℝ f t) :
    deriv f t ≤ 0 := by
  have hcone : (-1 : ℝ) ∈ posTangentConeAt (Iic t) t := by
    apply mem_posTangentConeAt_of_segment_subset
    exact (convex_Iic t).segment_subset (le_refl t) (by simp)
  have hh := h.hasFDerivWithinAt_nonneg hf.hasFDerivAt.hasFDerivWithinAt hcone
  simpa only [fderiv_eq_smul_deriv, smul_eq_mul, neg_one_mul, neg_nonneg] using hh

namespace DifferentialGeometry.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Actual heat operator on two spatial arguments, using the same metric on each. -/
def twoPointHeatOperator (g : ℝ → SmoothRiemannianMetric I M)
    (u : ℝ → M → M → ℝ) (t : ℝ) (x y : M) : ℝ :=
  deriv (fun s => u s x y) t -
    laplacian (LeviCivita (g t)) (g t) (fun z => u t z y) x -
    laplacian (LeviCivita (g t)) (g t) (fun z => u t x z) y

/-- A local minimum relative to past times orders the actual two-point heat operators.
The spatial points must be interior; no time extension of the test inequality is assumed. -/
theorem twoPointHeatOperator_le_of_past_min
    (g : ℝ → SmoothRiemannianMetric I M) {b ψ : ℝ → M → M → ℝ}
    {t : ℝ} {x y : M} (hx : I.IsInteriorPoint x) (hy : I.IsInteriorPoint y)
    (hbt : DifferentiableAt ℝ (fun s => b s x y) t)
    (hψt : DifferentiableAt ℝ (fun s => ψ s x y) t)
    (hbx : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun z => b t z y) x)
    (hby : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun z => b t x z) y)
    (hψx : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun z => ψ t z y) x)
    (hψy : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun z => ψ t x z) y)
    (hmin : IsLocalMinOn (fun p : ℝ × M × M => b p.1 p.2.1 p.2.2 -
      ψ p.1 p.2.1 p.2.2) {p | p.1 ≤ t} (t, x, y)) :
    twoPointHeatOperator g b t x y ≤ twoPointHeatOperator g ψ t x y := by
  have htmin : IsLocalMinOn (fun s => b s x y - ψ s x y) (Iic t) t := by
    exact hmin.comp_continuousOn (g := fun s => (s, x, y))
      (fun s hs => hs) (by fun_prop) (le_refl t)
  have hxmini := hmin.comp_continuousOn (g := fun z => (t, z, y))
    (s := univ) (fun _ _ => le_refl t) (by fun_prop) (mem_univ x)
  have hymini := hmin.comp_continuousOn (g := fun z => (t, x, z))
    (s := univ) (fun _ _ => le_refl t) (by fun_prop) (mem_univ y)
  have hxmin : IsLocalMin (fun z => b t z y - ψ t z y) x := by
    simpa only [IsLocalMinOn, IsLocalMin, nhdsWithin_univ, Function.comp_def] using hxmini
  have hymin : IsLocalMin (fun z => b t x z - ψ t x z) y := by
    simpa only [IsLocalMinOn, IsLocalMin, nhdsWithin_univ, Function.comp_def] using hymini
  have htime := htmin.deriv_nonpos_Iic (hbt.sub hψt)
  rw [deriv_fun_sub hbt hψt] at htime
  have hmc : IsMetricCompatible (I := I) (LeviCivita (g t)) (g t) := by
    simpa only [LeviCivita] using leviCivitaConnectionOfMetric_isMetricCompatible (g t)
  have hxl := laplacian_le_of_isLocalMin_sub (LeviCivita (g t)) (g t)
    hmc hx hbx hψx hxmin
  have hyl := laplacian_le_of_isLocalMin_sub (LeviCivita (g t)) (g t)
    hmc hy hby hψy hymin
  unfold twoPointHeatOperator
  linarith

/-- Interior-time comparison follows by restricting a full neighborhood to its past. -/
theorem twoPointHeatOperator_le_of_local_min
    (g : ℝ → SmoothRiemannianMetric I M) {b ψ : ℝ → M → M → ℝ}
    {t : ℝ} {x y : M} (hx : I.IsInteriorPoint x) (hy : I.IsInteriorPoint y)
    (hbt : DifferentiableAt ℝ (fun s => b s x y) t)
    (hψt : DifferentiableAt ℝ (fun s => ψ s x y) t)
    (hbx : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun z => b t z y) x)
    (hby : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun z => b t x z) y)
    (hψx : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun z => ψ t z y) x)
    (hψy : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun z => ψ t x z) y)
    (hmin : IsLocalMin (fun p : ℝ × M × M => b p.1 p.2.1 p.2.2 -
      ψ p.1 p.2.1 p.2.2) (t, x, y)) :
    twoPointHeatOperator g b t x y ≤ twoPointHeatOperator g ψ t x y :=
  twoPointHeatOperator_le_of_past_min g hx hy hbt hψt hbx hby hψx hψy
    (hmin.isLocalMinOn _)

/-- A smooth upper support transfers its operator lower bound to any smooth lower
contact test from the past. This comparison does not construct the upper support. -/
theorem twoPointHeatOperator_lower_test_of_upper_support
    (g : ℝ → SmoothRiemannianMetric I M) {u b ψ : ℝ → M → M → ℝ}
    {t c : ℝ} {x y : M} (hx : I.IsInteriorPoint x) (hy : I.IsInteriorPoint y)
    (hbt : DifferentiableAt ℝ (fun s => b s x y) t)
    (hψt : DifferentiableAt ℝ (fun s => ψ s x y) t)
    (hbx : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun z => b t z y) x)
    (hby : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun z => b t x z) y)
    (hψx : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun z => ψ t z y) x)
    (hψy : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun z => ψ t x z) y)
    (hbu : b t x y = u t x y) (hψu : ψ t x y = u t x y)
    (hupper : ∀ᶠ p : ℝ × M × M in 𝓝[{p | p.1 ≤ t}] (t, x, y),
      u p.1 p.2.1 p.2.2 ≤ b p.1 p.2.1 p.2.2)
    (hlower : ∀ᶠ p : ℝ × M × M in 𝓝[{p | p.1 ≤ t}] (t, x, y),
      ψ p.1 p.2.1 p.2.2 ≤ u p.1 p.2.1 p.2.2)
    (hbound : c ≤ twoPointHeatOperator g b t x y) :
    c ≤ twoPointHeatOperator g ψ t x y := by
  apply hbound.trans
  apply twoPointHeatOperator_le_of_past_min g hx hy hbt hψt hbx hby hψx hψy
  change ∀ᶠ p : ℝ × M × M in 𝓝[{p | p.1 ≤ t}] (t, x, y),
    b t x y - ψ t x y ≤ b p.1 p.2.1 p.2.2 - ψ p.1 p.2.1 p.2.2
  filter_upwards [hupper, hlower] with p hp hq
  rw [hbu, hψu, sub_self]
  exact sub_nonneg.mpr (hq.trans hp)

end DifferentialGeometry.Analysis.Parabolic
