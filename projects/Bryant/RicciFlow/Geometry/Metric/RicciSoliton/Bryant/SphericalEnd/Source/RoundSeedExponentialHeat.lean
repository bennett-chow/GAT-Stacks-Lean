/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedWorldlinePresentation
import DifferentialGeometry.Geometry.Operator.Cylinder
import RicciFlow.Geometry.Manifold.RegularDomain.CompactSublevel

/-! # Nonnegative exponential comparison waves of the shrinking cylinder -/
noncomputable section
open Set Filter Topology MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff ENNReal Topology
namespace BryantBlueprint
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)

def roundExpWave (k a r : ℝ) (x : RoundCylinder) : ℝ :=
  Real.exp (k * x.2 + k ^ 2 * (r - a))

/-- Exponentials of the harmonic axial height solve the true round heat equation;
the angular factor contributes zero for every shrinking radius. -/
theorem roundExpWave_solves (k a b : ℝ) (hb : b < 0) :
    HeatSolutionOn (fun f => ContMDiff Cyl 𝓘(ℝ, ℝ) ∞ f) cylinderHeatOperator a b
      (fun x => Real.exp (k * x.2)) (roundExpWave k a) := by
  refine ⟨by unfold roundExpWave; fun_prop, fun x => by simp [roundExpWave], ?_⟩
  intro r hr
  refine ⟨Real.contDiff_exp.contMDiff.comp
    ((contMDiff_const.mul contMDiff_snd).add contMDiff_const), ?_⟩
  intro x
  let l : ℝ → ℝ := fun z => Real.exp (k * z + k ^ 2 * (r - a))
  have hl (z : ℝ) : HasDerivAt l (Real.exp (k * z + k ^ 2 * (r - a)) * k) z := by
    convert! (((hasDerivAt_id z).const_mul k).add_const (k ^ 2 * (r - a))).exp using 1
    simp
  have hld : deriv l = fun z => Real.exp (k * z + k ^ 2 * (r - a)) * k :=
    funext fun z => (hl z).deriv
  have hldd : deriv (deriv l) x.2 = l x.2 * k ^ 2 := by
    rw [hld]
    convert! ((hl x.2).mul_const k).deriv using 1
    dsimp [l]
    ring
  have hneg := hr.2.trans_lt hb
  have hg := laplacian_comp_height_cylinderMetric
    (scaleMetric (-4 * r) (by linarith : 0 < -4 * r) BryantLaw.roundLinkMetric)
    (f := l) (by dsimp [l]; fun_prop) x
  rw [cylinderHeatOperator, dite_eq_left hneg]
  change HasDerivWithinAt _ (laplacian _ _ (fun y : RoundCylinder => l y.2) x) _ _
  change laplacian (LeviCivita (cylinderSliceMetric ⟨r, hneg⟩)) (cylinderSliceMetric ⟨r, hneg⟩)
    (fun y : RoundCylinder => l y.2) x = _ at hg
  rw [hg, hldd]
  apply HasDerivAt.hasDerivWithinAt
  convert! (((((hasDerivAt_id r).sub_const a).const_mul (k ^ 2)).const_add (k * x.2)).exp) using 1
  simp [l]

/-- A single compact smooth exhaustion on the whole cylinder; each point is eventually
in the region where every remaining cutoff equals one. -/
theorem exists_round_cutoffs :
    ∃ χ : ℕ → RoundCylinder → ℝ,
      (∀ n, ContMDiff Cyl 𝓘(ℝ, ℝ) ∞ (χ n)) ∧ (∀ n, HasCompactSupport (χ n)) ∧
      (∀ n x, χ n x ∈ Icc 0 1) ∧ ∀ x, ∀ᶠ n in atTop, χ n x = 1 := by
  let K (n : ℕ) := (univ : Set RoundLink) ×ˢ Icc (-(n : ℝ)) n
  have hK (n : ℕ) : IsCompact (K n) := isCompact_univ.prod isCompact_Icc
  choose χ hχ hc _ hone hb using fun n => RicciFlow.Geometry.Manifold.exists_smooth_compact_cutoff
    (I := Cyl) (hK n) isOpen_univ (subset_univ _)
  refine ⟨χ, hχ, hc, hb, ?_⟩
  intro x
  obtain ⟨N, hN⟩ := exists_nat_ge |x.2|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : |x.2| ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  exact subset_of_mem_nhdsSet (hone n) (show x ∈ K n from ⟨mem_univ _, abs_le.mp hn'⟩)

end BryantBlueprint
