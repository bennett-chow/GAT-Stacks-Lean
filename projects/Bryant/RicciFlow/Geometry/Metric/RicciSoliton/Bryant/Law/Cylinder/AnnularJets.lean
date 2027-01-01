/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex - assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.StableInterior
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.EndJetScale

/-! # Uniform interior jets for normalized tensors on escaping annuli

The comparison radii, the stable tensor and its Ricci coefficient may all vary.
Only a uniform zeroth - order bound on the annulus is needed. The order - dependent
constant and the starting radius are chosen before the tensor. -/

noncomputable section
open Manifold Bundle Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

/-- Interior spatial estimates at all finite orders on a rescaled soliton annulus. -/
theorem eventually_stable_annular_jets (C : NormalEndChart g f) (hs : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates) (j : ℕ) {a b δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ L ≥ 0, ∀ᶠ R : ℝ in atTop, ∀ (A : Field 2), SteadyStabilityEquation g (-f) A →
      ∀ B ≥ 0, (∀ y, a * R ≤ f y → f y ≤ b * R → covariantJetSize g A 0 y ≤ B) →
      ∀ x, (a + δ) * R ≤ f x → f x ≤ (b - δ) * R →
      ScaleJetBound g A x j 0 (√R)⁻¹ (L * B) := by
  obtain ⟨K,hK,hj⟩ := eventually_curvature_scale_jets C hc j ha
  let d := δ / (2:ℝ) ^ j
  let D := d⁻¹
  have hd : 0 < d := div_pos hδ (by positivity)
  have hD : 0 ≤ D := (inv_pos.mpr hd).le
  refine ⟨bandJetConstant K D j,bandJetConstant_nonneg ..,?_⟩
  filter_upwards [hj,eventually_gt_atTop (C.start / a),eventually_ge_atTop (1:ℝ)]
    with R hR hstart hlarge
  intro A hA B hB hbase x hx hx'
  let w := (√R)⁻¹
  let r := d * R
  have hpr := zero_lt_one.trans_le hlarge
  have hw : 0 < w := inv_pos.mpr (Real.sqrt_pos.mpr hpr)
  have hw₁ : w ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact (Real.one_le_sqrt.mpr hlarge)
  have hep : (2:ℝ) ^ j * r = δ * R := by
    dsimp [r,d]
    field_simp
  have hr : 0 < r := mul_pos hd hpr
  have hend : C.start < f x - 2 ^ j * r := by
    rw [hep]
    nlinarith only [hx,(div_lt_iff₀ ha).mp hstart]
  have hwidth : r⁻¹ ≤ D * w ^ 2 := by
    dsimp [r,D,w]
    rw [mul_inv_rev,inv_pow,Real.sq_sqrt hpr.le]
    exact le_of_eq (mul_comm ..)
  have hband (y : M) (hy : |f y - f x| ≤ 2 ^ j * r) : a * R ≤ f y ∧ f y ≤ b * R := by
    rw [hep] at hy
    obtain ⟨hl,hu⟩ := abs_le.mp hy
    constructor <;> nlinarith only [hl,hu,hx,hx']
  exact stable_interior_jets C hs hA j (f x) hr hend hw hw₁ hD hK hB hwidth
    (fun y hy => hR y (hband y hy).1) (fun y hy => hbase y (hband y hy).1 (hband y hy).2)
    x (by simpa using hr.le)

end BryantLaw
