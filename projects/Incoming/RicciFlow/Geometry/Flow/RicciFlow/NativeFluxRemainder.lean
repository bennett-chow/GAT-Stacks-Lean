/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeJointFlux

/-! # First-order bounds for the three types of spatial error -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- E measures the small errors. F dominates one, E and the bounded
energy factors. M can depend on the fixed profile and truncation. -/
def nativeFluxRemainderContract : Prop :=
  ∀ M E F : ℝ, 1 ≤ M → 0 ≤ E → 1 ≤ F → E ≤ F →
    let B := M ^ 2 * E * F
    (∀ χ θ W U a d : ℝ, |χ| ≤ 1 → |θ| ≤ 1 → |W| ≤ M →
      |a| ≤ M * E → |d| ≤ E →
      (χ = 0 ∧ d = 0 ∨ W = 0 ∧ a = 0 ∨ |U| ≤ M) →
      |χ * θ * U * a + d * U * (θ * W)| ≤ 2 * B) ∧
    (∀ χ θ W z J g p d : ℝ, |χ| ≤ 1 → |θ| ≤ 1 → |W| ≤ M → |z| ≤ M * E →
      |J| ≤ 2 * E * F → |g| ≤ F → |p| ≤ 2 * M * F → |d| ≤ E →
      |χ * (θ * W * J + z * (g * W + θ * p)) + d * z * (θ * W)| ≤ 6 * B) ∧
    ∀ χ W τ P a g r s d : ℝ, |χ| ≤ 1 → |W| ≤ M → |τ| ≤ M → |P| ≤ M →
      |a| ≤ E * F → |g| ≤ F → |r| ≤ M * E → |s| ≤ M * E → |d| ≤ E →
      |χ * (W * a + g * r - τ * s) + d * (g * W - τ * P)| ≤ 5 * B

private lemma dist_err {M E F χ θ W U a d : ℝ} (hm : 1 ≤ M) (he : 0 ≤ E)
    (hf : 1 ≤ F) (hc : |χ| ≤ 1) (ht : |θ| ≤ 1) (hw : |W| ≤ M)
    (ha : |a| ≤ M * E) (hd : |d| ≤ E)
    (hu : χ = 0 ∧ d = 0 ∨ W = 0 ∧ a = 0 ∨ |U| ≤ M) :
    |χ * θ * U * a + d * U * (θ * W)| ≤ 2 * (M ^ 2 * E * F) := by
  have h0 : 0 ≤ 2 * (M ^ 2 * E * F) := by positivity
  rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hu
  · simpa only [zero_mul, add_zero, abs_zero] using h0
  · simpa only [mul_zero, add_zero, abs_zero] using h0
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ 1 * 1 * M * (M * E) + E * M * (1 * M) := by gcongr
    _ = 2 * (M ^ 2 * E * 1) := by ring
    _ ≤ _ := by gcongr

private lemma ric_err {M E F χ θ W z J g p d : ℝ} (hm : 1 ≤ M) (he : 0 ≤ E)
    (hf : 1 ≤ F) (hef : E ≤ F) (hc : |χ| ≤ 1) (ht : |θ| ≤ 1) (hw : |W| ≤ M)
    (hz : |z| ≤ M * E) (hj : |J| ≤ 2 * E * F) (hg : |g| ≤ F) (hp : |p| ≤ 2 * M * F)
    (hd : |d| ≤ E) :
    |χ * (θ * W * J + z * (g * W + θ * p)) + d * z * (θ * W)| ≤ 6 * (M ^ 2 * E * F) := by
  have hv : |g * W + θ * p| ≤ 3 * M * F := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    calc
      _ ≤ F * M + 1 * (2 * M * F) := by gcongr
      _ = _ := by ring
  have hr : |θ * W * J + z * (g * W + θ * p)| ≤ 5 * (M ^ 2 * E * F) := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    calc
      _ ≤ 1 * M * (2 * E * F) + M * E * (3 * M * F) := by gcongr
      _ ≤ M * M * (2 * E * F) + M * E * (3 * M * F) := by gcongr
      _ = _ := by ring
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ 1 * (5 * (M ^ 2 * E * F)) + F * (M * E) * (1 * M) := by
      have hd' := hd.trans hef
      gcongr
    _ = _ := by ring

private lemma hess_err {M E F χ W τ P a g r s d : ℝ} (hm : 1 ≤ M) (he : 0 ≤ E)
    (hf : 1 ≤ F) (hc : |χ| ≤ 1) (hw : |W| ≤ M) (ht : |τ| ≤ M) (hp : |P| ≤ M)
    (ha : |a| ≤ E * F) (hg : |g| ≤ F) (hr : |r| ≤ M * E) (hs : |s| ≤ M * E)
    (hd : |d| ≤ E) :
    |χ * (W * a + g * r - τ * s) + d * (g * W - τ * P)| ≤ 5 * (M ^ 2 * E * F) := by
  have hv : |g * W - τ * P| ≤ 2 * (M ^ 2 * F) := by
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul]
    calc
      _ ≤ F * M + M * M := by gcongr
      _ = 1 * (F * M) + M * M * 1 := by ring
      _ ≤ M * (F * M) + M * M * F := by gcongr
      _ = _ := by ring
  have hx : |W * a + g * r - τ * s| ≤ 3 * (M ^ 2 * E * F) := by
    refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    simp only [abs_mul]
    calc
      _ ≤ M * (E * F) + F * (M * E) + M * (M * E) := by gcongr
      _ = 1 * (M * (E * F) + F * (M * E)) + M * (M * E) * 1 := by ring
      _ ≤ M * (M * (E * F) + F * (M * E)) + M * (M * E) * F := by gcongr
      _ = _ := by ring
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ 1 * (3 * (M ^ 2 * E * F)) + E * (2 * (M ^ 2 * F)) := by gcongr
    _ = _ := by ring

/-- Pay two error units for distance, six for Ricci and five per
real Hessian before multiplying that pair by one quarter. -/
theorem native_flux_remainder : nativeFluxRemainderContract := by
  intro M E F hm he hf hef B
  exact ⟨fun _ _ _ _ _ _ => dist_err hm he hf,
    fun _ _ _ _ _ _ _ _ => ric_err hm he hf hef,
    fun _ _ _ _ _ _ _ _ _ => hess_err hm he hf⟩

end DifferentialGeometry.PDE.RicciFlow
end
