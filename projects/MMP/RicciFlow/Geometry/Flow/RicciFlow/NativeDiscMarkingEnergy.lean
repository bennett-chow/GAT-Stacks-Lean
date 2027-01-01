/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingAverages

/-! # Spatial energy of a disc average -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- Extract the two real directional estimates at fixed scale from the full
joint estimate with vanishing scale direction. -/
def nativeDiscMarkingEnergyContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [MeasurableSpace F]
    (law : Measure F) (y : F) (s : ℝ) (u v : F → ℝ),
    let O := {a : F × ℂ | a.2 ≠ 0 ∧ dist a.1 y + ‖a.2‖ < s}
    ContDiffOn ℝ ∞ (fun a : F × ℂ => ∫ w, u (a.1 + a.2 • w) ∂law) O →
    ContDiffOn ℝ ∞ (fun a : F × ℂ => ∫ w, v (a.1 + a.2 • w) ∂law) O →
    (∀ (x d : F) (c e : ℂ), c ≠ 0 → dist x y + ‖c‖ < s →
      let L := fun (b : ℂ) (w : F) => x + c • w + b • (d + e • w)
      let J := fderiv ℝ (fun b => ∫ w, u (L b w) ∂law) 0
      let Q := fderiv ℝ (fderiv ℝ (fun b => ∫ w, v (L b w) ∂law)) 0
      (J 1) ^ 2 + (J Complex.I) ^ 2 ≤ (Q 1 1 + Q Complex.I Complex.I) / 2) →
    ∀ r : ℝ, 0 < r → ∀ x : F, dist x y + r < s →
      let U := fun p => ∫ w, u (p + r • w) ∂law
      let V := fun p => ∫ w, v (p + r • w) ∂law
      ContDiffAt ℝ ∞ U x ∧ ContDiffAt ℝ ∞ V x ∧
        ∀ a : F, (fderiv ℝ U x a) ^ 2 + (fderiv ℝ U x (Complex.I • a)) ^ 2 ≤
          nativeDiscLevi V x a

/-- Freeze the complex scale and compare both real directions without
dropping either square or changing the real normalization of the Levi form. -/
theorem native_disc_marking_energy : nativeDiscMarkingEnergyContract := by
  intro F _ _ _ law y s u v O hu hv h r hr x hx U V
  have hO : IsOpen O := (isOpen_ne_fun continuous_snd continuous_const).inter
    (isOpen_lt ((continuous_fst.dist continuous_const).add continuous_snd.norm)
      continuous_const)
  have hp : (x, (r : ℂ)) ∈ O := by
    refine ⟨Complex.ofReal_ne_zero.mpr hr.ne', ?_⟩
    change dist x y + ‖(r : ℂ)‖ < s
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have h₀ : ContDiffAt ℝ ∞ (fun p : F => (p, (r : ℂ))) x :=
    contDiffAt_id.prodMk contDiffAt_const
  have hU : ContDiffAt ℝ ∞ U x := by
    simpa only [U, Function.comp_def, Complex.coe_smul] using
      (hu.contDiffAt (hO.mem_nhds hp)).comp x h₀
  have hV : ContDiffAt ℝ ∞ V x := by
    simpa only [V, Function.comp_def, Complex.coe_smul] using
      (hv.contDiffAt (hO.mem_nhds hp)).comp x h₀
  refine ⟨hU, hV, fun a => ?_⟩
  let L := (ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ
  let g := fun b => x + L b
  have hg : HasFDerivAt g L 0 := L.hasFDerivAt.const_add x
  have hg₀ : g 0 = x := by simp [g]
  have hU' : HasFDerivAt U (fderiv ℝ U x) (g 0) := by
    rw [hg₀]
    exact (hU.differentiableAt (by simp)).hasFDerivAt
  have hJ := (hU'.comp 0 hg).fderiv
  have hQ := (native_disc_metric V x a 0 (by
    rw [zero_smul, add_zero]
    exact hV.of_le (by simp))).2
  have he (b : ℂ) (w : F) :
      x + (r : ℂ) • w + b • (a + (0 : ℂ) • w) = x + b • a + r • w := by
    rw [zero_smul, add_zero, Complex.coe_smul, add_right_comm]
  have hest := h x a r 0 hp.1 hp.2
  dsimp only at hest hQ
  simp only [he] at hest
  rw [zero_smul, add_zero] at hQ
  change (fderiv ℝ (U ∘ g) 0 1) ^ 2 + (fderiv ℝ (U ∘ g) 0 Complex.I) ^ 2 ≤
    (fderiv ℝ (fderiv ℝ (fun b : ℂ => V (x + b • a))) 0 1 1 +
      fderiv ℝ (fderiv ℝ (fun b : ℂ => V (x + b • a))) 0 Complex.I Complex.I) / 2 at hest
  have hL : L 1 = a := one_smul ℂ a
  rw [hJ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hL, hQ,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hest
  exact hest

end DifferentialGeometry.PDE.RicciFlow
end
