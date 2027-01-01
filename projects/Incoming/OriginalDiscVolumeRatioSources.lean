/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscVolumeRatio
import OriginalDiscIntrinsicLeviSources

/-! # Adapted coefficient and speed in the same chart -/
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
open DifferentialGeometry.Integral.Measure

/-- Use the original adapted factor in the physical speed.
The same tangent lift realizes both forms and all times. -/
def nativeDiscDensitySliceContract (h : SmoothRiemannianMetric II M) : Prop :=
  ∀ (ψ : OpenPartialHomeomorph M E) (x : E) (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric II M) (v : ℝ → M → ℝ) (I : Set ℝ)
    {ι : Type*} [Fintype ι] (r : ι → ℝ) (a : ι → ℝ) (W C : ℝ),
    ψ.MDifferentiable II II → x ∈ ψ.target →
    (∀ i, 0 < r i) → 0 < W → 0 < C →
    let p := ψ.symm x
    let d := mfderiv II II ψ.symm x
    let H := Matrix.of (fun i j => h.inner p (d (e i)) (d (e j)))
    let G := fun t => Matrix.of (fun i j => (g t).inner p (d (e i)) (d (e j)))
    let R := C * Real.sqrt H.det * (W * ∏ i, r i ^ (a i))
    (∀ t ∈ I, v t p = 2 * Real.log (riemannianVolumeDensity h (g t) p /
      (W * ∏ i, r i ^ (a i)))) →
    0 < R ∧ R / (C * Real.sqrt H.det) = W * ∏ i, r i ^ (a i) ∧
    (∀ t ∈ I, v t p = 2 * Real.log (C * Real.sqrt (G t).det / R)) ∧
    ∃ z : TangentSpace II p → E, ∀ u, d (z u) = u ∧
      h.inner p (d (z u)) (d (z u)) = h.inner p u u ∧
      ∀ t, (g t).inner p (d (z u)) (d (z u)) = (g t).inner p u u

/-- The lift depends only on the inverse chart derivative.
The fixed basis and volume normalization cancel before
the logarithm is taken at any observation time. -/
theorem native_disc_density_slice (h : SmoothRiemannianMetric II M) :
    nativeDiscDensitySliceContract h := by
  intro ψ x e g v I ι _ r a W C hψ hx hr hW hC p d H G R hv
  have hi : Function.Injective d := by
    intro u w he
    have h₀ := congrArg (mfderiv II II ψ p) he
    change ((mfderiv II II ψ (ψ.symm x)).comp (mfderiv II II ψ.symm x)) u =
      ((mfderiv II II ψ (ψ.symm x)).comp (mfderiv II II ψ.symm x)) w at h₀
    rw [hψ.comp_symm_deriv hx] at h₀
    exact h₀
  obtain ⟨hs, hh, _, _⟩ := native_disc_volume_ratio h h p d e hi
  have hrp : 0 < ∏ i, r i ^ (a i) :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hr i) _
  have hD : 0 < C * Real.sqrt H.det := mul_pos hC (Real.sqrt_pos.mpr hh)
  refine ⟨mul_pos hD (mul_pos hW hrp), mul_div_cancel_left₀ _ hD.ne', ?_, ?_⟩
  · intro t ht
    have hg := (native_disc_volume_ratio h (g t) p d e hi).2.2.2
    rw [hv t ht, hg]
    unfold R
    rw [mul_assoc C, mul_div_mul_left _ _ hC.ne', div_div]
    rfl
  choose z hz using hs
  exact ⟨z, fun u => ⟨hz u, congrArg (fun w => h.inner p w w) (hz u),
    fun t => congrArg (fun w => (g t).inner p w w) (hz u)⟩⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_density_slice))

end DifferentialGeometry.PDE.RicciFlow
end
