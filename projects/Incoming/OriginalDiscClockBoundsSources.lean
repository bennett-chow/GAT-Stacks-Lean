/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockBounds
import OriginalDiscClockConcavitySources

/-! # Uniform potential bounds by a single half dilation -/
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

/-- The speed need not be bounded as the terminal time
approaches. The terminal form is allowed to be degenerate. -/
def nativeDiscAffineBoundsContract (h : SmoothRiemannianMetric II M) : Prop :=
  let J := canonicalRealTangentJ (E := E) (M := M)
  ∀ (f : ℝ → C^∞⟮II, M; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II M)
    (R : M → ℝ) (A χ : DifferentialForm II M 2) (T : ℝ),
    nativeDiscAffineClockPath h f g R A χ T →
    (∀ x, ∀ u : TangentSpace II x, let e := ![u, J x u]
      0 ≤ A x e + T * χ x e) →
    ∀ s ∈ Ioo 0 T, ∀ C : ℝ, 0 ≤ C →
    (∀ t ∈ Icc s ((T + s) / 2), ∀ x, |f t x| ≤ C) →
    ∀ t ∈ Ico s T, ∀ x, |f t x| ≤ 3 * C + 2 * (Module.finrank ℝ E : ℝ) * T

/-- One input clock with slope two and weight one half.
The missing half of the initial form is exactly half
the terminal background. -/
theorem native_disc_affine_bounds (h : SmoothRiemannianMetric II M) :
    nativeDiscAffineBoundsContract h := by
  intro f g R A χ T hp hend s hs C hC hu
  let r := (T + s) / 2
  have hr : r ∈ Ioo s T := by
    dsimp only [r]
    constructor <;> linarith only [hs.2]
  have hr' : r ∈ Ioo 0 T := ⟨hs.1.trans hr.1, hr.2⟩
  refine native_disc_clock_bounds (fun t x => f t x) T s C (Module.finrank ℝ E)
    hs.1 hs.2 hC (Nat.cast_nonneg _) hu ?_ ?_ ?_
  · intro b hb
    exact hp.2.2.2.2.1 s b hs.1 (hr.1.le.trans hb.1) hb.2
  · intro t ht x
    have htr : 0 ≤ t - r := sub_nonneg.mpr ht.1
    have he : s + 2 * (t - r) = 2 * t - T := by unfold r; ring
    have ht' : r + (t - r) < T := by rw [add_sub_cancel]; exact ht.2
    have he' : s + 2 * (t - r) < T := by rw [he]; linarith only [ht.2]
    have hc := native_disc_affine_comparison h f g R A χ T hp
      (fun _ : Unit => s) (fun _ => 1 / 2) (fun _ => 2) r (t - r) (3 * C / 2)
      htr hr'.1 ht' (fun _ => by norm_num) (fun _ => by norm_num) (by norm_num)
      (fun _ => hs.1) (fun _ => he') (by
        intro y
        rw [Fintype.sum_unique]
        linarith only [(abs_le.mp (hu s ⟨le_rfl, hr.1.le⟩ y)).2,
          (abs_le.mp (hu r ⟨hr.1.le, le_rfl⟩ y)).1]) (by
        intro y u
        dsimp only
        rw [Fintype.sum_unique]
        dsimp only [r]
        linarith only [hend y u]) x
    simpa only [Fintype.sum_unique, he, add_sub_cancel, one_div, inv_mul_cancel₀
      (by norm_num : (2 : ℝ) ≠ 0), one_mul] using hc
  · intro x
    refine ⟨_, fun t ht => (native_disc_affine_concavity h f g R A χ T hp x).2.2
      r hr' t ⟨hs.1.trans_le ht.1, ht.2⟩⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_affine_bounds))

end DifferentialGeometry.PDE.RicciFlow
end
