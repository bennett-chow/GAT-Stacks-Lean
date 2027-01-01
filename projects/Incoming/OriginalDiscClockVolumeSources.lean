/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockVolume
import OriginalDiscClockLaplacianSources

/-! # One volume ceiling for every affine slice -/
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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- The upper bound uses the two endpoint forms on the same open.
Only the reference measure is assumed finite. -/
def nativeDiscAffineMassContract (h : SmoothRiemannianMetric II M) : Prop :=
  let B := canonicalFundamentalForm h
  let ν := riemannianVolumeMeasure II M h
  CanonicalKahlerPotential.IsKahler h → IsFiniteMeasure ν →
  ∀ (L : C^∞⟮II, M; ℝ⟯) (C : ℝ), (∀ z : ℝ, IsCompact {x | L x ≤ z}) →
    0 ≤ C → IsSemipositive11 (manifoldDdc J (-L) (-L).contMDiff + C • B) →
  ∀ k : ℕ, Module.finrank ℂ E = k + 1 →
    ∀ A Z : Form E M 2, IsClosedReal11 A → IsClosedReal11 Z →
      (∀ x v, v ≠ 0 → 0 < A x ![v, J x v]) → IsSemipositive11 Z →
      ∀ H : ℝ, 0 ≤ H → IsSemipositive11 (H • B - (A + Z)) →
      ∀ (g : SmoothRiemannianMetric II M) (u : C^∞⟮II, M; ℝ⟯) (t U : ℝ),
        let μ := riemannianVolumeMeasure II M g
        CanonicalKahlerPotential.IsKahler g → t ∈ Ioo (0 : ℝ) 1 → 0 ≤ U →
        (∀ x, |u x| ≤ U) →
        canonicalFundamentalForm g - ((1 - t) • A + t • Z) = manifoldDdc J u u.contMDiff →
          IsFiniteMeasure μ ∧ μ.real univ ≤ H ^ (k + 1) * ν.real univ

/-- Shift the potential down by its bound. The reference ceiling
and the cutoff construction are independent of the affine parameter. -/
theorem native_disc_affine_mass (h : SmoothRiemannianMetric II M) :
    nativeDiscAffineMassContract h := by
  unfold nativeDiscAffineMassContract
  intro B ν hh hν L C hk hc he k hd A Z ha hz hp hs H hH hB g u t U μ hg ht hU hu hv
  have cut := native_levi_cutoffs h hh L C hk hc he
  obtain ⟨_, _, hm, _⟩ := native_disc_affine_ceiling B A Z ha hz hp hs H t hB ht
  let w : C^∞⟮II, M; ℝ⟯ := u + ⟨fun _ => -U, contMDiff_const⟩
  have hw (x) : w x ∈ Icc (-(2 * U)) 0 := by
    change u x + -U ∈ Icc (-(2 * U)) 0
    obtain ⟨hl, hr⟩ := abs_le.mp (hu x)
    constructor <;> linarith
  have hw' : manifoldDdc J w w.contMDiff = manifoldDdc J u u.contMDiff := by
    have hd' := manifoldDdc_add J u.contMDiff (contMDiff_const (c := -U)) w.contMDiff
    rw [manifoldDdc_const, add_zero] at hd'
    exact hd'
  apply native_disc_clock_volume g h hg hh hν cut k hd H (2 * U) w hH (by positivity) hw
  rw [hw', ← hv]
  convert hm using 1
  abel

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_affine_mass))

end DifferentialGeometry.PDE.RicciFlow
end
