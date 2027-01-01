/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAffineCeiling
import OriginalDiscLogProfileSources

/-! # Logarithmic action using the two original endpoints -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.ConvexLogCutoff
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
local notation "II" => 𝓘(ℝ, E)
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Sc" => C^∞⟮𝓘(ℝ, E), M; ℝ⟯
variable [T2Space M] [SigmaCompactSpace M]

/-- With the two fixed endpoint forms the logarithmic
action uses one spatial comparison, before the time
integration and independent of the exhaustion level. -/
def nativeDiscAffineActionContract (h : SmoothRiemannianMetric II M) : Prop :=
  let B := canonicalFundamentalForm h
  let ν := riemannianVolumeMeasure II M h
  CanonicalKahlerPotential.IsKahler h → IsFiniteMeasure ν →
  ∀ (L : Sc) (C : ℝ), (∀ z : ℝ, IsCompact {x | L x ≤ z}) →
    0 ≤ C → C < 1 → IsSemipositive11 (manifoldDdc J (-L) (-L).contMDiff + C • B) →
  ∀ k : ℕ, Module.finrank ℂ E = k + 2 →
    ∀ A Z : Form E M 2, IsClosedReal11 A → IsClosedReal11 Z →
      (∀ x v, v ≠ 0 → 0 < A x ![v, J x v]) → IsSemipositive11 Z →
      ∀ H U K : ℝ, 0 ≤ H → 0 ≤ U → 0 ≤ K → IsSemipositive11 (H • B - (A + Z)) →
      let Q := differentialWedge L (manifoldDc J L L.contMDiff)
      let R : Form E M ((k + 2) * 2) := castForm (by omega)
        (wedge (formWedgePow (A + Z) (k + 1)) Q)
      let P : Form E M ((k + 2) * 2) := castForm (by omega) (formWedgePow B (k + 2))
      (∀ b : Module.Basis (Fin ((k + 2) * 2)) ℝ E, IsComplexOriented b →
        ∀ x, R x (fun i => (b i : TangentSpace II x)) ≤
          K * P x (fun i => (b i : TangentSpace II x))) →
      ∀ {D : RealTimeInterval} (S : SolutionOn (I := II) (M := M) D) (a T : ℝ),
        IsSolutionOn S → 0 ≤ T → (∀ r ∈ Icc 0 T, a + r ∈ D.regular) →
        let g := fun r => S.family.metric (a + r)
        (∀ r ∈ Icc 0 T, CanonicalKahlerPotential.IsKahler (g r) ∧
          ∃ (t : ℝ) (u : Sc), (t ∈ Ioo (0 : ℝ) 1) ∧ (∀ x, |u x| ≤ U) ∧
            canonicalFundamentalForm (g r) - ((1 - t) • A + t • Z) =
              manifoldDdc J u u.contMDiff) →
        let D₀ := 2 * ((k : ℝ) + 2) * (K + 4 * U * ((k : ℝ) + 1) * H ^ k) * ν.real univ
        slabAction S a T (fun t => normGradSqFun (S.family.metric t) L) ∧
          (∫ r, ∫ x, normGradSqFun (g r) L x ∂riemannianVolumeMeasure II M (g r)
            ∂timeMeasure T) ≤ T * D₀

/-- Work on the actual solution slab. Slice potentials
are used only in the uniform inequality, so no joint
measurability of their choice is required. -/
theorem native_disc_affine_action (h : SmoothRiemannianMetric II M) :
    nativeDiscAffineActionContract h := by
  unfold nativeDiscAffineActionContract
  intro B ν hh hν L C hk hc hc' he k hd A Z ha hz hp hs H U K hH hU hK hB Q R P hR
    D S a T hS ht hreg g hslice D₀
  apply native_disc_log_action S a T D₀ L hS ht hreg hk
  intro j r hr
  obtain ⟨hg, t, u, htime, hu, hv⟩ := hslice r hr
  obtain ⟨hw, hwp, hm, hl⟩ := native_disc_affine_ceiling B A Z ha hz hp hs H t hB htime
  exact native_disc_log_slice (g r) h hg hh hν L C hk hc hc' he k hd
    ((1 - t) • A + t • Z) hw hwp H U K u hH hU hK hm hu hv
    (fun b hb x => (hl L k b hb x).trans (hR b hb x)) ((j : ℝ) + 1)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_affine_action))

end DifferentialGeometry.PDE.RicciFlow
end
