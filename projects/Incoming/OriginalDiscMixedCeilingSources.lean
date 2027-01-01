/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMixedCeiling
import OriginalDiscSignedSquareSources

/-! # Uniform transfer from reference volume -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open ComplexManifold.MixedPowerTranspose
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
variable [MeasurableSpace E] [BorelSpace E]
local notation "Sc" => C^∞⟮𝓘(ℝ, E), M; ℝ⟯
variable [T2Space M] [SecondCountableTopology M]

/-- The error is fixed before choosing the compact test. -/
def nativeDiscUniformTransferContract (B : Form E M 2) : Prop :=
  IsClosedReal11 B → (∀ x v, v ≠ 0 → 0 < B x ![v, J x v]) →
  nativeSmallLeviCutoffs B →
  ∀ (k : ℕ) (b : Module.Basis (Fin ((k + 2) * 2)) ℝ E), IsComplexOriented b →
    ∀ (H V : ℝ), 0 ≤ H →
      nativeMassCeiling b (castForm (by omega) (formWedgePow B (k + 2))) V →
    ∀ S W : Form E M 2, IsClosedReal11 S → IsClosedReal11 W →
      (∀ x v, v ≠ 0 → 0 < S x ![v, J x v]) →
      (∀ x v, v ≠ 0 → 0 < W x ![v, J x v]) →
      IsSemipositive11 (H • B - W) →
      ∀ (u : Sc) (U : ℝ), 0 ≤ U → (∀ x, u x ∈ Icc 0 U) →
      S - W = manifoldDdc J u u.contMDiff →
      ∀ f : Sc, HasCompactSupport (⇑f) →
      (∀ x v, v ≠ 0 → 0 < (manifoldDdc J f f.contMDiff + B) x ![v, J x v]) →
      let Q := differentialWedge f (manifoldDc J f f.contMDiff)
      topIntegral b (castForm (by omega) (wedge (formWedgePow S (k + 1)) Q)) ≤
        topIntegral b (castForm (by omega) (wedge (formWedgePow W (k + 1)) Q)) +
          2 * U * (((k : ℝ) + 1) * H ^ k * V)

/-- Obtain the full comparison constant without a mixed
measure bound as a separate hypothesis. -/
theorem native_disc_uniform_transfer (B : Form E M 2) : nativeDiscUniformTransferContract B := by
  intro hc hB cut k b hb H V hH hV S W hs hw hsp hwp hd u U hU hu hv f hf hp
  have hm := native_disc_mixed_ceiling B hc hB cut k b hb H V hH hV S W hs hw
    hsp hwp hd u U hU hu hv
  exact native_disc_energy_transfer B hc hB k b hb S W hs hw hsp hwp f u U _ hf hU hu hv hp hm

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_uniform_transfer))

end DifferentialGeometry.PDE.RicciFlow
end
