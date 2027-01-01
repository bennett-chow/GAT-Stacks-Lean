/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSignedSquare
import OriginalDiscLogActionSources

/-! # Energy transfer on the original positive open set -/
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

/-- Transfer the energy of any compact test on the original
open set. The potential is bounded after its constant shift. -/
def nativeDiscEnergyTransferContract (B : Form E M 2) : Prop :=
  IsClosedReal11 B → (∀ x v, v ≠ 0 → 0 < B x ![v, J x v]) →
  ∀ (k : ℕ) (b : Module.Basis (Fin ((k + 2) * 2)) ℝ E), IsComplexOriented b →
    ∀ S W : Form E M 2, IsClosedReal11 S → IsClosedReal11 W →
      (∀ x v, v ≠ 0 → 0 < S x ![v, J x v]) →
      (∀ x v, v ≠ 0 → 0 < W x ![v, J x v]) →
      ∀ (f u : Sc) (U K : ℝ), HasCompactSupport (⇑f) →
      0 ≤ U → (∀ x, u x ∈ Icc 0 U) → S - W = manifoldDdc J u u.contMDiff →
      (∀ x v, v ≠ 0 → 0 < (manifoldDdc J f f.contMDiff + B) x ![v, J x v]) →
      nativeMassCeiling b (castForm (by omega)
        (wedge B (wedge B (mixedPowerSum S W k)))) K →
      let Q := differentialWedge f (manifoldDc J f f.contMDiff)
      topIntegral b (castForm (by omega) (wedge (formWedgePow S (k + 1)) Q)) ≤
        topIntegral b (castForm (by omega) (wedge (formWedgePow W (k + 1)) Q)) + 2 * U * K

open private energy_isTest from RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence
open private cast_assoc from RicciFlow.Analysis.Complex.LocalPotentialVolumeConvergence

/-- At zero perturbation the energy difference is precisely
the negative weighted square. Split the compact integrals
only after verifying support of the common energy test. -/
theorem native_disc_energy_transfer (B : Form E M 2) : nativeDiscEnergyTransferContract B := by
  intro hc hB k b hb S W hs hw hsp hwp f u U K hf hU hu hv hp hK Q
  let d : 2 * (k + 1) + 2 = (k + 2) * 2 := by omega
  let P := mixedPowerSum S W k
  have ht := NativeMixedPositivity.isStronglyPositive_mixedPowerSum S W hs.2 hw.2 hsp hwp k
  have hclosed := (mixedPowerSum_closed_invariant S W hs hw k).1
  have hbound := native_disc_signed_square B hc hB k b hb P hclosed ht f u U K hf hU hu hp hK
  have htest : IsTestForm Q := energy_isTest f hf
  have he := CutoffEnergyDdc.topIntegral_energy_pow_sub d b S W B hs hw 0 u f
    (by rw [zero_smul, zero_add]; exact hv) htest
  rw [zero_mul, zero_sub, cast_assoc] at he
  have hsub : topIntegral b (castForm d
      (wedge (formWedgePow S (k + 1) - formWedgePow W (k + 1)) Q)) ≤ 2 * U * K :=
    he.trans_le hbound
  obtain ⟨A, ha, hQ⟩ := htest
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  have h₁ := vanishesOff_castForm d
    (PositivityStokes.vanishesOff_wedge_right (formWedgePow S (k + 1)) hQ)
  have h₂ := vanishesOff_castForm d
    (PositivityStokes.vanishesOff_wedge_right (formWedgePow W (k + 1)) hQ)
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (formWedgePow W (k + 1)),
    add_wedge, castForm_add, smul_wedge, castForm_smul,
    topIntegral_add b _ _ ha ha h₁ (h₂.smul (-1)), topIntegral_smul,
    neg_one_mul, ← sub_eq_add_neg] at hsub
  exact sub_le_iff_le_add'.mp hsub

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_energy_transfer))

end DifferentialGeometry.PDE.RicciFlow
end
