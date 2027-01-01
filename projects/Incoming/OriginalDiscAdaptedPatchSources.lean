/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAdaptedPatch
import OriginalDiscFrameEnergySources

/-! # Physical logarithmic action from a finite divisor cover -/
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

/-- One upper constant works for all admitted time windows
using a fixed finite adapted cover on the original carrier. -/
def nativeDiscAtlasActionContract (h : SmoothRiemannianMetric II M) : Prop :=
  let B := canonicalFundamentalForm h
  let ν := riemannianVolumeMeasure II M h
  CanonicalKahlerPotential.IsKahler h → IsFiniteMeasure ν →
  ∀ (L : Sc) (C : ℝ), (∀ z : ℝ, IsCompact {x | L x ≤ z}) →
    0 ≤ C → C < 1 → IsSemipositive11 (manifoldDdc J (-L) (-L).contMDiff + C • B) →
  ∀ k : ℕ, Module.finrank ℂ E = k + 2 →
    ∀ A Z : Form E M 2, IsClosedReal11 A → IsClosedReal11 Z →
      (∀ x v, v ≠ 0 → 0 < A x ![v, J x v]) → IsSemipositive11 Z →
      ∀ H U : ℝ, 0 ≤ H → 0 ≤ U → IsSemipositive11 (H • B - (A + Z)) →
      ∀ {ι : Type*} [Fintype ι] (V : ι → Set M), (∀ p, ∃ i, p ∈ V i) →
        (∀ i, nativeDiscAdaptedPatch L h (A + Z) k (V i)) →
      ∃ K : ℝ, And (0 < K) (∀ {D : RealTimeInterval}
        (S : SolutionOn (I := II) (M := M) D) (a T : ℝ),
        IsSolutionOn S → 0 ≤ T → (∀ r ∈ Icc 0 T, a + r ∈ D.regular) →
        let g := fun r => S.family.metric (a + r)
        (∀ r ∈ Icc 0 T, CanonicalKahlerPotential.IsKahler (g r) ∧
          ∃ (t : ℝ) (u : Sc), (t ∈ Ioo (0 : ℝ) 1) ∧ (∀ x, |u x| ≤ U) ∧
            canonicalFundamentalForm (g r) - ((1 - t) • A + t • Z) =
              manifoldDdc J u u.contMDiff) →
        let D₀ := 2 * ((k : ℝ) + 2) * (K + 4 * U * ((k : ℝ) + 1) * H ^ k) * ν.real univ
        slabAction S a T (fun t => normGradSqFun (S.family.metric t) L) ∧
          (∫ r, ∫ x, normGradSqFun (g r) L x ∂riemannianVolumeMeasure II M (g r)
            ∂timeMeasure T) ≤ T * D₀)

open private closed_add from RicciFlow.Analysis.Complex.LocalPotentialVolumeConvergence
open private eval_nonneg weak_positive from RicciFlow.Geometry.Flow.RicciFlow.NativeOpenMass
open private hermitian_reference from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass

/-- The pointwise constant is fixed before selecting a slab. In particular it
does not depend on a measurable selection of charts or slice potentials. -/
theorem native_disc_atlas_action (h : SmoothRiemannianMetric II M) :
    nativeDiscAtlasActionContract h := by
  unfold nativeDiscAtlasActionContract
  intro B ν hh hν L C hk hc hc' he k hd A Z ha hz hap hzs H U hH hU hm ι _ V hcov hv
  choose K hK hbound using fun i =>
    native_disc_adapted_patch L h (A + Z) k (V i) hh (closed_add _ _ ha hz) (hv i)
  have hs : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ => (hK i).le
  have hbc : IsClosedReal11 B := ⟨hh.2, (hermitian_reference h hh.1).1⟩
  have hbp (x v) (h₀ : v ≠ 0) : 0 < B x ![v, J x v] := by
    rw [show B = canonicalFundamentalForm h from rfl, canonicalFundamentalForm_apply h hh.1, hh.1]
    exact h.pos x v h₀
  refine ⟨1 + ∑ i, K i, by positivity, ?_⟩
  apply native_disc_affine_action h hh hν L C hk hc hc' he k hd A Z ha hz hap hzs
    H U (1 + ∑ i, K i) hH hU (by positivity) hm
  intro b hb p
  obtain ⟨i, hi⟩ := hcov p
  apply (hbound i b hb p hi).trans
  apply mul_le_mul_of_nonneg_right
  · exact (Finset.single_le_sum (f := K) (fun j _ => (hK j).le)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left one_pos.le)
  rw [formWedgePow, castForm_castForm]
  exact eval_nonneg _ b hb (weak_positive B hbc hbp)
    (PositiveCone.isStronglyPositive_formWedgePow B hbc.2 hbp (k + 1)) p

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_atlas_action))

end DifferentialGeometry.PDE.RicciFlow
end
