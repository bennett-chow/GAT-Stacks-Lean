/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCoverForms
import OriginalDiscProductLeviSources

/-! # Uniform physical action from the chart data -/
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

/-- Uniform physical action from a finite adapted cover.
The two global comparison constants are conclusions of
the chart step. No energy or Levi bound is assumed. -/
def nativeDiscCoverActionContract (h : SmoothRiemannianMetric II M) : Prop :=
  let ν := riemannianVolumeMeasure II M h
  CanonicalKahlerPotential.IsKahler h → IsFiniteMeasure ν →
  ∀ L : Sc, (∀ z : ℝ, IsCompact {x | L x ≤ z}) →
  ∀ k : ℕ, Module.finrank ℂ E = k + 2 →
    ∀ A Z : Form E M 2, IsClosedReal11 A → IsClosedReal11 Z →
      (∀ x v, v ≠ 0 → 0 < A x ![v, J x v]) → IsSemipositive11 Z →
      ∀ U : ℝ, 0 ≤ U →
      ∀ {ι : Type*} [Fintype ι] (V : ι → Set M), (∀ p, ∃ i, p ∈ V i) →
        (∀ i, nativeDiscAdaptedPatch L h (A + Z) k (V i)) →
      ∃ D₀ : ℝ, And (0 ≤ D₀) (∀ {D : RealTimeInterval}
        (S : SolutionOn (I := II) (M := M) D) (a T : ℝ),
        IsSolutionOn S → 0 ≤ T → (∀ r ∈ Icc 0 T, a + r ∈ D.regular) →
        let g := fun r => S.family.metric (a + r)
        (∀ r ∈ Icc 0 T, CanonicalKahlerPotential.IsKahler (g r) ∧
          ∃ (t : ℝ) (u : Sc), (t ∈ Ioo (0 : ℝ) 1) ∧ (∀ x, |u x| ≤ U) ∧
            canonicalFundamentalForm (g r) - ((1 - t) • A + t • Z) =
              manifoldDdc J u u.contMDiff) →
        slabAction S a T (fun t => normGradSqFun (S.family.metric t) L) ∧
          (∫ r, ∫ x, normGradSqFun (g r) L x ∂riemannianVolumeMeasure II M (g r)
            ∂timeMeasure T) ≤ T * D₀)

open private closed_add from RicciFlow.Analysis.Complex.LocalPotentialVolumeConvergence

/-- All cover estimates, including the Levi comparison, are
chosen before the solution, duration and individual slices. -/
theorem native_disc_cover_action (h : SmoothRiemannianMetric II M) :
    nativeDiscCoverActionContract h := by
  unfold nativeDiscCoverActionContract
  intro ν hh hν L hk k hd A Z ha hz hp hs U hU ι _ V hc hv
  obtain ⟨C, H, hC, hH, he, hm⟩ := native_disc_cover_forms L h (A + Z) k hd hh
    (closed_add _ _ ha hz) V hc hv
    (fun i => native_disc_patch_levi L h (A + Z) k (V i) hd hh (hv i))
  obtain ⟨K, hK, bound⟩ := native_disc_divisor_action h hh hν L C hk hC he k hd A Z ha hz hp hs
    H U hH hU hm V hc hv
  refine ⟨2 * ((k : ℝ) + 2) * (K + 4 * (1 + C) ^ 2 * U * ((k : ℝ) + 1) * H ^ k) *
    ν.real univ, ?_, @bound⟩
  have hvol : 0 ≤ ν.real univ := measureReal_nonneg
  positivity

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_cover_action))

end DifferentialGeometry.PDE.RicciFlow
end
