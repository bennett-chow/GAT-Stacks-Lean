/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRicciTransfer
import OriginalCompactFluxSources

/-! # Compact Ricci transfer on the physical probability row -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open Tensor0SBundle

local notation "Met" => SmoothRiemannianMetric II M

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- One drift works for all smooth weights and compact cutoffs. The
curvature term has the physical lag factor and the cutoff error uses z. -/
def nativeCompactRicciContract (g : Met) : Prop :=
  let μ := riemannianVolumeMeasure II M g
  ∀ (ρ : Sc) (k : Lp ℝ 2 μ), (∀ x, 0 < ρ x) → ⇑ρ =ᵐ[μ] k →
  let ν := nativeRowMeasure μ k
  ∀ (u : Sc) (q w : ℝ), 0 < q →
    let m : ℝ := Module.finrank ℝ E
    let V := gradG g u
    let L := fun x => Real.log (ρ x)
    let T := nativeScaledAction V (Real.sqrt q)
    let X := fun x => (u x - w) / Real.sqrt q
    let r := fun x => Real.sqrt q * nativeRowDiv g ρ V x + X x / 2
    let A := frobeniusSqGradVector g V
    let C := fun x => mvfderiv II L x (LeviCivita g V x (V x))
    let S := nativeSolitonDefect g ρ q
    (∀ x, normGradSqFun g u x ≤ 1) →
    ∃ z : Sc, (∀ x, z x = -(T L x) - X x / 2) ∧
      (∀ x, z x ^ 2 ≤ 2 * (q * (m * A x) + r x ^ 2)) ∧
      ∀ (χ ψ : Sc), HasCompactSupport χ →
        let D := nativeScaledFlux g ρ V (Real.sqrt q)
        let F := fun x =>
          χ x * (q * ψ x * (S x (V x) (V x) - ricciBilinear g x (V x) (V x) - C x) +
            z x * D ψ x) + T χ x * z x * ψ x
        Integrable F ν ∧ (∫ x, F x ∂ν) = 0

/-- Pair the same drift against each test. The pointwise derivative
identity is used on the compact expression before any limit. -/
theorem native_compact_ricci (g : Met) : nativeCompactRicciContract g := by
  unfold nativeCompactRicciContract
  intro μ ρ k hp he ν u q w hq m V L T X r A C S hu
  obtain ⟨z, hz, hb, hd⟩ := native_ricci_transfer g ρ u q w hp hq hu
  refine ⟨z, hz, hb, ?_⟩
  intro χ ψ hc D F
  let f := fun x => χ x * (T z x * ψ x + z x * D ψ x) + T χ x * z x * ψ x
  have hf : Integrable f ν ∧ (∫ x, f x ∂ν) = 0 :=
    native_compact_flux g ρ k hp he V (Real.sqrt q) χ z ψ hc
  have hid : F = f := by
    funext x
    have hx : T z x = q * (S x (V x) (V x) - ricciBilinear g x (V x) (V x) - C x) := hd x
    unfold F f
    rw [hx]
    ring
  rw [hid]
  exact hf

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_compact_ricci))

end DifferentialGeometry.PDE.RicciFlow
end
