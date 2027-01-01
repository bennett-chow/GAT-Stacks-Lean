/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeJointFlux
import OriginalRicciTransferSources

/-! # Signed combination of the four compact transfers -/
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

/-- Multiply the Ricci identity by minus the ratio of the two lags and
add the quarter sum of the Hessian identities before any cutoff limit. -/
def nativeJointTransferContract (g : Met) : Prop :=
  let μ := riemannianVolumeMeasure II M g
  ∀ (ρ : Sc) (k : Lp ℝ 2 μ), (∀ x, 0 < ρ x) → ⇑ρ =ᵐ[μ] k →
  let ν := nativeRowMeasure μ k
  ∀ (u : Sc) (q w : ℝ), 0 < q →
    let m : ℝ := Module.finrank ℝ E
    let V := gradG g u
    let H := nativeQuarterTurn V
    let T := nativeScaledAction V (Real.sqrt q)
    let D := nativeScaledFlux g ρ V (Real.sqrt q)
    let X := fun x => (u x - w) / Real.sqrt q
    let r := fun x => Real.sqrt q * nativeRowDiv g ρ V x + X x / 2
    (∀ x, normGradSqFun g u x ≤ 1) →
    ∃ z : Sc, (∀ x, z x ^ 2 ≤ 2 * (q * (m * frobeniusSqGradVector g V x) + r x ^ 2)) ∧
    ∀ (Y : Sc) (d : ℝ), ∃ U : Sc, (∀ x, U x = Y x / Real.sqrt q - X x - d) ∧
    ∀ (χ θ τ W P R : Sc) (Q Z : M → ℝ) (b : ℝ), HasCompactSupport χ →
      let F := fun x => nativeDistanceFlux g ρ V q χ θ W Y U x -
        b * nativeRicciFlux g ρ V q χ θ W z x +
        (nativeHessianFlux g ρ V q χ τ W P Q x + nativeHessianFlux g ρ H q χ τ W R Z x) / 4
      (∀ x, D (fun y => θ y * W y) x = T θ x * W x + θ x * D W x) ∧
      Integrable F ν ∧ (∫ x, F x ∂ν) = 0

private lemma four_transfers {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (a b c d : Ω → ℝ) (r : ℝ)
    (ha : Integrable a ν ∧ (∫ x, a x ∂ν) = 0)
    (hb : Integrable b ν ∧ (∫ x, b x ∂ν) = 0)
    (hc : Integrable c ν ∧ (∫ x, c x ∂ν) = 0)
    (hd : Integrable d ν ∧ (∫ x, d x ∂ν) = 0) :
    let f := fun x => a x - r * b x + (c x + d x) / 4
    Integrable f ν ∧ (∫ x, f x ∂ν) = 0 := by
  intro f
  have h₁ : Integrable (fun x => a x - r * b x) ν := ha.1.sub (hb.1.const_mul r)
  have h₂ : Integrable (fun x => (c x + d x) / 4) ν := (hc.1.add hd.1).div_const 4
  refine ⟨h₁.add h₂, ?_⟩
  unfold f
  rw [integral_add h₁ h₂, integral_sub ha.1 (hb.1.const_mul r), integral_const_mul,
    integral_div, integral_add hc.1 hd.1, ha.2, hb.2, hc.2, hd.2]
  ring

/-- All four expressions are integrable and vanish in mean on this
one compact cutoff. Neither real Hessian is integrated globally. -/
theorem native_joint_transfer (g : Met) : nativeJointTransferContract g := by
  unfold nativeJointTransferContract
  intro μ ρ k hp he ν u q w hq m V H T D X r hu
  obtain ⟨z, _, hz, hric⟩ := native_compact_ricci g ρ k hp he u q w hq hu
  refine ⟨z, hz, ?_⟩
  intro Y d
  obtain ⟨U, hU, hF⟩ := native_joint_flux g ρ k hp he u Y q w d hq
  refine ⟨U, hU, ?_⟩
  intro χ θ τ W P R Q Z b hc F
  let ψ : Sc := ⟨fun x => θ x * W x, θ.contMDiff.mul W.contMDiff⟩
  exact ⟨(hF χ θ W hc).1, four_transfers ν
    (nativeDistanceFlux g ρ V q χ θ W Y U)
    (nativeRicciFlux g ρ V q χ θ W z)
    (nativeHessianFlux g ρ V q χ τ W P Q)
    (nativeHessianFlux g ρ H q χ τ W R Z) b
    (hF χ θ W hc).2 (hric χ ψ hc)
    (native_hessian_transfer g ρ k hp he V q hq χ τ W P Q hc)
    (native_hessian_transfer g ρ k hp he H q hq χ τ W R Z hc)⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_joint_transfer))

end DifferentialGeometry.PDE.RicciFlow
end
