/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompactFlux
import OriginalScoreWindowSources

/-! # Two compact transfers of the directional Hessian -/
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

/-- Use W for a lifted plane profile, P and Q for its first and second
model divergence. Derivatives fall on W and P, never on their errors. -/
def nativeHessianTransferContract (g : Met) : Prop :=
  let μ := riemannianVolumeMeasure II M g
  ∀ (ρ : Sc) (k : Lp ℝ 2 μ), (∀ x, 0 < ρ x) → ⇑ρ =ᵐ[μ] k →
    let ν := nativeRowMeasure μ k
    ∀ (V : Vec) (q : ℝ), 0 < q →
    ∀ (χ τ W P : Sc) (Q : M → ℝ), HasCompactSupport χ →
      let T := nativeScaledAction V (Real.sqrt q)
      let D := nativeScaledFlux g ρ V (Real.sqrt q)
      let A := fun x => mvfderiv II τ x (LeviCivita g V x (V x))
      let F := fun x =>
        χ x * (q * W x * hessFun g τ x (V x) (V x) - τ x * Q x +
          q * W x * A x + T τ x * (D W x - P x) - τ x * (D P x - Q x)) +
          T χ x * (T τ x * W x - τ x * P x)
      Integrable F ν ∧ (∫ x, F x ∂ν) = 0

omit [SigmaCompactSpace M] in
private lemma scaled_direction_twice (g : Met) (V : Vec) (τ : Sc) (q : ℝ) (hq : 0 < q) :
    let T := nativeScaledAction V (Real.sqrt q)
    ∃ a : Sc, ⇑a = T τ ∧ ∀ x, T a x = q * (hessFun g τ x (V x) (V x) +
      mvfderiv II τ x (LeviCivita g V x (V x))) := by
  intro T
  let p := fun x => g.inner x (V x) (gradG g τ x)
  have hp : ContMDiff II 𝓘(ℝ, ℝ) ∞ p := contMDiff_g_inner_of_smooth_sections g V (gradG g τ)
  let a : Sc := ⟨fun x => Real.sqrt q * p x, contMDiff_const.mul hp⟩
  refine ⟨a, ?_, ?_⟩
  · funext x
    change Real.sqrt q * g.inner x (V x) (gradFun g τ x) = Real.sqrt q * mvfderiv II τ x (V x)
    rw [inner_gradFun_right]
    rfl
  intro x
  have hm := (LeviCivita_isMetricCompatible g).mvfderiv_inner (V x)
    (V.contMDiff.mdifferentiable (by simp) x)
    ((gradG g τ).contMDiff.mdifferentiable (by simp) x)
  rw [g.symm x (V x)] at hm
  change Real.sqrt q * mvfderiv II (fun y => Real.sqrt q * p y) x (V x) = _
  rw [mvfderiv_const_mul II _ (hp.mdifferentiable (by simp) x)]
  change Real.sqrt q * (Real.sqrt q * mvfderiv II p x (V x)) = _
  rw [← mul_assoc, Real.mul_self_sqrt hq.le, hessFun_eq_cov_grad g τ.contMDiff,
    mvfderiv_real_eq_mfderiv II (⇑τ), ← inner_gradFun_right, add_comm]
  exact congrArg (q * ·) hm

/-- Subtract the compact identity for τ and P from that for Tτ and W.
Only one derivative ever lands on the spatial cutoff. -/
theorem native_hessian_transfer (g : Met) : nativeHessianTransferContract g := by
  unfold nativeHessianTransferContract
  intro μ ρ k hp he ν V q hq χ τ W P Q hc T D A F
  obtain ⟨a, ha, hd⟩ := scaled_direction_twice g V τ q hq
  let f := fun x => χ x * (T a x * W x + a x * D W x) + T χ x * a x * W x
  let b := fun x => χ x * (T τ x * P x + τ x * D P x) + T χ x * τ x * P x
  have hf : Integrable f ν ∧ (∫ x, f x ∂ν) = 0 :=
    native_compact_flux g ρ k hp he V (Real.sqrt q) χ a W hc
  have hb : Integrable b ν ∧ (∫ x, b x ∂ν) = 0 :=
    native_compact_flux g ρ k hp he V (Real.sqrt q) χ τ P hc
  have hF : F = fun x => f x - b x := by
    funext x
    have h : T a x = q * (hessFun g τ x (V x) (V x) + A x) := hd x
    have hh : a x = T τ x := congrFun ha x
    unfold F f b
    rw [h, hh]
    ring
  rw [hF, integral_sub hf.1 hb.1, hf.2, hb.2, sub_zero]
  exact ⟨hf.1.sub hb.1, rfl⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_hessian_transfer))

end DifferentialGeometry.PDE.RicciFlow
end
