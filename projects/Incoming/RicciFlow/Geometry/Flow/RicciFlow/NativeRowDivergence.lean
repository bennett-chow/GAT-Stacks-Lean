/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLateSmoothing
import RicciFlow.Analysis.Sobolev.VectorH1Divergence

/-! # Divergence of a unit field in a smooth heat row -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem
local notation "Met" => SmoothRiemannianMetric II M
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)

open ComplexManifold

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The physical divergence of ρV divided by the same positive density. -/
def nativeRowDiv (g : Met) (ρ : Sc) (V : Vec) : M → ℝ :=
  rowAdjointDivergence g ρ (smoothSmul ρ ρ.contMDiff V)

/-- The actual gradient square in the sampled hypothesis suffices for
the divergence bound. The drift uses the logarithm of this same row. -/
def nativeRowDivergenceContract (g : Met) : Prop :=
  ∀ (ρ : Sc) (V : Vec), (∀ x, 0 < ρ x) →
    let d := nativeRowDiv g ρ V
    let A := frobeniusSqGradVector g V
    let F := normGradSqFun g (fun x => Real.log (ρ x))
    let m := (Module.finrank ℝ E : ℝ)
    (∀ x, g.inner x (V x) (V x) ≤ 1) →
    (∀ x, ambientGradientSquare g V x = A x) ∧
    ContMDiff II 𝓘(ℝ, ℝ) ∞ d ∧
    (∀ x, d x = divergenceG g V x + mvfderiv II (fun y => Real.log (ρ y)) x (V x)) ∧
    (∀ x, (divergenceG g V x) ^ 2 ≤ m * A x ∧ d x ^ 2 ≤ 2 * (m * A x + F x)) ∧
    ∀ ν : Measure M, Integrable A ν → Integrable F ν → Integrable (fun x => d x ^ 2) ν

open private physical_entries frame_mass from RicciFlow.Geometry.Flow.RicciFlow.NativeFluxBounds
open private density_action from RicciFlow.Geometry.Flow.RicciFlow.NativeWeightedFlux

omit [T2Space M] [SigmaCompactSpace M] in
private lemma physical_gradient (g : Met) (V : Vec) (x : M) :
    ambientGradientSquare g V x = frobeniusSqGradVector g V x := by
  let A := (LeviCivita g V x).toLinearMap
  refine (physical_entries g x A).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [← frame_mass g x (A (smoothOrthoFrameBasis g x i)), smoothOrthoFrameBasis_apply]
  rfl

omit [SigmaCompactSpace M] in
/-- The density drift is a directional derivative of the logarithm.
Estimate its square by Fisher energy before integrating the divergence. -/
theorem native_row_divergence (g : Met) : nativeRowDivergenceContract g := by
  intro ρ V hp d A F m hV
  let W := smoothSmul ρ ρ.contMDiff V
  have hs : ContMDiff II 𝓘(ℝ, ℝ) ∞ d :=
    (ρ.contMDiff.inv₀ fun x => (hp x).ne').mul (divergence_g_contMDiff g W)
  let L := fun y => Real.log (ρ y)
  have he (x : M) : d x = divergenceG g V x + mvfderiv II L x (V x) := by
    have h := divergence_g_smoothSmul g ρ ρ.contMDiff V x
    rw [density_action g ρ hp V, ← mul_add] at h
    change (ρ x)⁻¹ * divergenceG g (smoothSmul ρ ρ.contMDiff V) x = _
    rw [h, inv_mul_cancel_left₀ (hp x).ne', inner_gradFun_right, mvfderiv_real_eq_mfderiv]
    rfl
  have hb (x : M) : (divergenceG g V x) ^ 2 ≤ m * A x ∧
      d x ^ 2 ≤ 2 * (m * A x + F x) := by
    have ha : (divergenceG g V x) ^ 2 ≤ m * A x := by
      unfold A
      rw [← physical_gradient]
      exact divergence_sq_le_covariant_energy g V x
    have hf : mvfderiv II L x (V x) ^ 2 ≤ F x := by
      rw [mvfderiv_real_eq_mfderiv, ← inner_gradFun_right g L]
      exact (g.metric_inner_cauchy_schwarz_sq x _ _).trans
        (mul_le_of_le_one_left (normGradSqFun_nonneg g L x) (hV x))
    refine ⟨ha, ?_⟩
    rw [he]
    linarith only [ha, hf, sq_nonneg (divergenceG g V x - mvfderiv II L x (V x))]
  refine ⟨physical_gradient g V, hs, he, hb, ?_⟩
  intro ν ha hf
  refine (((ha.const_mul m).add hf).const_mul 2).mono'
    (hs.continuous.pow 2).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => (Real.norm_of_nonneg (sq_nonneg (d x))).trans_le (hb x).2

end DifferentialGeometry.PDE.RicciFlow
end
