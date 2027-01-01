/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDualContraction

/-! # Center a scalar path at its original source expectation -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

local notation "Met" => SmoothRiemannianMetric I M
local notation "Vec" => Cₛ^∞⟮I; E, (fun p : M => TangentSpace I p)⟯

/-- Subtract a single scalar constant, fixed at the source, and keep
the same heat equation and gradient at every proper later time. -/
def nativeCenteredHeatPathContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∀ a s T : ℝ, a ≤ s → s < T → ∀ (ν : ℝ → Measure M) P, nativeFixedPoleHeat a T ν P →
  ∀ (f : M →ᵇ ℝ) u, nativeInteriorHeat S s T u →
    (∀ t ∈ Ioo s T, ∀ x, u t x = P s t f x ∧ |u t x| ≤ ‖f‖) →
    let m := ∫ x, f x ∂ν s
    ∃ v, nativeInteriorHeat S s T v ∧
      ∀ t ∈ Ioo s T, (∫ x, v t x ∂ν t) = 0 ∧
        ∀ x, v t x = P s t f x - m ∧ |v t x| ≤ 2 * ‖f‖ ∧
          gradFun (S.family.metric t) (v t) x = gradFun (S.family.metric t) (u t) x

open private grad_shift constField from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier

omit [T2Space M] [SigmaCompactSpace M] in
/-- The same constant works at every later time by coherence at the
fixed source clock. Its subtraction preserves all spatial gradients. -/
theorem native_centered_heat_path {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeCenteredHeatPathContract S := by
  intro a s T ha hs ν P hp f u hu he m
  have : IsProbabilityMeasure (ν s) := hp.1 s ⟨ha, hs⟩
  have hm : |m| ≤ ‖f‖ := by
    have h := norm_integral_le_of_norm_le (f := ⇑f) (integrable_const (μ := ν s) ‖f‖)
      (ae_of_all _ f.norm_coe_le_norm)
    simpa only [m, Real.norm_eq_abs, integral_const, probReal_univ, one_smul] using h
  let v := fun t => u t + constField (-m)
  refine ⟨v, ⟨hu.1.add contMDiffOn_const, ?_⟩, ?_⟩
  · intro t ht x
    unfold v
    rw [Δ_g_add, show ΔG (S.family.metric t) (constField (-m)) x = 0 from Δ_g_const _ _ _,
      add_zero]
    exact (hu.2 t ht x).add_const (-m)
  intro t ht
  have : IsProbabilityMeasure (ν t) := hp.1 t ⟨ha.trans ht.1.le, ht.2⟩
  have hv (x) : v t x = P s t f x - m := congrArg (· - m) (he t ht x).1
  refine ⟨?_, fun x => ⟨hv x, ?_, grad_shift _ (u t) (-m) x⟩⟩
  · rw [show ⇑(v t) = fun x => P s t f x - m from funext hv,
      integral_sub ((P s t f).integrable (ν t)) (integrable_const _),
      hp.2 s ⟨ha, hs⟩ t ht f, integral_const, probReal_univ, one_smul]
    exact sub_self _
  · change |u t x - m| ≤ _
    exact (abs_sub _ _).trans ((add_le_add (he t ht x).2 hm).trans_eq (two_mul _).symm)

end DifferentialGeometry.PDE.RicciFlow
end
