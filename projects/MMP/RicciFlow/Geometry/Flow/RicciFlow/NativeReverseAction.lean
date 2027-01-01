/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSmoothRowTesting

/-! # The actual reverse gradient on a proper interval -/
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

/-- The action of the physical zero-trace gradient of the same path.
The time integral uses positive elapsed time, beginning at c. -/
def nativeReverseGradientBound {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {c T : ℝ} (hT : 0 < T) (F : NativeSlabEvolution (c := c) S hT)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c))) (A : ℝ) : Prop :=
  let pt := projIcc 0 T hT.le
  let q := S.family.metric c
  ∃ G : ℝ → ℝ, Integrable G (timeMeasure T) ∧ (∀ r, 0 ≤ G r) ∧
    2 * (∫ r, G r ∂timeMeasure T) ≤ A ∧
    ∀ᵐ r ∂timeMeasure T,
      let g := S.family.metric (c - pt r)
      let μ := riemannianVolumeMeasure I M g
      let e := F.metricBound (c - pt r)
        ⟨sub_le_sub_left (pt r).property.2 c, sub_le_self c (pt r).property.1⟩
      let v := scalarH1MetricEquiv q g e (F.scalarH1 f r)
      let Z := scalarGlobalGradient g v
      (scalarH1ToL2 g v =ᵐ[μ] F.scalarL2 f (pt r)) ∧
        Integrable (fun x => g.inner x (Z x) (Z x)) μ ∧ G r = ∫ x, g.inner x (Z x) (Z x) ∂μ

/-- The initial squared norm and scalar lower bound control the whole action.
No constants measuring equivalence to the final metric enter the estimate. -/
def nativeReverseActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∀ (c T B H : ℝ) (hT : 0 < T) (F : NativeSlabEvolution (c := c) S hT)
      (f : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c))),
    ‖f‖ ^ 2 ≤ H →
    nativeMovingSquare (S.family.metric c) (fun t => S.family.metric (c - t)) hT
      (fun r hr => F.metricBound (c - r) ⟨sub_le_sub_left hr.2 c, sub_le_self c hr.1⟩)
      (F.scalarH1 f) (F.scalarL2 f) B →
    nativeReverseGradientBound S hT F f (H * Real.exp (B * T))

open private native_scalar_initial from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentRowFamily

/-- Use the exact trace in the final metric and retain the physical action.
No bound for the positive scalar curvature enters. -/
theorem native_reverse_action {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeReverseActionContract S := by
  intro c T B H hT F f hf hs
  let q := S.family.metric c
  let g := fun r => S.family.metric (c - r)
  let hb := fun r (hr : r ∈ Icc (0 : ℝ) T) =>
    F.metricBound (c - r) ⟨sub_le_sub_left hr.2 c, sub_le_self c hr.1⟩
  let pt := projIcc 0 T hT.le
  let μ := fun t => riemannianVolumeMeasure I M (g (pt t))
  let Y := fun t => ∫ x, F.scalarL2 f (pt t) x ^ 2 ∂μ t
  let e := scalarMetricFamilyEnergy q g hb
  let G := fun t => e (pt t) (F.scalarH1 f t) (F.scalarH1 f t)
  obtain ⟨⟨_, hi, _, hn, _, he⟩, _, hgrad⟩ := hs
  refine ⟨G, hi, fun r => (hn r).2.1, ?_, hgrad⟩
  have h₀ : Y 0 = ‖f‖ ^ 2 := by
    unfold Y μ g pt
    rw [projIcc_left, native_scalar_initial S hT F f]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [sub_zero, Real.inner_apply, sq]
  have ht : Y T + 2 * (∫ t in (0 : ℝ)..T, G t) ≤ Y 0 * Real.exp (B * T) :=
    he T ⟨hT.le, le_rfl⟩
  rw [intervalIntegral.integral_of_le hT.le, restrict_Ioc_eq_restrict_Icc, h₀] at ht
  exact (le_add_of_nonneg_left (hn T).1).trans (ht.trans
    (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le))

end DifferentialGeometry.PDE.RicciFlow
end
