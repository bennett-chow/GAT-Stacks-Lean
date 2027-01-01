/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalRow
import OriginalIntrinsicHeatSources

/-! # Scalar regular values determine all completed rows -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Construct the whole family from regular evaluations, using only the
finite physical source volume. The same class works for every test and
retains every regular Lipschitz bound. -/
def nativeCompletedRowContract (g : SmoothRiemannianMetric I M)
    {G X : Type*} [MetricSpace X] (i : G → X) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  IsFiniteMeasure μ → DenseRange i → ∀ K : ℝ, 0 ≤ K →
    ∀ P : G → (M →ᵇ ℝ) →ₗ[ℝ] ℝ, (∀ x, nativeHeatFunctional μ K (P x)) →
      (∀ f, ∃ c : ℝ, 0 ≤ c ∧ ∀ x y, |P x f - P y f| ≤ c * dist (i x) (i y)) →
      ∃! k : X → Lp ℝ 2 μ,
        (∀ z, (∀ᵐ x ∂μ, 0 ≤ k z x ∧ k z x ≤ K) ∧
          (∫ x, k z x ∂μ) = 1 ∧ ‖k z‖ ^ 2 ≤ K) ∧
        ∀ f : M →ᵇ ℝ,
          let F := fun z => ∫ x, k z x * f x ∂μ
          Continuous F ∧ (∀ y, F (i y) = P y f) ∧
            ∀ c : ℝ, 0 ≤ c → (∀ x y, |P x f - P y f| ≤ c * dist (i x) (i y)) →
              ∀ x y, |F x - F y| ≤ c * dist x y

omit [I.Boundaryless] in
/-- The dense regular scalar values determine one probability at each
completed point, with all test estimates valid simultaneously. -/
theorem native_completed_row (g : SmoothRiemannianMetric I M)
    {G X : Type*} [MetricSpace X] (i : G → X) : nativeCompletedRowContract g i := by
  let μ := riemannianVolumeMeasure I M g
  intro hμ hi K hk P hP hL
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  have hex (f : M →ᵇ ℝ) : ∃ F : C(X, ℝ), ∀ y, F (i y) = P y f := by
    obtain ⟨c, hc, h⟩ := hL f
    obtain ⟨F, hf, _⟩ := native_dense_heat i hi (fun x => P x f) c hc h
    exact ⟨F, hf.1⟩
  choose F hF using hex
  let L (z : X) : (M →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => F f z
      map_add' := by
        intro f h
        refine hi.induction_on z (p := fun x => F (f + h) x = F f x + F h x)
          (isClosed_eq (F _).continuous ((F f).continuous.add (F h).continuous)) ?_
        intro x
        rw [hF, hF, hF, map_add]
      map_smul' := by
        intro c f
        refine hi.induction_on z (p := fun x => F (c • f) x = c • F f x)
          (isClosed_eq (F _).continuous (continuous_const.mul (F f).continuous)) ?_
        intro x
        rw [hF, hF, map_smul] }
  have hheat (z : X) : nativeHeatFunctional μ K (L z) := by
    constructor
    · refine hi.induction_on z (p := fun x => F 1 x = 1)
        (isClosed_eq (F _).continuous continuous_const) ?_
      exact fun x => (hF 1 x).trans (hP x).1
    intro f hf
    refine hi.induction_on z
      (p := fun x => 0 ≤ F f x ∧ F f x ≤ K * ∫ y, f y ∂μ)
      ((isClosed_le continuous_const (F f).continuous).inter
        (isClosed_le (F f).continuous continuous_const)) ?_
    intro x
    rw [hF]
    exact (hP x).2 f hf
  have hr (z : X) := native_physical_row μ K hk (L z) (hheat z)
  choose k hrow using fun z => (hr z).exists
  refine ⟨k, ⟨fun z => ⟨(hrow z).1, (hrow z).2.1, (hrow z).2.2.1⟩, ?_⟩, ?_⟩
  · intro f
    have he : (fun z => ∫ x, k z x * f x ∂μ) = F f :=
      funext fun z => (hrow z).2.2.2 f
    refine ⟨he.symm ▸ (F f).continuous, fun y => (congrFun he (i y)).trans (hF f y), ?_⟩
    intro c hc h
    obtain ⟨V, hV, _⟩ := native_dense_heat i hi (fun x => P x f) c hc h
    have hv : (F f : X → ℝ) = V :=
      hi.equalizer (F f).continuous V.continuous
        (funext fun y => (hF f y).trans (hV.1 y).symm)
    intro x y
    exact (congrArg (fun H : X → ℝ => |H x - H y|) (he.trans hv)).le.trans (hV.2 x y)
  intro w hw
  funext z
  refine (hr z).unique ⟨(hw.1 z).1, (hw.1 z).2.1, (hw.1 z).2.2, ?_⟩ (hrow z)
  intro f
  exact congrFun (hi.equalizer (hw.2 f).1 (F f).continuous
    (funext fun y => ((hw.2 f).2.1 y).trans (hF f y).symm)) z

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_row))

end DifferentialGeometry.PDE.RicciFlow
end
