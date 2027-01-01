/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingMass

/-! # Transport of every dual limit through the sampled marking -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open scoped NNReal

/-- Scalar sampling identifies the extension with its image.
The same inverse transports every subsequent distance limit. -/
def nativeDiscMarkingIsoContract : Prop :=
  ∀ {G R N : Type*} [PseudoMetricSpace G] [MeasurableSpace G] [BorelSpace G]
    [CompactSpace (UniformSpace.Completion G)] [TopologicalSpace R] [MeasurableSpace R]
    [BorelSpace R] [MetricSpace N] (j : G → R) (f : R → N) (μ : Measure G)
    [IsFiniteMeasure μ] (H : UniformSpace.Completion G → N) (L : ℝ≥0) (c : ℝ) (Q : ℕ),
    LipschitzWith L H → (∀ x : G, H x = f (j x)) → range H = range f →
    (∀ x : G, ∀ r : ℝ, 0 < r → r ≤ 1 → c * r ^ Q ≤ μ.real (Metric.ball x r)) →
    Metric.ScalarMarking.Sampling j f μ H L c Q →
    let X := UniformSpace.Completion G
    ∃ e : X ≃ₜ range f, (∀ x, (e x).val = H x) ∧
      ∀ (δ : ℝ → X → X → ℝ) (T : ℝ),
        TendstoUniformly (fun s (z : X × X) => δ s z.1 z.2) (fun z => dist z.1 z.2) (𝓝[<] T) →
        let D := fun y z => dist (e.symm y) (e.symm z)
        let d := fun t y z => δ t (e.symm y) (e.symm z)
        TendstoUniformly (fun t (p : range f × range f) => d t p.1 p.2)
          (fun p => D p.1 p.2) (𝓝[<] T) ∧
        ∀ Δ : range f → range f → ℝ,
          (∀ y z, Tendsto (fun t => d t y z) (𝓝[<] T) (𝓝 (Δ y z))) → D = Δ

/-- Injectivity comes from the scalar sampling test. Surjectivity
uses the prescribed range equality. Fix the inverse before the family
of test distances and before taking any of its limits. -/
theorem native_disc_marking_iso : nativeDiscMarkingIsoContract := by
  intro G R N _ _ _ _ _ _ _ _ j f μ _ H L c Q hl htr hr hb hs X
  have hi := Metric.ScalarMarking.marking_injective_of_sampling j f μ H L c Q hl htr hb hs
  let g : X → range f := fun x => ⟨H x, hr ▸ mem_range_self x⟩
  have hbij : Function.Bijective g := by
    refine ⟨fun _ _ h => hi (congrArg Subtype.val h), ?_⟩
    intro y
    obtain ⟨x, hx⟩ := show y.val ∈ range H from hr.symm ▸ y.property
    exact ⟨x, Subtype.ext hx⟩
  have hc : Continuous g := hl.continuous.subtype_mk _
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hbij) hc
  refine ⟨e, fun _ => rfl, ?_⟩
  intro δ T hlim D d
  have h : TendstoUniformly (fun t (p : range f × range f) => d t p.1 p.2)
      (fun p => D p.1 p.2) (𝓝[<] T) :=
    hlim.comp (fun p : range f × range f => (e.symm p.1, e.symm p.2))
  refine ⟨h, fun Δ hΔ => ?_⟩
  funext y z
  exact tendsto_nhds_unique (h.tendsto_at (y, z)) (hΔ y z)

end DifferentialGeometry.PDE.RicciFlow
end
