/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCommonNets
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenFull

/-! # Common nets on the intrinsic terminal completion -/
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

/-- Regular nets in the intrinsic terminal completion and a single late
diameter bound on the whole proper carrier. -/
def nativeDiscEndNetsContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [T2Space Y] [SigmaCompactSpace Y] [PreconnectedSpace Y] {D : RealTimeInterval}
    (flow : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D) (a T B q C : ℝ),
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    IsSolutionOn flow → a < T → 0 ≤ B → 1 < q → 0 < C → Ico a T ⊆ D.regular →
    (∀ t ∈ Ico a T, ∀ x, -B ≤ flow.scalar t x) →
    IsFiniteMeasure (riemannianVolumeMeasure 𝓘(ℝ, F) Y (flow.family.metric a)) →
    (∀ t ∈ Ico a T, nativeSupportAll (flow.family.metric t) (1 - 1 / q) C) →
    ∀ (W : TopologicalSpace.Opens Y) (hT : SmoothRiemannianMetric 𝓘(ℝ, F) W),
      nativeTerminalMetricLimit flow T W hT →
      (∀ᵐ x ∂riemannianVolumeMeasure 𝓘(ℝ, F) Y (flow.family.metric a), x ∈ W) →
      (∀ t ∈ Ioo a T, ∃ b ∈ Ioo t T, nativeOpenLogSlab flow W b (b - t)) →
      ∀ [PreconnectedSpace W],
        let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
        let : PseudoMetricSpace W := hT.toPseudoMetricSpace
        CompactSpace (UniformSpace.Completion W) →
        let X := UniformSpace.Completion W
        let G := Set.range (fun x : W => (x : X))
        Dense G ∧
        (∃ l : G → W, (∀ z : G, (l z : X) = z.val) ∧
          (∀ x : W, l ⟨(x : X), x, rfl⟩ = x) ∧
          (∀ x y : G, riemannianEDistOf hT (l x) (l y) = edist x.val y.val) ∧
          nativeCommonHeatNets flow G (fun z => (l z).val) T) ∧
        ∃ b ∈ Ico a T, ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Ioo b T, ∀ x y,
          riemannianEDistOf (flow.family.metric t) x y ≤ ENNReal.ofReal R

/-- Use the completion embedding itself for both nets, retaining the
identification on the entire regular range before bounding the diameter. -/
theorem native_disc_end_nets : nativeDiscEndNetsContract := by
  intro F _ _ _ Y _ _ _ _ _ _ D flow a T B q C hsol ha hB hq hC hr hR hμ hs
    W hT hm hw ho hp lo pm hc X G
  have hd : Dense G := UniformSpace.Completion.denseRange_coe
  let l : G → W := fun z => Classical.choose z.property
  have hl (z : G) : (l z : X) = z.val := Classical.choose_spec z.property
  have hi (x : W) : l ⟨(x : X), x, rfl⟩ = x :=
    UniformSpace.Completion.coe_injective W (hl ⟨(x : X), x, rfl⟩)
  have he (x y : G) : riemannianEDistOf hT (l x) (l y) = edist x.val y.val := by
    change edist (l x) (l y) = _
    exact (UniformSpace.Completion.edist_eq (l x) (l y)).symm.trans
      (congrArg₂ edist (hl x) (hl y))
  let j := fun z : G => (l z).val
  have hj (x : W) : ∃ z : G, j z = x.val :=
    ⟨⟨(x : X), x, rfl⟩, congrArg Subtype.val (hi x)⟩
  have hn := (native_common_nets flow G j hsol hd a T B q C W hT ha hB hq hC hr
    (fun t ht => hR t ⟨ht.1.le, ht.2⟩) hμ hw
    (eventually_of_mem (Ioo_mem_nhdsLT ha) (fun t ht => hs t ⟨ht.1.le, ht.2⟩))
    ho hj hm).2
  refine ⟨hd, ⟨l, hl, hi, he, hn⟩, ?_⟩
  exact native_net_diameter flow G j a T W hT l ha hn hm (fun _ => rfl)
    (fun x y => (he x y).le)

end DifferentialGeometry.PDE.RicciFlow
end
