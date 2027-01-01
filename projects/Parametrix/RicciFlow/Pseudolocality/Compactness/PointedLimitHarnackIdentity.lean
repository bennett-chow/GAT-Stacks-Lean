/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.PointedLimitPositivity
import RicciFlow.Analysis.Entropy.PerelmanEvolution
import RicciFlow.Analysis.Entropy.SlicePerelmanRegularity
import RicciFlow.Analysis.Entropy.SlicePerelmanPullback
import RicciFlow.Geometry.Flow.RicciFlow.BackwardRegularity
import RicciFlow.Pseudolocality.Compactness.PointedKernelBounds
import RicciFlow.Geometry.Manifold.CountableBufferedCover
import RicciFlow.Analysis.Parabolic.LocalCylinder.SmoothChartLimits
import RicciFlow.Geometry.Operator.IntrinsicFromParabolicChart
import DifferentialGeometry.Geometry.Operator.Restriction
import RicciFlow.Pseudolocality.Compactness.PointedEuclideanBounds
import RicciFlow.Pseudolocality.Compactness.PointedKernelEquation
import RicciFlow.Pseudolocality.Compactness.PointedKernelMass
import RicciFlow.Geometry.Operator.ParabolicChartSmoothness
import RicciFlow.Analysis.Parabolic.LocalCylinder.UniformSliceMass

/-! # The actual local Harnack identities of the same positive density limit -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Parabolic.LocalCylinder RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff ENNReal Topology BigOperators NNReal
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T : ℝ} {hT : 0 < T}
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    SigmaCompactSpace (L.domain k) := isSigmaCompact_iff_sigmaCompactSpace.mp
  (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (L.domain k).isOpen)
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    MeasurableSpace (L.domain k) := borel (L.domain k)
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    BorelSpace (L.domain k) := ⟨rfl⟩

private abbrev Ec := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Entropy
namespace ClosedPointedFlowLimit

omit [I.Boundaryless] in
/-- The same smooth intrinsic adjoint density defines the actual backward heat
interface on its original open positive-time interval. -/
theorem isHeatPotOn_density_limit (L : ClosedPointedFlowLimit X g T hT)
    (v : ℝ × L.space.M → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ v (Ioo 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x : L.space.M,
      HasDerivAt (fun s => v (s, x))
        (laplacian (LeviCivita (L.flow (-t))) (L.flow (-t)) (fun y => v (t, y)) x -
          metricScalarAt (L.flow (-t)) x * v (t, x)) t) :
    let S : SolutionOn (I := I) (M := L.space.M)
      (RealTimeInterval.closed (-T) 0 (by linarith)) := { base.metric := L.flow }
    let Dr := RealTimeInterval.openInterval 0 T (T / 2) ⟨by linarith, by linarith⟩
    DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr (reverseFamily (flowG S) 0)
      (fun t x => -S.scalar (0 - t) x) (fun t x => v (t, x)) := by
  dsimp only
  refine ⟨hv, hv.continuousOn, ?_, ?_⟩
  · intro t ht
    exact hv.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨ht, mem_univ x⟩)
  · intro t ht x
    change HasDerivAt (fun s => v (s, x))
      (laplacian (LeviCivita (L.flow (0 - t))) (L.flow (0 - t)) (fun y => v (t, y)) x +
        -metricScalarAt (L.flow (0 - t)) x * v (t, x)) t
    rw [zero_sub, neg_mul, ← sub_eq_add_neg]
    exact heq t ht x

/-- The actual Perelman density of the same positive smooth limit is jointly
smooth in the original manifold model on the entire open positive-time interval. -/
theorem contMDiffOn_harnack_density_limit (L : ClosedPointedFlowLimit X g T hT)
    (v : ℝ × L.space.M → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ v (Ioo 0 T ×ˢ univ))
    (hpos : ∀ z ∈ Ioo 0 T ×ˢ univ, 0 < v z) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × L.space.M => slicePerelmanV (L.flow (-z.1))
        (fun x => v (z.1, x)) z.1 z.2) (Ioo 0 T ×ˢ univ) := by
  let S : SolutionOn (I := I) (M := L.space.M)
      (RealTimeInterval.closed (-T) 0 (by linarith)) := { base.metric := L.flow }
  have hreg (t : ℝ) (ht : t ∈ Ioo 0 T) :
      0 - t ∈ (RealTimeInterval.closed (-T) 0 (by linarith)).regular := by
    change -T < 0 - t ∧ 0 - t < 0
    constructor <;> linarith [ht.1, ht.2]
  have hm := RicciFlow.Geometry.Flow.contMDiffOn_reverse_solution_metric S L.solution 0 hreg
  have hh := contMDiffOn_slicePerelmanV_of_time_parameter
    (g := fun t => S.base.metric (0 - t)) hm
    (u := fun t x => v (t, x)) hv (fun t ht x => hpos _ ⟨ht, mem_univ x⟩)
    contDiffOn_id (fun t ht => ht.1)
  simpa only [S, zero_sub, id_eq] using hh

/-- The same positive smooth adjoint limit satisfies the exact local Harnack
identity, including its actual squared Ricci-Hessian defect. -/
theorem harnack_density_limit_evolution (L : ClosedPointedFlowLimit X g T hT)
    (v : ℝ × L.space.M → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ v (Ioo 0 T ×ˢ univ))
    (hpos : ∀ z ∈ Ioo 0 T ×ˢ univ, 0 < v z)
    (heq : ∀ t ∈ Ioo 0 T, ∀ x : L.space.M,
      HasDerivAt (fun s => v (s, x))
        (laplacian (LeviCivita (L.flow (-t))) (L.flow (-t)) (fun y => v (t, y)) x -
          metricScalarAt (L.flow (-t)) x * v (t, x)) t)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 T) (x : L.space.M) :
    let a := L.flow (-τ)
    let f := perelmanPotential (Module.finrank ℝ E) τ (fun y => v (τ, y))
    let hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := contMDiff_perelmanPotential
      (hv.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun y => ⟨hτ, mem_univ y⟩)) (fun y => hpos _ ⟨hτ, mem_univ y⟩) hτ.1 _
    let w := fun t => slicePerelmanV (L.flow (-t)) (fun y => v (t, y)) t
    HasDerivAt (fun t => w t x)
      (laplacian (LeviCivita a) a (w τ) x - metricScalarAt a x * w τ x -
        2 * τ * normSq0S a x 2
          (metricRicciAt a x + hessianSec (metricCov a) (metricCov_smooth a) f hf x -
            (1 / (2 * τ)) • metricTensor0S a x) * v (τ, x)) τ := by
  let S : SolutionOn (I := I) (M := L.space.M)
      (RealTimeInterval.closed (-T) 0 (by linarith)) := { base.metric := L.flow }
  let Dr := RealTimeInterval.openInterval 0 T (T / 2) ⟨by linarith, by linarith⟩
  have hheat : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) 0) (fun t x => -S.scalar (0 - t) x)
      (fun t x => v (t, x)) := L.isHeatPotOn_density_limit v hv heq
  have hp : ∀ t ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ y, 0 < v (t, y) :=
    fun t ht y => hpos _ ⟨ht.1, mem_univ y⟩
  have ht : 0 - τ ∈ (RealTimeInterval.closed (-T) 0 (by linarith)).regular := by
    change -T < 0 - τ ∧ 0 - τ < 0
    constructor <;> linarith [hτ.1, hτ.2]
  have hh := slicePerelmanV_backward_evolution S L.solution 0 (fun t y => v (t, y))
    hheat hp hτ hτ.1 ht x
  simpa only [S, zero_sub] using hh

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
