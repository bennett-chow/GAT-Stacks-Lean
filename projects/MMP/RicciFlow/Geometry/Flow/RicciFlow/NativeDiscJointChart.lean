/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRicciDensity

/-! # Joint regularity of physical coefficients in a fixed chart -/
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

open DifferentialGeometry.Geometry FCapacityCanonicalApproximation

/-- Joint smoothness in the real chart follows from the
local frame clause of a solution, on the entire regular set. -/
def nativeDiscJointChartContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ x : M,
    let c := chartAt E x
    let G := fun r => pullbackMetricCoefficients (S.family.metric r) c.symm
    ∀ u w : E, ContDiffOn ℝ ∞ (fun p : ℝ × E => G p.1 p.2 u w) (D.regular ×ˢ c.target)

open FCapacityReferenceVolumeRicciProof

omit [SigmaCompactSpace M] in
/-- Pull the moving frame coefficients back by the fixed
inverse chart and expand both constant slots in that frame. -/
theorem native_disc_joint_chart {D : RealTimeInterval} (S : SolutionOn (I := II) (M := M) D) :
    nativeDiscJointChartContract S := by
  intro hS x c G u w
  let e := trivializationAt E (TangentSpace II) x
  let b := Tensor.Coordinates.chartModelBasis E
  have hf := e.isLocalFrameOn_localFrame_baseSet II ∞ b
  have hγ := contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := II) (n := ∞) x)
  have hd : c.MDifferentiable II II := mdifferentiable_chart x
  have hb (i j) : ContDiffOn ℝ ∞ (fun q : ℝ × E => G q.1 q.2 (b i) (b j))
      (D.regular ×ˢ c.target) := by
    have hm := hS.smoothMetric.frameCompSmooth (e.localFrame b) hf i j
    have hs := FCapacityPotentialTimeEvolution.contDiffOn_of_contMDiffOn_prod
      (hm.comp ((contMDiffOn_id (s := D.regular)).prodMap hγ)
        (fun _ h => ⟨h.1, c.map_target h.2⟩))
    apply hs.congr
    rintro ⟨r, z⟩ ⟨_, hz⟩
    have he (k) : mfderiv II II c.symm z (b k) = e.localFrame b k (c.symm z) := by
      let y := c.symm z
      have hy : y ∈ c.source := c.map_target hz
      have hu := DFunLike.congr_fun (hd.symm_comp_deriv hy) (e.symmL ℝ y (b k))
      rw [ContinuousLinearMap.comp_apply, mfderiv_chartAt_symmL x hy] at hu
      have hcy : c y = z := c.right_inv hz
      rw [hcy] at hu
      exact hu.trans (Tensor.Coordinates.localFrame_eq_chartBasisVec (I := II) x hy k).symm
    change (S.family.metric r).inner (c.symm z) (mfderiv II II c.symm z (b i))
      (mfderiv II II c.symm z (b j)) = _
    rw [he, he]
    rfl
  have h : ContDiffOn ℝ ∞ (fun q : ℝ × E =>
      ∑ j, b.repr w j * (∑ i, b.repr u i * G q.1 q.2 (b i) (b j)))
      (D.regular ×ˢ c.target) := ContDiffOn.sum fun j _ =>
    contDiffOn_const.mul (ContDiffOn.sum fun i _ => contDiffOn_const.mul (hb i j))
  apply h.congr
  intro q _
  have he := congrArg₂ (fun a d => G q.1 q.2 a d) (b.sum_repr u) (b.sum_repr w)
  simpa only [_root_.map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul] using he.symm

end DifferentialGeometry.PDE.RicciFlow
end
