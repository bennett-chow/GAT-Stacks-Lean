/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRicciDensity
import OriginalDiscJetRateSources

/-! # Physical chart evolution at every regular clock -/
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

open DifferentialGeometry.Geometry
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open FCapacityReferenceVolumeRicci FCapacityReferenceVolumeRicciProof

/-- The forcing from the pullback Gram determinant gives the
time derivative of each real coefficient on the whole target. -/
def nativeDiscChartLawContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ t ∈ D.regular, CanonicalKahlerPotential.IsKahler (S.family.metric t) →
    ∀ x : M,
      let c := chartAt E x
      let G := fun r => pullbackMetricCoefficients (S.family.metric r) c.symm
      let b := Tensor.Coordinates.chartModelBasis E
      let L := fun p => Real.log (Real.sqrt (Matrix.of (fun i j => G t p (b i) (b j))).det)
      (∀ z ∈ c.target, L z = logDensityE (S.family.metric t) x z) ∧
        ∀ z ∈ c.target, ∀ u w : E,
          HasDerivAt (fun r => G r z u w) (-(nativeKahlerForcing L u w z)) t

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℂ E] in
private lemma density_chart_frame (x : M) (z : E) (hz : z ∈ (chartAt E x).target)
    (v : E) :
    mfderiv II II (chartAt E x).symm z v =
      (trivializationAt E (TangentSpace II) x).symmL ℝ ((chartAt E x).symm z) v := by
  let c := chartAt E x
  let e := trivializationAt E (TangentSpace II) x
  have hd : c.MDifferentiable II II := mdifferentiable_chart x
  have he (y : M) (hy : y ∈ c.source) :
      mfderiv II II c.symm (c y) v = e.symmL ℝ (c.symm (c y)) v := by
    have hu := DFunLike.congr_fun (hd.symm_comp_deriv hy) (e.symmL ℝ y v)
    rw [ContinuousLinearMap.comp_apply, mfderiv_chartAt_symmL x hy] at hu
    rw [c.left_inv hy]
    exact hu
  have ha := he (c.symm z) (c.map_target hz)
  rw [c.right_inv hz] at ha
  exact ha

omit [T2Space M] [SigmaCompactSpace M] in
private lemma density_gram_eq (g : SmoothRiemannianMetric II M) (x : M) (z : E)
    (hz : z ∈ (chartAt E x).target) :
    let G := pullbackMetricCoefficients g (chartAt E x).symm
    let b := Tensor.Coordinates.chartModelBasis E
    Real.log (Real.sqrt (Matrix.of (fun i j => G z (b i) (b j))).det) = logDensityE g x z := by
  intro G b
  let c := chartAt E x
  have he : Matrix.of (fun i j => G z (b i) (b j)) =
      Tensor.Coordinates.chartGramMatrix g x (c.symm z) := by
    ext i j
    change (g.inner (c.symm z)) (mfderiv II II c.symm z (b i))
      (mfderiv II II c.symm z (b j)) = _
    rw [density_chart_frame x z hz, density_chart_frame x z hz]
    rfl
  rw [he]
  rfl

omit [SigmaCompactSpace M] in
/-- Polarize the rate in the fixed real chart. The second
derivative of the logarithm uses equality on the open target. -/
theorem native_disc_chart_law {D : RealTimeInterval} (S : SolutionOn (I := II) (M := M) D) :
    nativeDiscChartLawContract S := by
  intro hS t ht hg x c G b L
  let g := S.family.metric t
  have hL : ∀ z ∈ c.target, L z = logDensityE g x z := density_gram_eq g x
  refine ⟨hL, ?_⟩
  intro z hz u w
  obtain ⟨hsm, hlevi⟩ := native_disc_ricci_density g hg x z hz
  have he : L =ᶠ[𝓝 z] logDensityE g x := by
    filter_upwards [c.open_target.mem_nhds hz] with p hp using hL p hp
  have hr (v : E) :
      HasDerivAt (fun r => G r z v v) (2 * nativeDiscLevi (logDensityE g x) z v) t := by
    let a := mfderiv II II c.symm z v
    rw [hlevi v, mul_neg, ← neg_mul]
    have hd := metricDerivAt S hS ⟨t, ht⟩ (c.symm z) a a
    simp only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] at hd
    exact hd
  have h := (((hr (u + w)).sub (hr u)).sub (hr w)).div_const 2
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · have hs := hsm.isSymmSndFDerivAt (by simp)
    unfold nativeKahlerForcing nativeDiscLevi
    rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq]
    simp only [smul_add, map_add, _root_.add_apply]
    rw [hs w u, hs (Complex.I • u) (Complex.I • w)]
    ring
  filter_upwards with r
  have hsym : G r z w u = G r z u w := (S.family.metric r).symm _ _ _
  simp only [Pi.sub_apply, map_add, _root_.add_apply, hsym]
  ring

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_chart_law))

end DifferentialGeometry.PDE.RicciFlow
end
