/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionControl
import RicciFlow.Geometry.Connection.ParallelFrameNormalization
import RicciFlow.Geometry.Metric.NormalizedScalarEstimates
import RicciFlow.Geometry.Curvature.Bounds.LocalPullback

/-! # Normalized geometric and scalar control on the canonical finite cover

One original pullback parallelism is retained. Its literal constant
normalization has diameter at most one, small full ordered torsion, the
same connection and finite deck rows, and scalar estimates for its own
Riemannian volume. The scalar estimates are derived from original curvature.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal
namespace FiberBundle.SmoothCoframeAtlas
open DifferentialGeometry DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open NormalCoordinates Integral.Measure Geometry.Operator Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
section MetricFiberInstances
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {ι : Type*} (A : SmoothCoframeAtlas I E (TangentSpace I : M → Type _) ι)
  (J : Subgroup (E ≃ₗᵢ[ℝ] E)) [Finite J]
  (hJ : ∀ i j x, x ∈ A.domain i → x ∈ A.domain j →
    (A.coframe i x).symm.trans (A.coframe j x) ∈ J)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- A transparent contract retaining the original canonical pullback
parallelism and the actual normalized geometry, deck rows and volume estimates.
The normalized connection is definitionally the original connection. -/
def HasNormalizedComponentParallelism
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ E)
    (z₀ : (A.reductionCore J hJ).TotalSpace) (g : SmoothRiemannianMetric I M)
    (B : ℝ) (hB : 0 < B) (ε : ℝ) (p : ℝ≥0) : Prop :=
    let proj := fun z : connectedComponent z₀ => (A.reductionCore J hJ).proj z
    let hp := (A.reduction_connected_component_cover J hJ z₀).2.2.2.1
    letI := coveringChartedSpace (H := H) hp.isLocalHomeomorph
    letI := covering_isManifold hp.isLocalHomeomorph I
    letI : CompactSpace (connectedComponent z₀) :=
      (A.reduction_connected_component_cover J hJ z₀).2.2.1
    letI : MeasurableSpace (connectedComponent z₀) := borel _
    letI : BorelSpace (connectedComponent z₀) := ⟨rfl⟩
    ∃ P : SmoothOrthonormalParallelism I (connectedComponent z₀) κ,
      ∃ hP : CovariantDerivative.ContMDiffCovariantDerivative P.connection ∞,
        P.metric = localPullMetric g proj
          (covering_projection_isLocalDiffeomorph hp.isLocalHomeomorph I) ∧
        (∀ i z, mfderiv I I proj z (P.frame i z) =
          (A.reductionCoframe J hJ z.1.1 z.1.2).symm (b i)) ∧
        (letI := hP; ∀ z, riemannOp P.connection z = 0) ∧
        let Q := P.normalize B hB
        let μ := riemannianVolumeMeasure I (connectedComponent z₀) Q.metric
        let μ₁ := (μ univ)⁻¹ • μ
        (∀ x y, riemannianEDistOf Q.metric x y ≤ ENNReal.ofReal 1) ∧
        (∀ z, Real.sqrt (∑ i, ∑ j, Q.metric.inner z
          (Q.connection.torsion z (Q.frame i z) (Q.frame j z))
          (Q.connection.torsion z (Q.frame i z) (Q.frame j z))) < ε) ∧
        (∀ a : A.componentDeckSubgroup J hJ z₀,
          let τ := A.componentDeckDiffeomorph J hJ z₀ a
          (∀ z v w, Q.metric.inner (τ z) (mfderiv I I τ z v) (mfderiv I I τ z w) =
            Q.metric.inner z v w) ∧
          ∀ i z, mfderiv I I τ z (Q.frame i z) =
            ∑ j, (b.repr ((a.1 : E ≃ₗᵢ[ℝ] E) (b i))) j • Q.frame j (τ z)) ∧
        (∀ f : C^∞⟮I, connectedComponent z₀; ℝ⟯,
          (∫ y, ‖f y - ⨍ z, f z ∂μ‖ ^ 2 ∂μ) ≤
            (16 * (24 : ℝ) ^ Module.finrank ℝ E) *
              ∫ y, normGradSqFun Q.metric f y ∂μ) ∧
        ∀ f : C^∞⟮I, connectedComponent z₀; ℝ⟯,
          (∫ y, ‖f y‖ ^ (2 * (p : ℝ)) ∂μ₁) ^ ((p : ℝ)⁻¹) ≤
            modelSobolevEnergyConstant E 1 p *
              ((∫ y, ‖f y‖ ^ 2 ∂μ₁) + ∫ y, normGradSqFun Q.metric f y ∂μ₁)

/-- Original sectional control supplies both scalar estimates on the same
actual normalized finite cover. No analytic estimate is an input. -/
theorem hasNormalizedComponentParallelism_of_control
    [NeZero (Module.finrank ℝ E)]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ E)
    (z₀ : (A.reductionCore J hJ).TotalSpace) (g : SmoothRiemannianMetric I M)
    {B ε K : ℝ} (hB : 0 < B) (hK : 0 < K)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g x v w| ≤ K)
    (hsmall : 10 * B ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
    (hctrl : A.HasControlledComponentParallelism J hJ b z₀ g B ε) :
    A.HasNormalizedComponentParallelism J hJ b z₀ g B hB ε p := by
  let hc := A.reduction_connected_component_cover J hJ z₀
  let hcvr := hc.2.2.2.1
  let := coveringChartedSpace (H := H) hcvr.isLocalHomeomorph
  let := covering_isManifold hcvr.isLocalHomeomorph I
  let : CompactSpace (connectedComponent z₀) := hc.2.2.1
  let : MeasurableSpace (connectedComponent z₀) := borel _
  let : BorelSpace (connectedComponent z₀) := ⟨rfl⟩
  rcases hctrl with ⟨P, hP, hmetric, hframe, hflat, hdiam, htor, hsym⟩
  let := hP
  let proj := fun z : connectedComponent z₀ => (A.reductionCore J hJ).proj z
  have hloc := covering_projection_isLocalDiffeomorph hcvr.isLocalHomeomorph I
  have hsecP (z : connectedComponent z₀) (v w : TangentSpace I z)
      (hvw : LinearIndependent ℝ ![v, w]) : |sectionalCurvature P.metric z v w| ≤ K := by
    apply abs_sectionalCurvature_le_of_local_pullback P.metric g proj isOpen_univ
      (hloc.isLocalDiffeomorphOn univ)
      (fun y _ a b => ?_) (mem_univ z) (hsec (proj z)) v w hvw
    rw [hmetric]
    exact localPullMetric_inner g proj hloc y a b
  unfold HasNormalizedComponentParallelism
  refine ⟨P, hP, hmetric, hframe, hflat, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    change riemannianEDistOf
      (scaleMetric (B⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hB)) P.metric) x y ≤ _
    rw [edistOf_scale, Real.sqrt_sq (inv_nonneg.mpr hB.le)]
    calc
      _ ≤ ENNReal.ofReal B⁻¹ * ENNReal.ofReal B := by gcongr; exact hdiam x y
      _ = ENNReal.ofReal 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hB.le), inv_mul_cancel₀ hB.ne']
  · intro z
    rw [P.normalize_torsion_norm B hB z, mul_comm B]
    exact htor z
  · intro a
    exact P.normalize_symmetry B hB (A.componentDeckDiffeomorph J hJ z₀ a)
      (fun i j => (b.repr ((a.1 : E ≃ₗᵢ[ℝ] E) (b i))) j) (hsym a).1 (hsym a).2
  · intro f
    exact P.metric.integral_variance_normalized_le_of_sectional_bound hK hB hsecP hdiam
      ((by nlinarith : 6 * B ≤ 10 * B).trans hsmall) f.contMDiff
  · intro f
    exact P.metric.integral_sobolev_normalized_le_of_sectional_bound hK hB hsecP hdiam
      hsmall hp f.contMDiff

end MetricFiberInstances
end FiberBundle.SmoothCoframeAtlas
