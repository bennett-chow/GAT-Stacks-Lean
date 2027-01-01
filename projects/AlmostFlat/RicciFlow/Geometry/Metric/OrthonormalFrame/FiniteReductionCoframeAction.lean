/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionLieCoframe
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionQuotientAction

/-! # The actual finite orthogonal action on the limiting coframe

The original component deck subgroup acts on coefficient space by orthogonal
conjugation through the supplied orthonormal basis. The quantitative coframe
producer supplies the same original row transpose, so this actual coherent
representation preserves the resulting bracket and acts on the same coframe.
-/

noncomputable section
open Bundle Set MeasureTheory Manifold
open scoped Manifold ContDiff ENNReal NNReal BigOperators
namespace FiberBundle.SmoothCoframeAtlas
open DifferentialGeometry DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open NormalCoordinates Integral.Measure Geometry.Operator Analysis.Sobolev Geometry.Hodge.Frame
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

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ E)

/-- The actual component deck group in the original orthonormal coordinates. -/
def componentDeckCoefficientHom (z₀ : (A.reductionCore J hJ).TotalSpace) :
    A.componentDeckSubgroup J hJ z₀ →*
      (EuclideanSpace ℝ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ) where
  toFun a := b.repr.symm.trans ((a.1 : E ≃ₗᵢ[ℝ] E).trans b.repr)
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro v
    exact b.repr.apply_symm_apply v
  map_mul' a c := by
    apply LinearIsometryEquiv.ext
    intro v
    change b.repr ((a.1 : E ≃ₗᵢ[ℝ] E) ((c.1 : E ≃ₗᵢ[ℝ] E) (b.repr.symm v))) =
      b.repr ((a.1 : E ≃ₗᵢ[ℝ] E) (b.repr.symm
        (b.repr ((c.1 : E ≃ₗᵢ[ℝ] E) (b.repr.symm v)))))
    rw [LinearIsometryEquiv.symm_apply_apply]

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Finite J] in
/-- The coefficient representation is exactly the transpose of the original
constant frame row matrix, with no sign or action-order change. -/
theorem componentDeckCoefficientHom_eq_row_transpose
    (z₀ : (A.reductionCore J hJ).TotalSpace)
    (a : A.componentDeckSubgroup J hJ z₀) :
    (A.componentDeckCoefficientHom J hJ b z₀ a).toContinuousLinearEquiv.toContinuousLinearMap =
      (Matrix.toEuclideanLin
        (Matrix.transpose (fun i j => (b.repr ((a.1 : E ≃ₗᵢ[ℝ] E) (b i))) j))
        ).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro v
  ext j
  change (b.repr ((a.1 : E ≃ₗᵢ[ℝ] E) (b.repr.symm v))) j = _
  rw [← b.sum_repr (b.repr.symm v)]
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    map_sum, map_smul, mul_comm]
  rfl

/-- The same actual normalized component parallelism has a weak Lie coframe
acted on by the original, coherently conjugated finite orthogonal subgroup.
Both the bracket and coframe belong to the same quantitative producer. -/
theorem exists_component_equivariant_lie_coframe
    (z₀ : (A.reductionCore J hJ).TotalSpace) (g : SmoothRiemannianMetric I M)
    (scale : ℝ) (hscale : 0 < scale) (ε : ℝ)
    (h : A.HasQuantitativeLieComponentParallelism J hJ b z₀ g scale hscale ε) :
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
        let Q := P.normalize scale hscale
        (∀ x y, riemannianEDistOf Q.metric x y ≤ ENNReal.ofReal 1) ∧
        ∃ B : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ,
          (∀ u v, B u v = -B v u) ∧
          (∀ u v w, B (B u v) w + B (B v w) u + B (B w u) v = 0) ∧ ‖B‖ ≤ ε ∧
        ∃ omega : ∀ x : connectedComponent z₀, TangentSpace I x ≃L[ℝ] EuclideanSpace ℝ κ,
          (∀ p,
            let a := oneFormInExtChart (fun x => (omega x).toContinuousLinearMap) p
            ContinuousOn a (extChartAt I p).target ∧
            ∀ u v, ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
              tsupport f ⊆ (extChartAt I p).target →
              (∫ y, (fderiv ℝ f y u) • a y v - (fderiv ℝ f y v) • a y u) =
                ∫ y, f y • B (a y u) (a y v)) ∧
          (∀ x v, Q.metric.inner x v v ≤ Real.exp 1 * ‖omega x v‖ ^ 2 ∧
            ‖omega x v‖ ^ 2 ≤ Real.exp 1 * Q.metric.inner x v v) ∧
          ∀ a : A.componentDeckSubgroup J hJ z₀,
            let L := A.componentDeckCoefficientHom J hJ b z₀ a
            (∀ u v, L (B u v) = B (L u) (L v)) ∧
            ∀ x, (omega (A.componentDeckDiffeomorph J hJ z₀ a x)).toContinuousLinearMap.comp
              (mfderiv I I (A.componentDeckDiffeomorph J hJ z₀ a) x) =
                L.toContinuousLinearEquiv.toContinuousLinearMap.comp
                  (omega x).toContinuousLinearMap := by
  let hp := (A.reduction_connected_component_cover J hJ z₀).2.2.2.1
  let := coveringChartedSpace (H := H) hp.isLocalHomeomorph
  let := covering_isManifold hp.isLocalHomeomorph I
  let : CompactSpace (connectedComponent z₀) :=
    (A.reduction_connected_component_cover J hJ z₀).2.2.1
  let : MeasurableSpace (connectedComponent z₀) := borel _
  let : BorelSpace (connectedComponent z₀) := ⟨rfl⟩
  unfold HasQuantitativeLieComponentParallelism at h
  obtain ⟨P, hP, hmetric, hframe, hflat, hrest⟩ := h
  obtain ⟨hdiam, hsym, hcoframe⟩ := hrest
  obtain ⟨B, hB, hJac, hnorm, omega, hweak, hcompare, hlimit⟩ := hcoframe
  refine ⟨P, hP, hmetric, hframe, hflat, hdiam, B, hB, hJac, hnorm,
    omega, hweak, hcompare, ?_⟩
  intro a
  let Q := P.normalize scale hscale
  let τ := A.componentDeckDiffeomorph J hJ z₀ a
  let row : κ → κ → ℝ := fun i j => (b.repr ((a.1 : E ≃ₗᵢ[ℝ] E) (b i))) j
  have hmetricA : ∀ x v w, Q.metric.inner (τ x) (mfderiv I I τ x v) (mfderiv I I τ x w) =
      Q.metric.inner x v w := (hsym a).1
  have hframeA : ∀ i x, mfderiv I I τ x (Q.frame i x) =
      ∑ j, row i j • Q.frame j (τ x) := (hsym a).2
  have hLexists := hlimit τ row hmetricA hframeA
  obtain ⟨L, hL, hLB, hLO⟩ := hLexists
  have hLeq : L = A.componentDeckCoefficientHom J hJ b z₀ a := by
    apply LinearIsometryEquiv.ext
    intro v
    exact congrArg (fun T : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ => T v)
      (hL.trans (A.componentDeckCoefficientHom_eq_row_transpose J hJ b z₀ a).symm)
  rw [hLeq] at hLB hLO
  exact ⟨hLB, hLO⟩

end MetricFiberInstances
end FiberBundle.SmoothCoframeAtlas
