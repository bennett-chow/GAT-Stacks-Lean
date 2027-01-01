/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CenteredRankOneNormalization
import RicciFlow.VolumeDichotomy.LocalSectionalProduct
import DifferentialGeometry.Geometry.Curvature.TraceNormalizedOperator

/-! # Every normalized limiting sectional operator has trace one half -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Analysis.Convex DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- The raw sectional trace is half the ambient scalar in a genuine product
with its line coordinate. The formula is independent of any rank condition. -/
theorem horizontalHodge_trace_eq_half_scalar
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} [I.Boundaryless] [J.Boundaryless]
    {N M : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
    [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I N) (G : SmoothRiemannianMetric J M)
    (hdim : Module.finrank ℝ E = 3) (O : TopologicalSpace.Opens ℝ)
    (φ : N × O → M) (hφ : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J ∞ φ)
    (hprod : localPullMetric G φ hφ = g.prod ((euclideanMetric (E := ℝ)).restrictOpen O))
    (q : N × O) (b : Fin 4 → TangentSpace J (φ q))
    (hON : ∀ i j, G.inner (φ q) (b i) (b j) = if i = j then 1 else 0)
    (hnormal : mfderiv (I.prod 𝓘(ℝ, ℝ)) J φ q (0, 1) = b 0) :
    (pointwiseHorizontalHodgeMatrix G (φ q) (fun i => b i.succ)).trace =
      metricScalarAt G (φ q) / 2 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨C,hC,hpush⟩ := exists_horizontal_factor_basis_of_adapted_frame g G hdim O φ hφ
    hprod q b hON hnormal
  have hm := pointwiseHorizontalHodgeMatrix_localPullMetric G φ hφ q
    (fun i => (C i, (0 : ℝ)))
  simp only [hpush] at hm
  have ht := DifferentialGeometry.Geometry.Curvature.trace_traceNormalizedCurvatureOperatorMatrixAt
    g q.1 C hC
  change ((2 : ℝ) • curvatureOperatorMatrixAt q.1 C
    (metricAlgebraicCurvatureTensorAt g q.1)).trace = metricScalarAt g q.1 at ht
  rw [Matrix.trace_smul,smul_eq_mul] at ht
  rw [← hm,hprod,pointwiseHorizontalHodgeMatrix_product_horizontal,
    pointwiseHorizontalHodgeMatrix_eq_signed_conjugate,
    Matrix.trace_mul_comm _ horizontalHodgeOrderChange,← Matrix.mul_assoc,
    horizontalHodgeOrderChange_orthogonal,Matrix.one_mul]
  rw [← metricScalarAt_localPull G φ hφ q,hprod,metricScalarAt_productMetric,
    metricScalarAt_eq_zero_of_finrank_le_one
      ((euclideanMetric (E := ℝ)).restrictOpen O) (by simp),add_zero]
  linarith only [ht]

universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

set_option backward.isDefEq.respectTransparency true in
/-- The matrices of any converging adapted-frame sequence have trace one half
when taken at the scalar-one center of its split smooth limit. -/
theorem CenteredPotentialLine.center_sectional_limit_trace
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (v : ℕ → ScalarSectionalFrame g f) {D : Matrix (Fin 3) (Fin 3) ℝ}
    (hD : Tendsto (fun n => (v n).matrix) atTop (𝓝 D))
    (hf : Tendsto (fun n => f (v n).center) atTop atTop) {h r R : ℝ} (hh : 0 < h)
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (v n).scalar_pos)
      (fun n => (v n).center) (-h) h (by linarith) r R) (L : CenteredPotentialLine hn c) :
    D.trace = 1/2 := by
  have h₀ : (0 : ℝ) ∈ Ioo (-L.a) L.a := ⟨by linarith [L.a_pos],L.a_pos⟩
  have hJ : Ioo (-L.a) L.a ⊆ (RealTimeInterval.closed (-h) h (by linarith)).regular := by
    intro t ht
    change -h < t ∧ t < h
    constructor <;> linarith [L.le_chart,ht.1,ht.2]
  obtain ⟨hd,U,O,p,z,φ,hφ,F,_,hc,_,hprod,hv⟩ :=
    exists_threeFactor_patch_of_common_parallel_normal c.flow c.solution hdim h₀ hJ
      c.domain.basepoint L.open_U L.center L.V L.unit L.parallel L.dual
  let P := perpSpace (c.flow.family.metric 0) c.domain.basepoint (L.V c.domain.basepoint)
  let J := perpModel (c.flow.family.metric 0) c.domain.basepoint (L.V c.domain.basepoint)
  let : J.Boundaryless := ⟨by ext k; exact ⟨fun _ => trivial,fun _ => ⟨k,rfl⟩⟩⟩
  obtain ⟨b,hb,horth,hmat⟩ := L.center_hodge_eq_at (E := E) (M := M) hn v hD hf hh c (φ (p,z)) hc
  have hs : metricScalarAt (c.flow.family.metric 0) (φ (p,z)) = 1 := by
    rw [hc]
    exact c.scalar_basepoint_eq_one hn (fun n => (v n).scalar_pos) ⟨by linarith,hh.le⟩
  have he := horizontalHodge_trace_eq_half_scalar
    (E := P) (I := J) (J := 𝓘(ℝ, E)) (N := U) (M := c.domain.M) (F.family.metric 0)
    (c.flow.family.metric 0) hd O φ hφ (hprod 0 h₀) (p,z) b horth ((hv p z).trans hb.symm)
  calc
    D.trace = _ := (congrArg Matrix.trace hmat).symm
    _ = _ := he
    _ = _ := congrArg (fun z : ℝ => z / 2) hs

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every limiting normalized horizontal sectional matrix on a four-dimensional
zero-AVR model has trace one half and is positive semidefinite. -/
theorem horizontalSectionalLimit_trace_and_posSemidef
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B ∈ horizontalSectionalLimits g f) :
    B.trace = 1/2 ∧ B.PosSemidef := by
  refine ⟨?_,horizontalSectionalLimits_posSemidef hn hdim hzero κ hcompare hreg hexclude hvol hB⟩
  obtain ⟨v,hf,hq,hA⟩ := mem_sectionalClusterSet_iff.mp hB
  obtain ⟨_,_,_,_,_,_,hh,_,_,_,c,L,_⟩ := exists_nonnegativeThreeFactorPatch_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol (fun n => (v n).center) hf hq
  exact L.center_sectional_limit_trace hn hdim v hA hf hh c

end RicciFlow.VolumeDichotomy
