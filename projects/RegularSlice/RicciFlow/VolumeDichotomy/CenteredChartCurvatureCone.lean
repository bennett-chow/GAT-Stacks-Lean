/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SectionalLimitsNonnegative
import RicciFlow.VolumeDichotomy.FlatLineCurvatureCone

/-! # The full curvature-operator cone on the centered local product -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Convex DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
section Product
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} [I.Boundaryless] [J.Boundaryless]
  {N M : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]

private theorem product_cone_at_realized_point
    (g : SmoothRiemannianMetric I N) (G : SmoothRiemannianMetric J M)
    (hdim : Module.finrank ℝ E = 3) (O : TopologicalSpace.Opens ℝ)
    (φ : N × O → M) (hφ : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J ∞ φ)
    (hprod : localPullMetric G φ hφ = g.prod ((euclideanMetric (E := ℝ)).restrictOpen O))
    (V : ∀ y : M, TangentSpace J y)
    (hv : ∀ k z, mfderiv (I.prod 𝓘(ℝ, ℝ)) J φ (k,z) (0,1) = V (φ (k,z)))
    (p : N × O) (x : M) (he : φ p = x)
    (hpos : 0 < metricScalarAt G x)
    (hb : ∀ y, y = x → ∃ b : Fin 4 → TangentSpace J y,
      b 0 = V y ∧ (∀ i j, G.inner y (b i) (b j) = if i = j then 1 else 0) ∧
      ((metricScalarAt G y)⁻¹ •
        pointwiseHorizontalHodgeMatrix G y (fun i => b i.succ)).PosSemidef) :
    metricAlgebraicCurvatureTensorAt G x ∈ algebraicCurvatureOperatorNonnegativeCone := by
  obtain ⟨b, hfirst, hON, hmat⟩ := hb (φ p) he
  rw [← he] at hpos ⊢
  exact (full_curvature_cone_of_horizontal_matrix g G hdim O φ hφ hprod p b hON
    ((hv p.1 p.2).trans hfirst.symm) hpos hmat).2
end Product

open Set Filter Bundle Manifold MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Convex DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

set_option backward.isDefEq.respectTransparency true in
/-- At every positive-scalar point in the common line patch, all bivectors of the
four-dimensional tangent space have nonnegative curvature quadratic form. -/
theorem CenteredPotentialLine.curvatureOperator_nonnegative_of_scalar_pos
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (x : ℕ → M) {m h r R : ℝ} (hm : 0 < m) (hfloor : ∀ n, m ≤ metricScalarAt g (x n))
    (hh : 0 < h) (hsmall : h < m / 4) (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor n)))
      x (-h) h (by linarith) r R) (L : CenteredPotentialLine hn c)
    (hlim : ∀ A ∈ horizontalSectionalLimits g f, A.PosSemidef)
    {s : ℝ} (hs : s ∈ Ioo (-L.a) L.a) (y : c.domain.M) (hy : y ∈ L.U)
    (hpos : 0 < metricScalarAt (c.flow.base.metric s) y) :
    metricAlgebraicCurvatureTensorAt (c.flow.base.metric s) y ∈
      algebraicCurvatureOperatorNonnegativeCone := by
  have h0 : (0 : ℝ) ∈ Ioo (-L.a) L.a := ⟨by linarith [L.a_pos], L.a_pos⟩
  have hJ : Ioo (-L.a) L.a ⊆ (RealTimeInterval.closed (-h) h (by linarith)).regular := by
    intro t ht
    change -h < t ∧ t < h
    constructor <;> linarith [L.le_chart, ht.1, ht.2]
  have hreal (z : c.domain.M) (hz : z = y) := L.realized_hodge (E := E) (M := M)
    hn hdim x hm hfloor hh hsmall hf hq c hs z (hz ▸ hy) (hz ▸ hpos)
  obtain ⟨hdimP, K, O, p₀, z₀, φ, hφ, F, _hF, hcenter, _himage, hprod, hvert⟩ :=
    exists_threeFactor_patch_of_common_parallel_normal c.flow c.solution hdim h0 hJ
      y L.open_U hy L.V L.unit L.parallel L.dual
  let P := perpSpace (c.flow.family.metric 0) y (L.V y)
  let J := perpModel (c.flow.family.metric 0) y (L.V y)
  let _ : J.Boundaryless := ⟨by ext k; exact ⟨fun _ => trivial, fun _ => ⟨k,rfl⟩⟩⟩
  apply product_cone_at_realized_point (E := P) (F := E) (I := J) (J := 𝓘(ℝ, E))
    (N := K) (M := c.domain.M) (F.family.metric s) (c.flow.base.metric s) hdimP O φ hφ
    (hprod s hs) (fun z => L.V z) hvert (p₀,z₀) y hcenter hpos
  intro z hz
  obtain ⟨b,hb,hON,hA⟩ := hreal z hz
  exact ⟨b,hb,hON,hlim _ hA⟩

end RicciFlow.VolumeDichotomy
