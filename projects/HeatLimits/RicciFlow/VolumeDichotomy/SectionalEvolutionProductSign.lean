import RicciFlow.VolumeDichotomy.CenteredPotentialLine
import RicciFlow.VolumeDichotomy.SectionalEvolutionFactorFrames
import RicciFlow.VolumeDichotomy.SectionalMinimumInFactor

/-! Generic local product assembly for the normalized minimum principle.
Keeping the two model spaces abstract avoids normalizing a concrete perpendicular
subspace inside each curvature-operator application. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Convex DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} [I.Boundaryless] [J.Boundaryless]
  {N M : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]

/-- Realizing the actual horizontal Hodge matrices in one cluster set is enough
to apply the genuine three-factor Rayleigh PDE minimum principle. -/
theorem nonnegative_of_product_chart_realizations
    {α β : ℝ} (h0 : (0 : ℝ) ∈ Ioo α β)
    (S : SolutionOn (I := I) (M := N) (RealTimeInterval.openInterval α β 0 h0))
    (hS : IsSolutionOn S) (hdim : Module.finrank ℝ E = 3)
    (G : ℝ → SmoothRiemannianMetric J M) (O : TopologicalSpace.Opens ℝ)
    (φ : N × O → M) (hφ : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J ∞ φ)
    (hprod : ∀ t ∈ Ioo α β,
      localPullMetric (G t) φ hφ = (S.family.metric t).prod
        ((euclideanMetric (E := ℝ)).restrictOpen O))
    (V : ∀ y : M, TangentSpace J y)
    (hvert : ∀ y z, mfderiv (I.prod 𝓘(ℝ, ℝ)) J φ (y,z) (0,1) = V (φ (y,z)))
    (p : N) (z : O) (x : M) (hcenter : φ (p,z) = x)
    {U : Set M} (himage : range φ ⊆ U)
    (L : Set (Matrix (Fin 3) (Fin 3) ℝ)) (D : Matrix (Fin 3) (Fin 3) ℝ)
    (hmin : ∀ A ∈ L, 2 * minimumRayleighQuotient3 D ≤ 2 * minimumRayleighQuotient3 A)
    (hunit : metricScalarAt (G 0) x = 1)
    (hanchor : ∀ y : M, y = x → ∃ b : Fin 4 → TangentSpace J y,
      b 0 = V y ∧ (∀ i j, (G 0).inner y (b i) (b j) = if i = j then 1 else 0) ∧
      pointwiseHorizontalHodgeMatrix (G 0) y (fun i => b i.succ) = D)
    (hreal : ∀ t ∈ Ioo α β, ∀ y ∈ U, 0 < metricScalarAt (G t) y →
      ∃ b : Fin 4 → TangentSpace J y,
        b 0 = V y ∧ (∀ i j, (G t).inner y (b i) (b j) = if i = j then 1 else 0) ∧
        (metricScalarAt (G t) y)⁻¹ •
          pointwiseHorizontalHodgeMatrix (G t) y (fun i => b i.succ) ∈ L) :
    0 ≤ 2 * minimumRayleighQuotient3 D := by
  have hscalar0 := scalar_eq_of_flat_line_chart (S.family.metric 0) (G 0)
    O φ hφ (hprod 0 h0) (p,z)
  have hunitS : metricScalarAt (S.family.metric 0) p = 1 :=
    hscalar0.symm.trans ((congrArg (metricScalarAt (G 0)) hcenter).trans hunit)
  have htouch : leastCurvatureOperatorEigenvalueAt (S.family.metric 0) p
      (metricAlgebraicCurvatureTensorAt (S.family.metric 0) p) = minimumRayleighQuotient3 D := by
    obtain ⟨b, hbfirst, hbON, hbmatrix⟩ := hanchor (φ (p,z)) hcenter
    have he := minimumRayleigh_adapted_frame_eq_threeFactor_least
      (S.family.metric 0) (G 0) hdim O φ hφ (hprod 0 h0) (p,z)
      b hbON ((hvert p z).trans hbfirst.symm)
    exact he.symm.trans (congrArg minimumRayleighQuotient3 hbmatrix)
  apply nonnegative_of_realized_threeFactor_minimum h0 S hS hdim p L D hmin hunitS htouch
  intro t ht y hy
  have hs := scalar_eq_of_flat_line_chart (S.family.metric t) (G t) O φ hφ (hprod t ht) (y,z)
  have hpos : 0 < metricScalarAt (G t) (φ (y,z)) := hs.symm ▸ hy
  obtain ⟨b, hbfirst, hbON, hB⟩ := hreal t ht (φ (y,z)) (himage (mem_range_self _)) hpos
  refine ⟨pointwiseHorizontalHodgeMatrix (G t) (φ (y,z)) (fun i => b i.succ), ?_, ?_⟩
  · simpa only [hs] using hB
  · exact minimumRayleigh_adapted_frame_eq_threeFactor_least
      (S.family.metric t) (G t) hdim O φ hφ (hprod t ht) (y,z)
      b hbON ((hvert y z).trans hbfirst.symm)

end RicciFlow.VolumeDichotomy
