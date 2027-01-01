/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSplitSurface
import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.TraceCorollaries
import DifferentialGeometry.Geometry.Curvature.DimensionThree.LeastEigenvalueNullPlane
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorEigenvalues
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm

/-! # Rank-one rigidity after recovery of the complete ancient three-factor -/

noncomputable section
namespace RicciFlow.VolumeDichotomy
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open Bundle
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private local instance rankLimitSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by norm_num [finrank_euclideanSpace_fin]⟩

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance rankLimitBaseTopology : TopologicalSpace F.M := F.topology
local instance rankLimitBaseCharted : ChartedSpace H F.M := F.charted
local instance rankLimitBaseSmooth : IsManifold I ∞ F.M := F.smooth
local instance rankLimitBaseC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance rankLimitBaseT2 : T2Space F.M := F.t2
local instance rankLimitBaseSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance rankLimitBaseInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance rankLimitBaseLocallyPathConnected : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance rankLimitBaseSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

omit [I.Boundaryless] in
private theorem cone_at {t : ℝ}
    (h : PointedFlowNonnegativeCurvatureOperator (I := I) F t) (x : F.M) :
    metricAlgebraicCurvatureTensorAt (F.S.base.metric t) x ∈
      algebraicCurvatureOperatorNonnegativeCone := by
  apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
  intro n c v w
  simpa only [algebraicCurvatureOperatorQuadraticEval, metricAlgebraicCurvatureTensorAt,
    tensor04StandardAt, SolutionFamily.rm04, metricRm04_apply] using h x n c v w

/-- Scalar upper bounds on the last compact slab propagate to the entire past
by Hamilton’s ancient trace Harnack inequality. Curvature input is slabwise. -/
theorem recoveredFactor_scalarBound (hdim : Module.finrank ℝ E = 3)
    (hc : ∀ t ≤ 0, MetricComplete (F.atTime (I := I) t))
    (hcone : ∀ t ≤ 0, PointedFlowNonnegativeCurvatureOperator (I := I) F t)
    (hslab : ∀ a b : ℝ, b ≤ 0 → ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : F.M,
      F.rmNormSq t x ≤ C) :
    ∃ C : ℝ, PointedFlowScalarBounded F C := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨K, hK⟩ := hslab (-1) 0 le_rfl
  have hlate (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 0) (x : F.M) :
      F.S.scalar t x ≤ (Module.finrank ℝ E : ℝ)^2 * Real.sqrt K := by
    have hb := (le_abs_self _).trans (scalar_abs_le_rm (F.S.base.metric t) x)
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hK t ht x)) (sq_nonneg _))
  refine ⟨(Module.finrank ℝ E : ℝ)^2 * Real.sqrt K, ?_⟩
  intro t ht x
  change t ≤ 0 at ht
  have hnon := sqrt_metricRm_normSq_le_finrank_sq_mul_scalar (F.S.base.metric t) x
    (cone_at F (hcone t ht) x)
  change 0 ≤ metricScalarAt (F.S.base.metric t) x ∧ _
  constructor
  · rw [hdim] at hnon
    norm_num at hnon
    exact nonneg_of_mul_nonneg_right ((Real.sqrt_nonneg _).trans hnon) (by norm_num : (0:ℝ) < 9)
  · by_cases h : -1 ≤ t
    · exact hlate t ⟨h, ht⟩ x
    have hmon := hamilton_ancient_scalar_monotoneOn F.S F.isSolution
      (fun t ht => ⟨MetricComplete.complete _ (hc t (le_of_lt ht))⟩)
      (fun a b hab => by
        by_cases hab' : a ≤ b
        · exact hslab a b (le_of_lt (hab ⟨hab', le_rfl⟩))
        · exact ⟨0, fun t ht => (hab' (ht.1.trans ht.2)).elim⟩)
      (fun t ht z => cone_at F (hcone t (le_of_lt ht)) z)
      (a := t) (b := -1) (fun s hs => lt_of_le_of_lt hs (by norm_num : (-1:ℝ) < 0)) x
    have hle : t ≤ -1 := le_of_lt (lt_of_not_ge h)
    exact (hmon ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle).trans (hlate _ ⟨le_rfl, by norm_num⟩ x)

/-- On a recovered ordinary ancient three-flow with complete slices, slabwise
bounded curvature, nonnegative operator and spatial noncollapse, rank one at a
single terminal point gives one fixed round-cylinder cover at every past time. -/
theorem roundCylinder_of_recovered_rankOne (hdim : Module.finrank ℝ E = 3)
    (hconnected : ConnectedSpace F.M) (hc : ∀ t ≤ 0, MetricComplete (F.atTime (I := I) t))
    (hcone : ∀ t ≤ 0, PointedFlowNonnegativeCurvatureOperator (I := I) F t)
    (hslab : ∀ a b : ℝ, b ≤ 0 → ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : F.M,
      F.rmNormSq t x ≤ C)
    {κ : ℝ} (hk : 0 < κ) (hnc : PointedFlowNoncollapsedAllScales F κ)
    (x₀ : F.M) (hrank : Module.finrank ℝ (curvatureOperatorImageAt (F.S.base.metric 0) x₀
      (metricAlgebraicCurvatureTensorAt (F.S.base.metric 0) x₀)) = 1) :
    ∃ T : ℝ, 0 < T ∧
      ∃ Psi : (SphereTwo × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
        ∀ (t : ℝ), t ≤ 0 → ∀ (x : SphereTwo) (s : ℝ)
          (v w : TangentSpace (𝓡 2) x) (a c : ℝ),
          (UniversalCover.liftedMetric (I := I) (F.S.family.metric t)).inner (Psi (x, s))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (v, a))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (w, c)) =
            (2 * (T - t)) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
              x v w + a * c := by
  let g := F.S.base.metric 0
  let R := metricAlgebraicCurvatureTensorAt g x₀
  have hR : R ∈ algebraicCurvatureOperatorNonnegativeCone := cone_at F (hcone 0 le_rfl) x₀
  have hd : Module.finrank ℝ (TangentSpace I x₀) = 3 := hdim
  obtain ⟨e, he⟩ := exists_orthonormalBasisAt g x₀ hd
  have hz := (traceNormalizedCurvatureOperatorMatrixAt_eigenvalues_of_image_finrank_eq_one
    g x₀ e he R hR hrank).2.2
  have hleast := traceNormalizedCurvatureOperatorMatrixAt_least_eigenvalue g x₀ e he R
  obtain ⟨v, w, hplane, hnull⟩ := exists_null_plane_of_leastCurvatureOperatorEigenvalueAt_eq_zero
    g x₀ hdim (by change leastCurvatureOperatorEigenvalueAt g x₀ R = 0; linarith)
  have hpos := metricScalarAt_pos_of_mem_nonnegativeCone_of_curvatureOperator_rank_one
    hdim g x₀ hR hrank
  have hF : IsAncientKappaSolution κ F :=
    ⟨hk, rfl, rfl, hconnected, hc, hcone, recoveredFactor_scalarBound F hdim hc hcone hslab, hnc,
      pointedFlowNotFlat_of_scalar_ne_zero F (t := 0) (by simp) x₀ hpos.ne'⟩
  exact ancientKappa_null_plane_fixed_round_cylinder F hF hdim 0 le_rfl x₀ v w hplane hnull

end RicciFlow.VolumeDichotomy
