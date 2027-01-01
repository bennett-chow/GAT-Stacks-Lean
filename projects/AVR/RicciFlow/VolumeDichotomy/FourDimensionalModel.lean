import RicciFlow.VolumeDichotomy.RecoveredFactor
import RicciFlow.VolumeDichotomy.RoundFlatCurvature
import DifferentialGeometry.Geometry.Metric.Euclidean

/-! # The four-dimensional time-zero model from the recovered three-factor

The fixed cylinder isometry on the universal cover is extended by the identity
on the additional line. The line metrics in `roundFlatMetric` are rescaled so
that a single overall scale multiplies precisely the round-surface factor.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Riemannian.Topology DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by norm_num [finrank_euclideanSpace_fin]⟩
local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
local instance : TopologicalSpace F.M := F.topology
local instance : ChartedSpace H F.M := F.charted
local instance : IsManifold I ∞ F.M := F.smooth
local instance : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance : T2Space F.M := F.t2
local instance : SigmaCompactSpace F.M := F.sigmaCompact
local instance : Inhabited F.M := ⟨F.basepoint⟩
local instance : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance : SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

/-- The actual time-zero lifted three-factor, with any additional flat line,
is globally isometric through a diffeomorphism to a scaled round two-sphere
with two line factors. No extra curvature or rigidity input is used. -/
theorem roundFlat_of_recovered_rankOne (hdim : Module.finrank ℝ E = 3)
    (hconnected : ConnectedSpace F.M) (hc : ∀ t ≤ 0, MetricComplete (F.atTime (I := I) t))
    (hcone : ∀ t ≤ 0, PointedFlowNonnegativeCurvatureOperator (I := I) F t)
    (hslab : ∀ a b : ℝ, b ≤ 0 → ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : F.M,
      F.rmNormSq t x ≤ C)
    {κ : ℝ} (hk : 0 < κ) (hnc : PointedFlowNoncollapsedAllScales F κ)
    (x₀ : F.M) (hrank : Module.finrank ℝ (curvatureOperatorImageAt (F.S.base.metric 0) x₀
      (metricAlgebraicCurvatureTensorAt (F.S.base.metric 0) x₀)) = 1)
    (line : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ) :
    ∃ (c : ℝ) (hc : 0 < c),
      ∃ Ψ : ((SphereTwo × ℝ) × ℝ) ≃ₘ⟮((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ),
          I.prod 𝓘(ℝ, ℝ)⟯ ((UniversalCover F.M) × ℝ),
        ∀ (z : (SphereTwo × ℝ) × ℝ)
          (v w : TangentSpace (((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) z),
          ((UniversalCover.liftedMetric (I := I) (F.S.family.metric 0)).prod line).inner (Ψ z)
            (mfderiv (((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Ψ z v)
            (mfderiv (((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Ψ z w) =
          (scaleMetric c hc (roundFlatMetric
            (scaleMetric c⁻¹ (inv_pos.mpr hc) (euclideanMetric (E := ℝ)))
            (scaleMetric c⁻¹ (inv_pos.mpr hc) line))).inner z v w := by
  obtain ⟨T, hT, Psi, hPsi⟩ :=
    roundCylinder_of_recovered_rankOne F hdim hconnected hc hcone hslab hk hnc x₀ hrank
  let Ψ := Psi.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  refine ⟨2 * T, by positivity, Ψ, ?_⟩
  rintro ⟨⟨x,s⟩,r⟩ ⟨⟨v,a⟩,b⟩ ⟨⟨w,d⟩,e⟩
  have hder (u : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) (x,s)) (b : ℝ) :
      mfderiv (((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Ψ ((x,s),r) (u,b) =
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x,s) u, b) := by
    simp only [Ψ, Diffeomorph.coe_prodCongr, Diffeomorph.coe_refl]
    rw [mfderiv_prodMap (Psi.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_id,
      mfderiv_id]
    rfl
  rw [SmoothRiemannianMetric.prod_inner, hder, hder]
  change (UniversalCover.liftedMetric (I := I) (F.S.family.metric 0)).inner (Psi (x,s))
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x,s) (v,a))
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x,s) (w,d)) + line.inner r b e = _
  rw [hPsi 0 le_rfl]
  simp only [sub_zero, scaleMetric_inner, roundFlatMetric, SmoothRiemannianMetric.prod_inner,
    euclideanMetric_inner]
  change 2 * T * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w +
    a * d + line.inner r b e = (2 * T) *
      (((roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w +
        (2 * T)⁻¹ * (d * a)) + (2 * T)⁻¹ * line.inner r b e)
  field_simp
end RicciFlow.VolumeDichotomy
