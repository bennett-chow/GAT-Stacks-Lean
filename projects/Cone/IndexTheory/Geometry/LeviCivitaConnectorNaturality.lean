import DifferentialGeometry.Geometry.Connection.Connector
import DifferentialGeometry.Geometry.Connection.LeviCivita.AlongCurve
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.PullbackLocalIso
import DifferentialGeometry.Topology.Manifold.CurveExtension

/-! # Levi–Civita connector naturality under actual local isometries -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology
namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

private theorem leviCivita_connector_curve
    (g : SmoothRiemannianMetric I M) (η : ℝ → TangentBundle I M)
    (hη : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ η) (t : ℝ) :
    (LeviCivita g).connector (η t)
      (mfderiv 𝓘(ℝ, ℝ) I.tangent η t ((NormedSpace.fromTangentSpace t).symm 1)) =
      covDerivAlong g (fun s => (η s).proj) (fun s => (η s).snd) t := by
  have hZ : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun s => (⟨(η s).proj, (η s).snd⟩ : TangentBundle I M)) t :=
    hη.mdifferentiable (by simp) t
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => (η s).proj) t :=
    ((contMDiff_proj (TangentSpace I)).comp hη).mdifferentiable (by simp) t
  have hc := (LeviCivita g).connector_mfderivWithin_curve
    (γ := fun s => (η s).proj) (Z := fun s => (η s).snd) (J := univ)
    hZ.mdifferentiableWithinAt
  rw [mfderivWithin_univ] at hc
  exact hc.trans (derivAlongWithin_leviCivita_eq_covDerivAlong g _ _
    (by simp) hγ BoundarylessManifold.isInteriorPoint)

private theorem leviCivita_connector_map_curve
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M → N} (hf : IsLocalDiffeomorph I J ∞ f)
    (hmetric : ∀ x (v w : TangentSpace I x),
      g.inner x v w = h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w))
    (η : ℝ → TangentBundle I M) (hη : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ η) (t : ℝ) :
    mfderiv I J f (η t).proj ((LeviCivita g).connector (η t)
      (mfderiv 𝓘(ℝ, ℝ) I.tangent η t ((NormedSpace.fromTangentSpace t).symm 1))) =
      (LeviCivita h).connector (tangentMap I J f (η t))
        (mfderiv I.tangent J.tangent (tangentMap I J f) (η t)
          (mfderiv 𝓘(ℝ, ℝ) I.tangent η t ((NormedSpace.fromTangentSpace t).symm 1))) := by
  have hT : ContMDiff I.tangent J.tangent ∞ (tangentMap I J f) :=
    hf.contMDiff.contMDiff_tangentMap (by simp)
  have hTη := hT.comp hη
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun s => (η s).proj) :=
    (contMDiff_proj (TangentSpace I)).comp hη
  have hV : DifferentiableAt ℝ
      (chartRepAt (I := I) (fun s => (η s).proj) (fun s => (η s).snd) t) t :=
    (mdifferentiableAt_tangentField_iff.mp (hη.mdifferentiable (by simp) t)).2
  have hnat := covDerivAlong_map_localIso g h hf hmetric
    (fun s => (η s).proj) (fun s => (η s).snd) t hγ.contMDiffAt hV
  have hchain := mfderiv_comp_apply t
    (hT.mdifferentiable (by simp) (η t)) (hη.mdifferentiable (by simp) t)
    ((NormedSpace.fromTangentSpace t).symm 1)
  rw [leviCivita_connector_curve g η hη, ← hchain]
  exact hnat.trans (leviCivita_connector_curve h (tangentMap I J f ∘ η) hTη t).symm

/-- The actual differential of a local isometry intertwines the two actual
Levi–Civita connectors on the tangent bundles. -/
theorem leviCivita_connector_map_localIsometry
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M → N} (hf : IsLocalDiffeomorph I J ∞ f)
    (hmetric : ∀ x (v w : TangentSpace I x),
      g.inner x v w = h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w))
    (z : TangentBundle I M) (U : TangentSpace I.tangent z) :
    mfderiv I J f z.proj ((LeviCivita g).connector z U) =
      (LeviCivita h).connector (tangentMap I J f z)
        (mfderiv I.tangent J.tangent (tangentMap I J f) z U) := by
  obtain ⟨η, hη, _, hvel⟩ := exists_contMDiff_curve_with_velocity_range_subset
    (I := I.tangent) (x := z) BoundarylessManifold.isInteriorPoint U
    (show (univ : Set (TangentBundle I M)) ∈ 𝓝 z from univ_mem)
  let L : TangentBundle I.tangent (TangentBundle I M) → F := fun w =>
    mfderiv I J f w.proj.proj ((LeviCivita g).connector w.proj w.snd)
  let R : TangentBundle I.tangent (TangentBundle I M) → F := fun w =>
    (LeviCivita h).connector (tangentMap I J f w.proj)
      (mfderiv I.tangent J.tangent (tangentMap I J f) w.proj w.snd)
  have hc : L ⟨η 0, mfderiv 𝓘(ℝ, ℝ) I.tangent η 0
      ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)⟩ =
      R ⟨η 0, mfderiv 𝓘(ℝ, ℝ) I.tangent η 0
        ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)⟩ :=
    leviCivita_connector_map_curve g h hf hmetric η hη 0
  change L ⟨z, U⟩ = R ⟨z, U⟩
  rw [← hvel]
  exact hc

end IndexTheory
