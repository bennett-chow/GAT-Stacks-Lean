/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.ContractionMeasure

/-! A measurable fixed-center contraction that agrees at every time for almost every endpoint. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Geometry.Curvature Geometry.Riemannian.Exponential
  Geometry.Riemannian.Geodesic Geometry.Riemannian.CovariantDerivativeAlong
  Geometry.Riemannian.Variation Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


private local instance : MeasurableSpace (TangentBundle I M) := borel _
private local instance : BorelSpace (TangentBundle I M) := ⟨rfl⟩

/-- For each fixed center, the minimizing contraction has a jointly Borel
representative with one common exceptional set of endpoints for every time. -/
theorem exists_measurable_radial_minJoin (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g)
    (o : M) : ∃ Φ : M × ℝ → M, Measurable Φ ∧
      ∀ᵐ x ∂riemannianVolumeMeasure I M g, ∀ t : ℝ, Φ (x,t) = minJoin g hg o x t := by
  let : SecondCountableTopology M := by
    let : SecondCountableTopology H := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  let : SecondCountableTopology (TangentBundle I M) :=
    FiberBundle.secondCountableTopology_totalSpace
  let D := {v : TangentBundle I M | v.snd ∈ SegmentInt g hg v.proj}
  let F : D → M × M := fun v => (v.val.proj, expMapIntrinsic g hg v.val.proj v.val.snd)
  have hF : MeasurableEmbedding F := measurableEmbedding_exp_minimizingInterior g hg
  let : Nonempty D :=
    ⟨⟨⟨o,0⟩, 2, by norm_num, by simpa only [smul_zero] using segmentDom_zero g hg o⟩⟩
  let V : M → TangentBundle I M := fun x => (hF.invFun (o,x)).val
  have hV : Measurable V := (measurable_subtype_coe.comp hF.measurable_invFun).comp
    (measurable_const.prodMk measurable_id)
  let P : TangentBundle I M × ℝ → M := fun z => expMapIntrinsic g hg z.1.proj (z.2 • z.1.snd)
  have hP : Continuous P := (intrinsicExp_smooth g hg).continuous.comp
    (Geometry.continuous_tangent_smul continuous_snd continuous_fst)
  refine ⟨fun z => P (V z.1,z.2), hP.measurable.comp
    ((hV.comp measurable_fst).prodMk measurable_snd), ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (segmentCutLocusCandidate_volume_zero g hg o)]
    with x hx
  have hx' : x ∈ (expMapIntrinsic g hg o) '' SegmentInt g hg o := by
    simpa only [segmentCutLocusCandidate, mem_compl_iff, not_not] using hx
  obtain ⟨v, hv, rfl⟩ := hx'
  have hVeq : V (expMapIntrinsic g hg o v) = ⟨o,v⟩ :=
    congrArg Subtype.val (hF.leftInverse_invFun (⟨⟨o,v⟩,hv⟩ : D))
  intro t
  rw [hVeq, minJoin_exp_eq_of_mem_segmentInt g hg o hv]
  exact intrinsicGeodesic_smul g hg o v t

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
