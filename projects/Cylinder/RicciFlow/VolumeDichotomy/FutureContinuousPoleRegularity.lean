/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedLimitPoleRegularity
import RicciFlow.VolumeDichotomy.FutureContinuousPublishedInputs

/-! Arbitrary-pole regularity for genuine uniformly Nash-noncollapsed closed
limits which retain an actual Gaussian metric-flow line. The only published
inputs are the explicitly named general tangent structure, regular-chart
existence, CMZ pointed comparison and Carrillo--Ni shrinker volume theorem.
The actual good times, source realizations, reference balls, kernel masses,
reference distance, target Ricci sign and Gaussian contradiction are produced
by the checked geometric/kernel adapters. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Pointwise engine using actual tangent and reference-chart data. No global
unrestricted published tangent or reference-chart statement is assumed. -/
theorem closedLimit_interior_pole_regular_of_tangent_and_reference
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [ConnectedSpace N] [CompactSpace N]
    (hdim : Module.finrank ℝ E = 4)
    {h : ℝ} (hh : 0 ≤ h) (L₀ L : ℝ) (Q : MetricFlowPair.{u} (Iic h))
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)
    (hNash : P.AllPoleNashLower L) (hfull : Q.times = Iic h)
    (line : InteriorGaussianSplit (closedLimitStrictPast Q hfull))
    (hF : (closedLimitStrictPast Q hfull).IsHConcentrated (bamlerHn 4))
    (hint : ∀ t, (closedLimitStrictPast Q hfull).IsIntrinsicAt t)
    (hgood : ∀ᵐ t : ℝ, ∀ ht : t < h,
      ∀ x : (closedLimitStrictPast Q hfull).Slice ⟨t,ht⟩,
        (closedLimitStrictPast Q hfull).HasLocalDimension ⟨⟨t,ht⟩,x⟩ 4)
    (hRic : ∀ φ : (closedLimitStrictPast Q hfull).RegularChart,
      ∀ t ∈ φ.openTimes, ∀ x, ∀ v : TangentSpace (𝓡 φ.dim) x,
        0 ≤ ricciTensor (φ.metric t) x v v)
    (hCMZ : CMZInteriorRescalingStatement (E := E) (N := N))
    (hCN : CarrilloNiFourDimensionalStatement.{u})
    {b : ℝ} (hb : b < h)
    (z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩)
    (D : ClosedLimitTangentGeometry (E := E) (N := N) Q hfull hb z)
    (hex : ∃ φ : (closedLimitStrictPast Q hfull).RegularChart,
      φ.dim = 4 ∧ b ∈ φ.openTimes ∧ Nonempty φ.Carrier) :
    Q.flow.IsRegularPoint (closedLimitInteriorPole Q hfull hb z) := by
  let : ∀ n, NeZero (D.scale n) := D.scale_nonzero
  obtain ⟨S⟩ := exists_selectedInteriorTangentSlices Q hfull hb z D.tangent D.all_times
    D.scale D.scale_tendsto D.isTangent hgood
  let poleLine := line.atInteriorTime hb
  have hHpole := interiorPastFlow_concentrated (closedLimitStrictPast Q hfull) hF hb
  have hmetric := poleLine.tangent_metricRegular_all_negative_slices z D.tangent D.scale
    hHpole D.isTangent 4 D.spatial_covers D.soliton
    ⟨S.time,S.mem_times none⟩ S.negative
  obtain ⟨R₀⟩ := D.shrinking_slice ⟨S.time,S.mem_times none⟩ S.negative hmetric
  have hregular := D.regular_spacetime ⟨S.time,S.mem_times none⟩ S.negative
  obtain ⟨C⟩ := hCMZ hdim hh L₀ L Q P hNash hfull hb z D.tangent D.scale
    D.scale_nonzero D.scale_tendsto D.isTangent D.closed_presentation
    S.subseq S.strict S.correspondence {S.time} S.convergence S.negative S.mem_times
    (fun x => hregular x (hmetric x)) (S.normalized hint) R₀.toRiemannianSliceRealization
  obtain ⟨A⟩ := exists_interiorReferenceChart Q hfull hb hex
  apply D.gaussian_detects_regular ⟨S.time,S.mem_times none⟩ S.negative R₀
  exact S.shrinking_slice_isGaussian hint D.scale_tendsto hF hRic A R₀ C
    (hCN R₀.model R₀.potential R₀.sigma)


/-- Arbitrary-pole regularity with the published source category explicit. -/
theorem closedLimit_interior_pole_regular_of_future_continuous
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [ConnectedSpace N] [CompactSpace N]
    (hdim : Module.finrank ℝ E = 4)
    {h : ℝ} (hh : 0 ≤ h) (L₀ L : ℝ) (Q : MetricFlowPair.{u} (Iic h))
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)
    (hfuture : Q.flow.IsFutureContinuous)
    (hconcentrated : Q.flow.IsHConcentrated (bamlerHn 4))
    (hpole : Q.HasSingletonSlice h)
    (hNash : P.AllPoleNashLower L) (hfull : Q.times = Iic h)
    (line : InteriorGaussianSplit (closedLimitStrictPast Q hfull))
    (hint : ∀ t, (closedLimitStrictPast Q hfull).IsIntrinsicAt t)
    (hgood : ∀ᵐ t : ℝ, ∀ ht : t < h,
      ∀ x : (closedLimitStrictPast Q hfull).Slice ⟨t,ht⟩,
        (closedLimitStrictPast Q hfull).HasLocalDimension ⟨⟨t,ht⟩,x⟩ 4)
    (hRic : ∀ φ : (closedLimitStrictPast Q hfull).RegularChart,
      ∀ t ∈ φ.openTimes, ∀ x, ∀ v : TangentSpace (𝓡 φ.dim) x,
        0 ≤ ricciTensor (φ.metric t) x v v)
    (hgeometry : FutureContinuousClosedTangentGeometryStatement E N)
    (hcharts : FutureContinuousClosedLimitRegularSliceExistenceStatement E N)
    (hCMZ : CMZInteriorRescalingStatement (E := E) (N := N))
    (hCN : CarrilloNiFourDimensionalStatement.{u})
    {b : ℝ} (hb : b < h)
    (z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩) :
    Q.flow.IsRegularPoint (closedLimitInteriorPole Q hfull hb z) := by
  obtain ⟨D⟩ := hgeometry hdim hh L₀ Q hfuture hconcentrated hpole ⟨P⟩ hfull hb z
  have hF : (closedLimitStrictPast Q hfull).IsHConcentrated (bamlerHn 4) :=
    Bamler.MetricFlow.IsHConcentrated.restrict Q.flow hconcentrated _
  have hex := hcharts hdim hh L₀ Q hfuture hconcentrated hpole ⟨P⟩ hfull hb
  exact closedLimit_interior_pole_regular_of_tangent_and_reference hdim hh L₀ L Q P
    hNash hfull line hF hint hgood hRic hCMZ hCN hb z D hex

end RicciFlow.VolumeDichotomy
