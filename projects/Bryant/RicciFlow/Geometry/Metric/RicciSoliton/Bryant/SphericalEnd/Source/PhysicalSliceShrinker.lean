/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.LocalShrinkerDescent
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RegularSolitonTensor
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalRadiusAtlas
import RicciFlow.Geometry.Metric.OpenDistanceEmbedding
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Coordinates

/-! # The global soliton potential on a smooth covered slice of a physical tangent

One density on the entire slice fixes the constants of the logarithmic potentials
on every overlap. The proof transports the original limiting Ricci and Hessian
equations through the distance marking. It needs no joint-in-time choice of marking.
-/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open RicciFlow.Geometry
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u v
namespace BryantBlueprint.PhysicalSourceSlabs
open SphericalEnd
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "V" => ofConjugateHeatFlowSupport μ
variable {E : EntropyFlatTangent S (ofConjugateHeatFlowSupport μ)}
  {B : PhysicalSourceSlabs E.toPhysicalTangentSequence}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)

/-- A nonempty convergence chart inherits the physical dimension of its closed stages. -/
theorem RadiusAtlas.chart_dim_four (i : D.chartIndex) (s : (D.chart i).lim.times)
    (hs : (s : ℝ) < 0) (y : (D.chart i).lim.Carrier) : (D.chart i).lim.dim = 4 := by
  let K := D.chart i
  obtain ⟨n,hn,_,hD⟩ := K.eventually_embedding.exists
  have hd := (B.supportedChart_pullMetric (D.index n) (K.chart n) ⟨s,hn s.2⟩ hs
    (K.toCarrier n y)).1
  have h := ((hD y).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq
  change Module.finrank ℝ (Euc K.lim.dim) = Module.finrank ℝ (Euc (K.chart n).dim) at h
  simpa only [finrank_euclideanSpace_fin,hd,K] using h

variable {Y H : Type*} {N : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NeZero (Module.finrank ℝ Y)] [TopologicalSpace H] {I : ModelWithCorners ℝ Y H}
  [I.Boundaryless] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [SigmaCompactSpace N] (g : SmoothRiemannianMetric I N) (t : Iio (0 : ℝ))
  (e : (ofConjugateHeatFlowSupport μ).flow.Slice
    ⟨t, mem_Iic.mpr (mem_Iio.mp t.2).le⟩ ≃ₜ N)
  (he : ∀ x y, edist x y = riemannianEDistOf g (e x) (e y))

private def slicePotential : N → ℝ :=
  perelmanPotential 4 (-(t : ℝ)) (fun y =>
    nonterminalDensity ordConnected_Iic (V).conjugate
      ⟨⟨t, mem_Iic.mpr (mem_Iio.mp t.2).le⟩,e.symm y⟩)

include he in
private theorem chart_shrinker_marking (i : D.chartIndex)
    (ht : (t : ℝ) ∈ interior (D.chart i).lim.times)
    (x : (D.chart i).lim.Carrier) :
    let φ := (D.chart i).lim
    let χ := e ∘ φ.slice ⟨t,interior_subset ht⟩
    ∃ hχ : IsLocalDiffeomorph (𝓡 φ.dim) I ∞ χ, localPullMetric g χ hχ = φ.metric t ∧
      ∃ hk : ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ (slicePotential t e ∘ χ),
        gradientRicciSoliton (φ.metric t) ⟨slicePotential t e ∘ χ,hk⟩ (1 / (-(t : ℝ))) := by
  let φ := (D.chart i).lim
  let s : φ.times := ⟨t,interior_subset ht⟩
  let χ := e ∘ φ.slice s
  have hd : φ.dim = 4 := D.chart_dim_four i s t.2 x
  let : NeZero (Module.finrank ℝ (Euc φ.dim)) := ⟨by rw [finrank_euclideanSpace_fin,hd]; decide⟩
  have ha := isLeftAccumulationTime_of_Ioo_subset (show (t : ℝ)-1 < t by linarith)
    (fun r (hr : r ∈ Ioo ((t : ℝ)-1) t) => show r ∈ Iic (0:ℝ) from (hr.2.trans t.2).le)
  have ho := e.isOpenEmbedding.comp (φ.isOpenEmbedding_slice_of_leftAccumulation s ha)
  have hdist (y : φ.Carrier) : ∃ U ∈ 𝓝 y, ∀ v ∈ U, ∀ w ∈ U,
      riemannianEDistOf g (χ v) (χ w) = riemannianEDistOf (φ.metric t) v w := by
    obtain ⟨U,hU,h⟩ := φ.localIsometry s y
    exact ⟨U,hU,fun v hv w hw => (he _ _).symm.trans (h v hv w hw)⟩
  obtain ⟨_,hχ,hinner⟩ := localDiffeomorph_and_metric_of_open_distance_embedding
    (φ.metric t) g χ ho x hdist
  refine ⟨hχ,?_,?_⟩
  · exact SmoothRiemannianMetric.ext_inner (fun y v w => hinner y v w)
  · obtain ⟨hsm,hsol⟩ := E.gradientRicciSoliton_on_regular_chart B D.strictMono D.setting
      (D.chart i) ht t.2
    have hh : perelmanPotential φ.dim (-(t : ℝ)) (fun y => SmoothConvergence.pullFun φ id
        (nonterminalDensity ordConnected_Iic (V).conjugate) (t,y)) = slicePotential t e ∘ χ := by
      funext y
      have hs : (t : ℝ) ∈ φ.times := interior_subset ht
      simp only [slicePotential,perelmanPotential,Function.comp_apply,χ,
        SmoothConvergence.pullFun,id_eq,hd]
      rw [dite_eq_left hs]
      have hmark : e.symm ((⇑e ∘ φ.slice s) y) = φ.slice s y := e.symm_apply_apply _
      rw [hmark]
      rfl
    rw [← hh]
    exact ⟨hsm,hsol⟩

include he in
/-- The actual logarithmic distinguished density is one global smooth shrinker potential
at every time whose slice is covered by original four-dimensional convergence charts. -/
theorem RadiusAtlas.shrinker_on_smooth_slice
    (hcover : ∀ y : N, ∃ (i : D.chartIndex) (ht : (t : ℝ) ∈ interior (D.chart i).lim.times)
      (x : (D.chart i).lim.Carrier), e ((D.chart i).lim.slice ⟨t,interior_subset ht⟩ x) = y) :
    ∃ k : C^∞⟮I, N; ℝ⟯,
      (∀ y, k y = perelmanPotential 4 (-(t : ℝ)) (fun z : N =>
        nonterminalDensity ordConnected_Iic (V).conjugate
          ⟨⟨t, mem_Iic.mpr (mem_Iio.mp t.2).le⟩,e.symm z⟩) y) ∧
      gradientRicciSoliton g k (1 / (-(t : ℝ))) := by
  let k := slicePotential t e
  have hk : ContMDiff I 𝓘(ℝ) ∞ k := by
    intro y
    obtain ⟨i,ht,x,rfl⟩ := hcover y
    obtain ⟨hχ,_,hf,_⟩ := chart_shrinker_marking D g t e he i ht x
    exact (hχ x).contMDiffAt_of_comp hf.contMDiffAt
  refine ⟨⟨k,hk⟩,fun _ => rfl,?_⟩
  intro y v w
  obtain ⟨i,ht,x,rfl⟩ := hcover y
  obtain ⟨hχ,hg,hf,hsol⟩ := chart_shrinker_marking D g t e he i ht x
  exact soliton_equation_at_local_image (f := ⟨k,hk⟩) hsol hχ hg (fun _ => rfl) x v w

end BryantBlueprint.PhysicalSourceSlabs
