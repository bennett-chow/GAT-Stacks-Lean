/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalInnerGeometry
import RicciFlow.VolumeDichotomy.UniformCurvatureTransfer
import RicciFlow.VolumeDichotomy.SpatialNoncollapseFromCharts
import RicciFlow.VolumeDichotomy.PotentialBalls
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! # Terminal comparison charts from classical smooth convergence

The inner closed ball has radius 3r/4. A scalar error smaller than r⁻²
there fits inside the scalar threshold 16r⁻² for the source ball of radius r/4.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}

namespace CandidateCanonicalLimitWitness
variable (W : CandidateCanonicalLimitWitness (N := N) g f hn o)

private theorem terminal_jets {K : Set M} (hK : IsCompact K) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, metricDerivNormSupOn K m (W.metricExtension 0 j 0) g g < δ := by
  have hwin : Icc (0:ℝ) 0 ⊆ (classicalSlab 0).carrier := by
    simp [classicalSlab_carrier]
  obtain ⟨n,hn'⟩ := W.metricExtension_converges 0 hK m hwin hδ
  filter_upwards [eventually_ge_atTop n] with j hj
  have h := (hn' j hj).2 0 ⟨le_rfl,le_rfl⟩
  change metricDerivNormSupOn K m (W.metricExtension 0 j 0)
    (canonicalMetricFamily g f 1 hn.1 hn.2.1 0) (canonicalMetricFamily g f 1 hn.1 hn.2.1 0) < δ at h
  simpa only [canonicalMetricFamily_zero] using h

/-- For each target ball all sufficiently late actual closed source rows
provide a comparison chart. The compact set and approximation tolerance are
chosen after the ball; they impose no restriction on the volume coefficient. -/
theorem eventually_terminal_scalar_comparison_chart (p : M) (r : ℝ) (hr : 0 < r)
    (hR : ∀ z ∈ riemannianBallOf (scalarCanonicalMetric hn 0) p r,
      metricScalarAt (scalarCanonicalMetric hn 0) z ≤ (r⁻¹) ^ 2) :
    ∀ᶠ i in atTop, Nonempty (SpatialScalarComparisonChart (scalarCanonicalMetric hn 0)
      (scaleMetric (W.source.scale i) (W.source.scale_pos i)
        (W.source.flow.family.metric (W.source.time i))) p r) := by
  simp only [scalarCanonicalMetric, canonicalMetricFamily_zero] at hR ⊢
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [W.source.dimension]; decide⟩
  let K := riemannianClosedBallOf g p (3*r/4)
  have hKr : K ⊆ riemannianBallOf g p r := fun _ hx =>
    hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))
  have hK : IsCompact K := by
    obtain ⟨A,_,hA⟩ := ball_subset_potential_sublevel hn p
    let R := max 1 r
    have hsub := hKr.trans ((riemannianBallOf_mono g p (le_max_right 1 r)).trans
      (hA R (le_max_left 1 r)))
    obtain ⟨C,hC,hout⟩ := mem_cocompact.mp
      ((normalizedGradientRicciSoliton_potential_tendsto_cocompact_atTop hn).eventually_gt_atTop
        (A * R^2))
    apply hC.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf g p _)
    intro z hz
    by_contra hc
    exact (not_lt_of_ge (show f z ≤ A * R^2 from hsub hz)) (hout hc)
  let ε := (r⁻¹) ^ 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  let G := fun j => W.metricExtension 0 j 0
  have hcurv := eventually_uniform_scalar_Rm_lt g (fun _ => g) (fun j _ => G j)
    (a := 0) (b := 0) le_rfl (g.contMDiff.comp contMDiff_snd).contMDiffOn hK
    (fun η hη => (W.terminal_jets hK 2 hη).mono fun _ hj _ _ => hj) hε
  have hz := W.terminal_jets hK 0 (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp
    (hz.and (hcurv.and (W.metricExtension_agrees_closed_source 0 hK)))
  let off := (W.tail 0).offset
  filter_upwards [eventually_ge_atTop (off+j₀)] with i hi
  let j := i-off
  have hj : j₀ ≤ j := by dsimp [j]; omega
  have heq : (W.tail 0).offset + j = i := by change off + (i-off) = i; omega
  obtain ⟨hjet,hscalar,U,hU,hKU,hmap,hm⟩ := hj₀ j hj
  rw [heq] at hmap hm
  let H := scaleMetric (W.source.scale i) (W.source.scale_pos i)
    (W.source.flow.family.metric (W.source.time i))
  have hsource x (hx : x ∈ U) (v w : TangentSpace 𝓘(ℝ, E) x) :
      (G j).inner x v w = H.inner (W.commonMaps i x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (W.commonMaps i) x v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (W.commonMaps i) x w) := by
    simpa only [zero_div, add_zero] using hm 0 x hx v w
  refine ⟨⟨W.commonMaps i,hK,hKU.trans hmap,?_,?_⟩⟩
  · intro x hx v
    rw [← hsource x (hKU hx) v v]
    have hdiff := metricDifference_abs_le (G j) g g x v v
    have hv := metric_inner_self_nonneg g x v
    rw [mul_assoc,Real.mul_self_sqrt hv] at hdiff
    have hjx := (derivNorm_le_sup hK (le_refl 0) (G j) g g hx).trans hjet.le
    have ha := abs_le.mp (hdiff.trans (mul_le_mul_of_nonneg_right hjx hv))
    constructor <;> linarith [ha.1,ha.2]
  · intro x hx
    let O : TopologicalSpace.Opens M := ⟨U,hU⟩
    rw [← metricScalarAt_eq_of_partialDiffeomorph_inner (G j) H (W.commonMaps i)
      O hmap hsource (hKU hx)]
    have ha := (hscalar 0 ⟨le_rfl,le_rfl⟩ x hx).1
    have hb := hR x (hKr hx)
    have hc : ((r/4)⁻¹)^2 = 16*ε := by dsimp [ε]; field_simp; ring
    rw [hc]
    change |metricScalarAt (G j) x - metricScalarAt g x| < ε at ha
    change metricScalarAt g x ≤ ε at hb
    linarith [(abs_lt.mp ha).2]

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
