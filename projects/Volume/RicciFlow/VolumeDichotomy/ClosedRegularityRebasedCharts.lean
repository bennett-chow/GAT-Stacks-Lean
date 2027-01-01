/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedRegularityKernels
import RicciFlow.VolumeDichotomy.ClosedMovingBallChartDomains
import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportNormalize
import RicciFlow.VolumeDichotomy.ClosedModelTimeWindow

/-! # Closed comparison charts at an arbitrary negative reference time -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.sigmaCompact PointedFlowData.t2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
namespace CandidateCanonicalLimitWitness

open RicciFlow.Analysis.Heat.Evolving.Pseudolocality

omit [ConnectedSpace N] in
/-- Identify the chart metric with a single parabolic rescaling of the
original closed solution, at the same source index and shifted pole. -/
theorem rebasedRegularity_row_metric_eq
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (n j : ℕ) (a c s : ℝ)
    (hc : 0 < c) :
    let B := W.source
    let i := (W.tail n).offset+j
    scaleMetric c hc (W.closedComparisonMetric n j (a+s/c)) =
      rescaledMetricFamily B.flow.family.metric (c*B.scale i) (mul_pos hc (B.scale_pos i))
        (B.time i+a/B.scale i) s := by
  intro B i
  have ht : B.time i+(a+s/c)/B.scale i = B.time i+a/B.scale i+s/(c*B.scale i) := by ring
  change scaleMetric c hc (scaleMetric (B.scale i) (B.scale_pos i)
    (B.flow.family.metric (B.time i+(a+s/c)/B.scale i))) = _
  rw [ht]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [rescaledMetricFamily,scaleMetric_inner,mul_assoc]

/-- Compare on one slab in the normalized clock using an arbitrary reference
time. Changing the reference time permits positive observations arbitrarily
close to extinction in the original canonical flow. -/
def rebasedRegularityComparison
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (n : ℕ)
    {a q l b : ℝ} (ha : a < 1) (hq : 0 < q)
    (hwin : Icc (a + (1 - a) * (l / q)) (a + (1 - a) * (b / q)) ⊆ (classicalSlab n).carrier) :
    let D := (canonicalPoleDiffeomorph hn a).symm
    let Φ := fun j => recenteredComparisonMap D (W.commonMaps ((W.tail n).offset+j))
    let c := q / (1-a)
    let hc := div_pos hq (sub_pos.mpr ha)
    let τ := fun s : ℝ => a + (1-a)*(s/q)
    InnerKernelComparison l b (localSignScaledMetric hn q hq)
      (fun j s => scaleMetric c hc (W.closedComparisonMetric n j (τ s))) Φ := by
  intro D Φ c hc τ
  let Q : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M := scalarCanonicalMetric hn
  let R := scaleMetric c hc (Diffeomorph.pullbackMetricCross (Q 0) D)
  let G := fun j s => scaleMetric c hc (Diffeomorph.pullbackMetricCross
    (W.metricExtension n j (τ s)) D)
  refine ⟨R,G,?_,?_⟩
  · intro C hC
    filter_upwards [W.eventually_subset_closedChartAgreement n (hC.image D.continuous)] with j hj
    let O := W.closedChartAgreement n j
    let U : Set M := D ⁻¹' O
    have hs : U ⊆ (Φ j).source := fun x hx => (mem_recenteredComparisonMap_source D _ x).mpr
      (W.closedChartAgreement_subset n j hx)
    refine ⟨U,O.isOpen.preimage D.continuous,fun x hx => hj (mem_image_of_mem D hx),hs,?_⟩
    intro s _ x hx v w
    have hmap := mfderiv_recenteredComparisonMap D (W.commonMaps ((W.tail n).offset+j)) (hs hx)
    have hm := W.closedChartAgreement_metric n j hx (τ s)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D x w)
    dsimp only [G,Φ]
    rw [scaleMetric_inner,Diffeomorph.pullbackMetricCross_inner,hm,scaleMetric_inner,hmap]
    rfl
  · intro C hC m ε hε
    have hτ : MapsTo τ (Icc l b) (Icc (τ l) (τ b)) := by
      intro s hs
      exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hs.1 hq.le) (sub_pos.mpr ha).le) _,
        add_le_add_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hs.2 hq.le) (sub_pos.mpr ha).le) _⟩
    obtain ⟨j₀,hj₀⟩ := metric_window_convergence_fixed_pullback_scale (W.metricExtension n)
      Q (Q 0) (fun K hK k δ hδ => by
        obtain ⟨i,hi⟩ := W.metricExtension_converges n hK k hwin hδ
        exact ⟨i,fun j hj => (hi j hj).2⟩) D hc τ hτ hC m hε
    filter_upwards [eventually_ge_atTop j₀] with j hj
    intro s hs
    have ht : s/q < 1 := by
      have hh := (hwin (hτ hs)).2
      change a + (1-a)*(s/q) ≤ 0 at hh
      by_contra! hh'
      linarith only [hh, mul_le_mul_of_nonneg_left hh' (sub_pos.mpr ha).le]
    have he : Q (τ s) = scalarCanonicalMetric hn (a+(1-a)*(s/q)) := rfl
    have he' : scaleMetric c hc (Diffeomorph.pullbackMetricCross (Q (τ s)) D) =
        localSignScaledMetric hn q hq s := by
      rw [he,scalarCanonicalMetric_rebase hn ha ht,Diffeomorph.pullbackMetricCross_scaleMetric]
      dsimp only [D,localSignScaledMetric]
      simp only [Diffeomorph.pullbackMetricCross_eq_pullbackMetric,Diffeomorph.pullbackMetric_trans,
        Diffeomorph.symm_trans_self,Diffeomorph.pullbackMetric_refl]
      apply SmoothRiemannianMetric.ext_inner
      intro x v w
      simp only [scaleMetric_inner,c]
      field_simp [(sub_pos.mpr ha).ne']
    rw [← he']
    exact hj₀ j hj s hs

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
