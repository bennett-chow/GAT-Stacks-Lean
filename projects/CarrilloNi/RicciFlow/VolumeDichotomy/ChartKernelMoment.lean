/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.KernelRegularChart
import RicciFlow.VolumeDichotomy.KernelBufferMoments

/-! # Finding a bounded-coordinate point inside a positive-mass regular chart -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- One point simultaneously lies in the chart, lies in the retained
high-mass compact, and has bounded absolute coordinate. The second moment is
only needed on the comparison domain. -/
theorem exists_bounded_point_in_retained_chart {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (u : X → ℝ) {C K U : Set X}
    (hC : MeasurableSet C) (hK : MeasurableSet K) (hKU : K ⊆ U)
    {a δ B V : ℝ} (hB : 0 ≤ B) (hm : a ≤ μ.real C) (htail : μ.real Kᶜ ≤ δ)
    (hI : IntegrableOn (fun x => (u x) ^ 2) U μ) (hV : (∫ x in U, (u x) ^ 2 ∂μ) ≤ V)
    (hgap : V < (a - δ) * B ^ 2) : ∃ x ∈ C ∩ K, |u x| ≤ B := by
  by_contra hn
  have hab (x : X) (hx : x ∈ C ∩ K) : B^2 ≤ (u x)^2 := by
    have hxo : B < |u x| := lt_of_not_ge (fun h => hn ⟨x,hx,h⟩)
    simpa only [sq_abs] using pow_le_pow_left₀ hB hxo.le 2
  have hc : C ⊆ (C ∩ K) ∪ Kᶜ := by intro x hx; by_cases hk : x ∈ K <;> simp [hx,hk]
  have hm' := ((measureReal_mono hc).trans (measureReal_union_le (μ := μ) (C ∩ K) Kᶜ))
  have hsub : C ∩ K ⊆ U := inter_subset_right.trans hKU
  have hlow : (∫ _ in C ∩ K, B^2 ∂μ) ≤ ∫ x in C ∩ K, (u x)^2 ∂μ :=
    setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) (hI.mono_set hsub)
      (hC.inter hK) hab
  rw [setIntegral_const,smul_eq_mul] at hlow
  have hhi := setIntegral_mono_set hI (Eventually.of_forall fun y => sq_nonneg (u y))
    (Eventually.of_forall (fun x => (show x ∈ C ∩ K → x ∈ U from fun hx => hsub hx)))
  have hmul := mul_le_mul_of_nonneg_right (show a-δ ≤ μ.real (C ∩ K) by linarith) (sq_nonneg B)
  linarith

section Capture
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace H' N]
  [IsManifold I ∞ M] [IsManifold J ∞ N] [T2Space M] [T2Space N] [SigmaCompactSpace M]

/-- Quantitative first exit. The preimage is within distance 3R of the same
model point in the high-mass compact, independently of the chosen chart point. -/
theorem chart_point_lifts_near_anchor
    (g : SmoothRiemannianMetric I M) (gbar : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph I J M N ∞) (hc : RiemannianMetricComplete (I := I) g)
    {K U : Set M} {R : ℝ} (hR : 0 < R) (hsource : U ⊆ Φ.source)
    (hbuffer : ∀ p ∈ K, ∀ y ∉ U, ENNReal.ofReal (3 * R) < riemannianEDistOf g p y)
    (hlower : ∀ x ∈ U, ∀ v : TangentSpace I x,
      g.inner x v v ≤ 4*gbar.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x v))
    {p : M} (hp : p ∈ K) {z : N} (hz : riemannianEDistOf gbar (Φ p) z ≤ ENNReal.ofReal R) :
    ∃ y ∈ U, Φ y = z ∧ riemannianEDistOf g p y ≤ ENNReal.ofReal (3 * R) := by
  have hb : riemannianClosedBallOf g p (3 * R) ⊆ U := by
    intro y hy
    by_contra hout
    exact (not_lt_of_ge hy) (hbuffer p hp y hout)
  have hcpt := hc.closedEBall_isCompact p (3 * R)
  have hcap := closedBall_subset_image_of_metric_lower_crossModel g gbar Φ p
    (R := 3*R) (L := 2) (r := R) (by positivity) (by norm_num) (by linarith)
    hcpt (hb.trans hsource) (fun y hy v => by
      simpa only [show (2 : ℝ)^2 = 4 by norm_num] using hlower y (hb hy) v)
  obtain ⟨y,hy,he⟩ := hcap hz
  exact ⟨y,hb hy,he,hy⟩
end Capture

end RicciFlow.VolumeDichotomy
