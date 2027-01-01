/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceCompactVolume
import DifferentialGeometry.Geometry.Comparison.OpenEmbeddingBallCapture

/-! # Passing a closed-row ball-volume lower bound to a single target chart -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N] {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) D] [IsManifold (𝓡 4) ∞ D]
  [T2Space D] [SigmaCompactSpace D]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance : MeasurableSpace D := borel D
private local instance : BorelSpace D := ⟨rfl⟩

/-- The radius and domain belong to one regular chart. Any eventual lower bound
for the genuine closed-row volumes centered at its basepoint image transfers
to the volume of the closed target ball of twice that radius. -/
theorem RegularSliceComparison.volume_lower_from_closed_row_balls
    {g : SmoothRiemannianMetric (𝓡 4) D} {p : D} {G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {μ : ℕ → Measure N} {m : Set D → ℝ} (A : RegularSliceComparison g p G μ m)
    {r a : ℝ} (hr : 0 < r) (compact : IsCompact (riemannianClosedBallOf g p (2 * r)))
    (inside : riemannianClosedBallOf g p (2 * r) ⊆ A.domain)
    (lower : ∀ᶠ i in atTop, a ≤ (riemannianVolumeMeasure 𝓘(ℝ, E) N (G (A.seq i))).real
      (riemannianBallOf (G (A.seq i)) (A.embed i ⟨p, A.contains⟩) r)) :
    a ≤ (riemannianVolumeMeasure (𝓡 4) D g).real (riemannianClosedBallOf g p (2 * r)) := by
  let K := (Subtype.val : A.domain → D) ⁻¹' riemannianClosedBallOf g p (2 * r)
  have kc : IsCompact K := Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' compact
    (fun x hx => ⟨⟨x,inside hx⟩,rfl⟩)
  have image : Subtype.val '' K = riemannianClosedBallOf g p (2 * r) := by
    ext x
    exact ⟨fun ⟨y,hy,eq⟩ => eq ▸ hy,fun hx => ⟨⟨x,inside hx⟩,hx,rfl⟩⟩
  have volume := A.tendsto_volume_on_compact K kc
  rw [image] at volume
  apply ge_of_tendsto volume
  filter_upwards [lower,(A.metric K kc 0).eventually_quadratic_bounds kc
    (by norm_num : (0 : ℝ) < 1/2)] with i hv bounds
  have capture := ball_subset_image_of_metric_lower_on_opens (G (A.seq i)) g A.domain
    (A.embed i) (A.localDiffeo i) (A.injective i) ⟨p, A.contains⟩
    (R := 2 * r) (L := 2) (by positivity) (by norm_num) compact inside (by
      intro x hx v
      have low := (bounds x hx v).1
      rw [localPullMetric_inner, SmoothRiemannianMetric.restrictOpen_inner] at low
      linarith [metric_inner_self_nonneg g x.val v])
  rw [show 2 * r/2 = r by ring] at capture
  have := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (G (A.seq i))
  exact hv.trans (measureReal_mono capture
    (kc.image (A.localDiffeo i).contMDiff.continuous).measure_lt_top.ne)

end RicciFlow.VolumeDichotomy
