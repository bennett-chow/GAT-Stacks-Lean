/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PhysicalBufferRows
import RicciFlow.VolumeDichotomy.CanonicalCurvatureRows

/-! # Curvature comparisons and scalar normalization on the selected original rows -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
namespace CandidateCanonicalLimitWitness

/-- The tolerance tends to zero and the allowed vector lengths grow on the
one common exhaustion. The curvature comparison concerns the actual maps. -/
def retainsScalarCurvature (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (n i : ℕ) (C : Set M) {q : ℝ} (hq : 0 < q) (h : ℝ) : Prop :=
  let Φ := W.scalarPhysicalMap n i q
  ∀ s ∈ Icc (-((n : ℝ) + 1)) h, ∀ x ∈ C,
    let G := localSignScaledMetric hn q hq s
    let G' := W.scalarPhysicalMetric n i hq s
    let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x
    x ∈ Φ.source ∧ |metricScalarAt G' (Φ x) - metricScalarAt G x| < 1 / ((n : ℝ) + 2) ∧
      ∀ v : Fin 4 → TangentSpace 𝓘(ℝ, E) x, (∀ k, G.inner x (v k) (v k) ≤ (n : ℝ)+1) →
        |metricRm04StandardAt G' (Φ x) (d (v 0)) (d (v 1)) (d (v 2)) (d (v 3)) -
          metricRm04StandardAt G x (v 0) (v 1) (v 2) (v 3)| < 1 / ((n : ℝ) + 2)

omit [ConnectedSpace N] in
theorem eventually_retainsScalarCurvature (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (n : ℕ) {C : Set M} (hC : IsCompact C) {h q : ℝ} (hq : 0 < q) (hh : 0 < h)
    (hs : h ≤ q / 2) : ∀ᶠ i in atTop, W.retainsScalarCurvature n i C hq h := by
  exact W.scalar_inner_curvature_bounded_original_uniform n hq hs hh
    (scalarDiagonalTail W.source n q) hC (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

omit [ConnectedSpace N] in
/-- The true closed center has scalar curvature tending to one. This is a
statement at the moving physical points before a limiting point is chosen. -/
theorem physical_center_scalar_tendsto_one (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (p : ℕ → M) (hp : ∀ n, 0 < metricScalarAt g (p n)) {h : ℝ} (hh : 0 ≤ h)
    (U : ℕ → Set M) (hU : ∀ n, p n ∈ U n) (j : ℕ → ℕ)
    (hret : ∀ᶠ n in atTop, W.retainsScalarCurvature n (j n) (closure (U n)) (hp n) h) :
    Tendsto (fun n => metricScalarAt (W.scalarPhysicalMetric n (j n) (hp n) 0)
      (W.scalarPhysicalMap n (j n) (metricScalarAt g (p n)) (p n))) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
  filter_upwards [hret] with n hrow
  have hclose := (hrow 0 ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],hh⟩ (p n)
    (subset_closure (hU n))).2.1
  have hS : metricScalarAt (localSignScaledMetric hn (metricScalarAt g (p n)) (hp n) 0)
      (p n) = 1 := by
    rw [localSignScaledMetric,zero_div,scalarCanonicalMetric,canonicalMetricFamily_zero,
      metricScalarAt_scaleMetric,inv_mul_cancel₀ (hp n).ne']
  rw [hS] at hclose
  exact hclose.le

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
