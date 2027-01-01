/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PhysicalCurvatureRows
import RicciFlow.VolumeDichotomy.CanonicalCurvatureJetRows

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

/-- Simultaneous intrinsic norm comparisons through order n on the actual
physical row. This is an all-late selectable test on each fixed compact. -/
def retainsScalarCurvatureJets (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (n i : ℕ) (C : Set M) {q : ℝ} (hq : 0 < q) (h : ℝ) : Prop :=
  let Φ := W.scalarPhysicalMap n i q
  ∀ r ≤ n, ∀ s ∈ Icc (-((n : ℝ)+1)) h, ∀ x ∈ C,
    x ∈ Φ.source ∧
    |curvDerivNorm r (W.scalarPhysicalMetric n i hq s) (Φ x) -
      curvDerivNorm r (localSignScaledMetric hn q hq s) x| < 1/((n : ℝ)+2)

omit [ConnectedSpace N] in
/-- This test can be included in the existing single physical inner diagonal. -/
theorem eventually_retainsScalarCurvatureJets
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (n : ℕ) {C : Set M} (hC : IsCompact C) {h q : ℝ} (hq : 0 < q)
    (hh : 0 < h) (hs : h ≤ q / 2) :
    ∀ᶠ i in atTop, W.retainsScalarCurvatureJets n i C hq h := by
  have hc (r : Fin (n+1)) := W.scalar_inner_curvature_derivative_original_uniform
    n hq hs hh (scalarDiagonalTail W.source n q) hC r.val
    (by positivity : (0 : ℝ) < 1/((n : ℝ)+2))
  filter_upwards [Filter.eventually_all.mpr hc] with i hi
  intro r hr
  exact hi ⟨r,by omega⟩

omit [ConnectedSpace N] in
/-- The retained intrinsic norm error vanishes at arbitrary moving inverse
points in the chosen buffers, along every further physical subsequence. -/
theorem physical_curvature_derivative_error_tendsto_zero
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (q : ℕ → ℝ) (hq : ∀ n, 0 < q n) (h : ℝ) (C : ℕ → Set M) (j : ℕ → ℕ)
    (hret : ∀ᶠ n in atTop, W.retainsScalarCurvatureJets n (j n) (C n) (hq n) h)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (s : ℕ → ℝ) (y : ℕ → M) (z : ℕ → N)
    (hwin : ∀ᶠ i in atTop, s i ∈ Icc (-((k i : ℝ) + 1)) h)
    (hy : ∀ᶠ i in atTop, y i ∈ C (k i) ∧
      W.scalarPhysicalMap (k i) (j (k i)) (q (k i)) (y i) = z i) (r : ℕ) :
    Tendsto (fun i => curvDerivNorm r
      (W.scalarPhysicalMetric (k i) (j (k i)) (hq (k i)) (s i)) (z i) -
      curvDerivNorm r (localSignScaledMetric hn (q (k i)) (hq (k i)) (s i)) (y i))
      atTop (𝓝 0) := by
  let δ := fun i => 1/((k i : ℝ)+2)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hk))
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hδ
  filter_upwards [hk.eventually hret,hk.eventually_ge_atTop r,hwin,hy] with i hi hr hs hxy
  have hb := (hi r hr (s i) hs (y i) hxy.1).2
  rw [hxy.2] at hb
  simpa only [Real.dist_eq,sub_zero] using hb.le

omit [ConnectedSpace N] in
/-- The scalar comparison error also vanishes at arbitrary moving retained points. -/
theorem physical_scalar_error_tendsto_zero
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (q : ℕ → ℝ) (hq : ∀ n, 0 < q n) (h : ℝ) (C : ℕ → Set M) (j : ℕ → ℕ)
    (hret : ∀ᶠ n in atTop, W.retainsScalarCurvature n (j n) (C n) (hq n) h)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (s : ℕ → ℝ) (y : ℕ → M) (z : ℕ → N)
    (hwin : ∀ᶠ i in atTop, s i ∈ Icc (-((k i : ℝ) + 1)) h)
    (hy : ∀ᶠ i in atTop, y i ∈ C (k i) ∧
      W.scalarPhysicalMap (k i) (j (k i)) (q (k i)) (y i) = z i) :
    Tendsto (fun i => metricScalarAt
      (W.scalarPhysicalMetric (k i) (j (k i)) (hq (k i)) (s i)) (z i) -
      metricScalarAt (localSignScaledMetric hn (q (k i)) (hq (k i)) (s i)) (y i))
      atTop (𝓝 0) := by
  let δ := fun i => 1/((k i : ℝ)+2)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hk))
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hδ
  filter_upwards [hk.eventually hret,hwin,hy] with i hi hs hxy
  have hb := (hi (s i) hs (y i) hxy.1).2.1
  rw [hxy.2] at hb
  simpa only [Real.dist_eq,sub_zero] using hb.le

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
