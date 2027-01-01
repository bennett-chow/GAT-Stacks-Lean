/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Convergence.Volume
import CheegerColdingNaber.Geometry.Convergence.Curvature

/-!
# Lower semicontinuity of actual Riemannian integrals

Bounded truncations and compact exhaustion give a geometric Fatou inequality
without a uniform integrand bound or finite total energy. Curvature convergence
comes from actual metric jets. Completeness of the limit is not needed here.

For the compact-exhaustion Fatou argument in a Ricci-flow setting, see Chow et al.,
*The Ricci Flow: Techniques and Applications, Part IV*, MSM206,
`tex/chapters/chapter30.tex`, proof of theorem `notes_and_commentary:lbl861`,
paragraph and inequality at `notes_and_commentary:lbl910`. The present statements
are reusable integral lemmas; they do not formalize that reduced-volume theorem.
-/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.CheegerGromovCompactness
open Integral.Measure
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
private local instance (P : PointedRiemannianManifold.{u, uE, uH} I) :
    MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold.{u, uE, uH} I) :
    BorelSpace P.M := ⟨rfl⟩

/-- On a relatively compact measurable set, the limit integral is bounded by
the lower limit of the integrals over its actual convergence-map images. -/
theorem PointedRiemannianConvergenceMaps.setLIntegral_le_liminf_image
    {X : PointedRiemannianSeq.{u, uE, uH} I} {P : PointedRiemannianManifold.{u, uE, uH} I}
    {phi : ℕ → ℕ} (F : PointedRiemannianConvergenceMaps X P phi)
    (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    {K s : Set P.M} (hK : IsCompact K) (hs : MeasurableSet s) (hsK : s ⊆ K)
    (fs : ∀ i, (X.obj i).M → ℝ≥0∞) (hmeas : ∀ i, Measurable (fs i))
    {f : P.M → ℝ≥0∞} (hf : Measurable f)
    (hlim : ∀ x ∈ s, Tendsto (fun i => fs (phi i) (F.map i x)) atTop (𝓝 (f x))) :
    ∫⁻ x in s, f x ∂riemannianVolumeMeasure I P.M P.metric ≤
      liminf (fun i => ∫⁻ y in F.map i '' s, fs (phi i) y
        ∂riemannianVolumeMeasure I (X.obj (phi i)).M (X.obj (phi i)).metric) atTop := by
  have ht (n : ℕ) := F.tendsto_setLIntegral_image_of_subset_compact C hcanonical hK hs hsK
    (fun i y => min (fs i y) (n : ℝ≥0∞)) (fun i => (hmeas i).min measurable_const)
    (by simp : (n : ℝ≥0∞) ≠ ⊤)
    (Eventually.of_forall fun _ _ _ => min_le_right _ _)
    (fun x hx => (hlim x hx).min tendsto_const_nhds)
  have hb (n : ℕ) : ∫⁻ x in s, min (f x) (n : ℝ≥0∞) ∂riemannianVolumeMeasure I P.M P.metric ≤
      liminf (fun i => ∫⁻ y in F.map i '' s, fs (phi i) y
        ∂riemannianVolumeMeasure I (X.obj (phi i)).M (X.obj (phi i)).metric) atTop := by
    rw [← (ht n).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun _ => lintegral_mono fun _ => min_le_left _ _)
  have hmono : ∀ᵐ x ∂(riemannianVolumeMeasure I P.M P.metric).restrict s,
      Monotone (fun n : ℕ => min (f x) (n : ℝ≥0∞)) := by
    exact Eventually.of_forall fun x _ _ h => min_le_min_left _ (by exact_mod_cast h)
  have hpoint : ∀ᵐ x ∂(riemannianVolumeMeasure I P.M P.metric).restrict s,
      Tendsto (fun n : ℕ => min (f x) (n : ℝ≥0∞)) atTop (𝓝 (f x)) := by
    apply Eventually.of_forall
    intro x
    simpa using (tendsto_const_nhds (x := f x)).min ENNReal.tendsto_nat_nhds_top
  exact le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hf.min measurable_const).aemeasurable) hmono hpoint) hb
/-- Globally, mass may escape, but the limit integral is at most the lower limit
of the approximating total integrals. No total finiteness is required. -/
theorem PointedRiemannianConvergenceMaps.lintegral_le_liminf
    {X : PointedRiemannianSeq.{u, uE, uH} I} {P : PointedRiemannianManifold.{u, uE, uH} I}
    {phi : ℕ → ℕ} (F : PointedRiemannianConvergenceMaps X P phi)
    (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (fs : ∀ i, (X.obj i).M → ℝ≥0∞) (hmeas : ∀ i, Measurable (fs i))
    {f : P.M → ℝ≥0∞} (hf : Measurable f)
    (hlim : ∀ x, Tendsto (fun i => fs (phi i) (F.map i x)) atTop (𝓝 (f x))) :
    ∫⁻ x, f x ∂riemannianVolumeMeasure I P.M P.metric ≤
      liminf (fun i => ∫⁻ y, fs (phi i) y
        ∂riemannianVolumeMeasure I (X.obj (phi i)).M (X.obj (phi i)).metric) atTop := by
  let _ : IsManifold I 1 P.M := IsManifold.of_le (n := ∞) (by decide)
  let _ : LocallyCompactSpace P.M := Manifold.locallyCompact_of_finiteDimensional I
  let K := CompactExhaustion.choice P.M
  have hb (n : ℕ) : ∫⁻ x in K n, f x ∂riemannianVolumeMeasure I P.M P.metric ≤
      liminf (fun i => ∫⁻ y, fs (phi i) y
        ∂riemannianVolumeMeasure I (X.obj (phi i)).M (X.obj (phi i)).metric) atTop := by
    apply (F.setLIntegral_le_liminf_image C hcanonical (K.isCompact n)
      (K.isCompact n).measurableSet (Subset.refl _) fs hmeas hf (fun x _ => hlim x)).trans
    exact liminf_le_liminf (Eventually.of_forall fun _ => setLIntegral_le_lintegral _ _)
  have hex := setLIntegral_iUnion_of_directed (μ := riemannianVolumeMeasure I P.M P.metric)
    f (directed_of_isDirected_le (OrderHomClass.mono K))
  rw [K.iUnion_eq, Measure.restrict_univ] at hex
  rw [hex]
  exact iSup_le hb

open Geometry.Curvature Tensor0SBundle
attribute [local instance] PointedRiemannianManifold.t2TangentBundle
variable [CompleteSpace E]

/-- Local curvature-energy lower semicontinuity derives curvature convergence
from metric jets; it is not an extra convergence hypothesis. -/
theorem PointedRiemannianConvergenceMaps.curvatureEnergy_le_liminf_image
    {X : PointedRiemannianSeq.{u, uE, uH} I} {P : PointedRiemannianManifold.{u, uE, uH} I}
    {phi : ℕ → ℕ} (F : PointedRiemannianConvergenceMaps X P phi)
    (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    {K s : Set P.M} (hK : IsCompact K) (hs : MeasurableSet s) (hsK : s ⊆ K) :
    ∫⁻ x in s, ENNReal.ofReal (normSq0S P.metric x 4 (metricRm04At P.metric x))
      ∂riemannianVolumeMeasure I P.M P.metric ≤
    liminf (fun i => ∫⁻ y in F.map i '' s,
      ENNReal.ofReal (normSq0S (X.obj (phi i)).metric y 4
        (metricRm04At (X.obj (phi i)).metric y))
      ∂riemannianVolumeMeasure I (X.obj (phi i)).M (X.obj (phi i)).metric) atTop := by
  refine F.setLIntegral_le_liminf_image C hcanonical hK hs hsK
    (fun i y => ENNReal.ofReal (normSq0S (X.obj i).metric y 4
      (metricRm04At (X.obj i).metric y))) ?_ ?_ ?_
  · intro i
    exact ENNReal.measurable_ofReal.comp (normSq0S_cont (X.obj i).metric
      (metricRm04 (X.obj i).metric)).measurable
  · exact ENNReal.measurable_ofReal.comp (normSq0S_cont P.metric (metricRm04 P.metric)).measurable
  · intro x _
    have ht := (F.tendsto_curvatureNorm C hcanonical x).pow 2
    simp only [Real.sq_sqrt (normSq0S_nonneg _ _ _ _)] at ht
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
/-- Total curvature energy is lower semicontinuous under canonical pointed
smooth convergence, in every dimension and including infinite energy. -/
theorem PointedRiemannianConvergenceMaps.totalCurvatureEnergy_le_liminf
    {X : PointedRiemannianSeq.{u, uE, uH} I} {P : PointedRiemannianManifold.{u, uE, uH} I}
    {phi : ℕ → ℕ} (F : PointedRiemannianConvergenceMaps X P phi)
    (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) :
    ∫⁻ x, ENNReal.ofReal (normSq0S P.metric x 4 (metricRm04At P.metric x))
      ∂riemannianVolumeMeasure I P.M P.metric ≤
    liminf (fun i => ∫⁻ y, ENNReal.ofReal (normSq0S (X.obj (phi i)).metric y 4
      (metricRm04At (X.obj (phi i)).metric y))
      ∂riemannianVolumeMeasure I (X.obj (phi i)).M (X.obj (phi i)).metric) atTop := by
  refine F.lintegral_le_liminf C hcanonical
    (fun i y => ENNReal.ofReal (normSq0S (X.obj i).metric y 4
      (metricRm04At (X.obj i).metric y))) ?_ ?_ ?_
  · intro i
    exact ENNReal.measurable_ofReal.comp (normSq0S_cont (X.obj i).metric
      (metricRm04 (X.obj i).metric)).measurable
  · exact ENNReal.measurable_ofReal.comp (normSq0S_cont P.metric (metricRm04 P.metric)).measurable
  · intro x
    have ht := (F.tendsto_curvatureNorm C hcanonical x).pow 2
    simp only [Real.sq_sqrt (normSq0S_nonneg _ _ _ _)] at ht
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
end DifferentialGeometry.CheegerGromovCompactness
