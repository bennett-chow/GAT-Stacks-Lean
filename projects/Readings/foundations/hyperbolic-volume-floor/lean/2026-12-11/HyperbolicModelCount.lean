/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Collapse.CurvatureRadiusBoundsHGI2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.MGLProofC12X
import DifferentialGeometry.Geometry.Curvature.Metric.SectionalIdentity
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Volume
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallImage
import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel

/-! # A uniformly thick ball in each finite-volume hyperbolic three-manifold -/

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open Filter Set MeasureTheory
open scoped Manifold Topology ENNReal BigOperators

namespace RicciFlowStacksProject.HyperbolicCores

universe u

/-- Total Riemannian volume in the time-one normalization, with sectional curvature −¼. -/
def modelVolume (H : FiniteVolumeHyperbolicModel.{u}) : ℝ≥0∞ :=
  Integral.Measure.riemannianVolumeMeasure (𝓡 3) H.Carrier H.metric univ

/-- The curvature radius is exactly two at every point of the complete hyperbolic model. -/
theorem model_curvature_radius (H : FiniteVolumeHyperbolicModel.{u}) (p : H.Carrier) :
    curvatureRadius H.metric p = ENNReal.ofReal 2 := by
  have hqual : ∀ q ∈ riemannianBallOf H.metric p 2,
      Riemannian.SectionalBoundedBelowAt H.metric q (-((2 : ℝ) ^ 2)⁻¹) := by
    intro q _ v w
    have hid := Curvature.metricRm04StandardAt_eq_of_sectionalCurvature_eq H.metric
      (-(1 / 4 : ℝ)) q (H.curvature q) v w
    rw [hid]
    norm_num [pow_two]
  apply le_antisymm ?_ ?_
  · obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank
      (show 2 ≤ Module.finrank ℝ (TangentSpace (𝓡 3) p) by
        change 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
        simp)
    have hv : LinearIndependent ℝ ![b 0, b 1] := by
      convert hb using 1
      ext i
      fin_cases i <;> rfl
    apply curvatureRadius_le_of_sectionalCurvature_le H.metric (by norm_num : (0 : ℝ) < 2)
      (q := p) (by rw [riemannianEDistOf_self]; exact bot_le) (b 0) (b 1) hv
    rw [H.curvature _ _ _ hv]
    norm_num
  · unfold curvatureRadius
    exact le_iSup_of_le (2 : ℝ)
      (le_iSup_of_le (by norm_num : (0 : ℝ) < 2) (le_iSup_of_le hqual le_rfl))

/-- A volume lower bound at one center gives the same absolute bound on the
radius-two ball at every point less than unit distance from it. -/
theorem nearby_ball_volume (H : FiniteVolumeHyperbolicModel.{u}) {x y : H.Carrier}
    (hy : y ∈ riemannianBallOf H.metric x 1) :
    ballVolume H.metric x 1 ≤ ballVolume H.metric y 2 := by
  apply measure_mono
  intro z hz
  have hyx : riemannianEDistOf H.metric y x < ENNReal.ofReal 1 := by
    rw [riemannianEDistOf_comm]
    exact hy
  have hxz : riemannianEDistOf H.metric x z < ENNReal.ofReal 1 := hz
  change riemannianEDistOf H.metric y z < ENNReal.ofReal 2
  calc _ ≤ _ := riemannianEDistOf_triangle H.metric y x z
       _ < ENNReal.ofReal 1 + ENNReal.ofReal 1 := ENNReal.add_lt_add hyx hxz
       _ = ENNReal.ofReal 2 := by norm_num

/-- A single positive unit-ball floor gives one strict thickness threshold on
a whole neighborhood in each model, and gives a common floor for total volume. -/
theorem thick_neighborhoods_of_unit_ball_floor {c : ℝ} (hc : 0 < c)
    (hball : ∀ H : FiniteVolumeHyperbolicModel.{u}, ∃ x : H.Carrier,
      ENNReal.ofReal c ≤ ballVolume H.metric x 1) (H : FiniteVolumeHyperbolicModel.{u}) :
    ENNReal.ofReal c ≤ modelVolume H ∧
      ∃ x : H.Carrier, ∀ y ∈ riemannianBallOf H.metric x 1,
        curvatureRadius H.metric y = ENNReal.ofReal 2 ∧
          ENNReal.ofReal ((c / 16) * (2 : ℝ) ^ 3) < ballVolume H.metric y 2 := by
  obtain ⟨x, hx⟩ := hball H
  refine ⟨hx.trans (measure_mono (subset_univ _)), x, ?_⟩
  intro y hy
  refine ⟨model_curvature_radius H y, ?_⟩
  have hlt : (c / 16) * (2 : ℝ) ^ 3 < c := by nlinarith
  exact ((ENNReal.ofReal_lt_ofReal_iff hc).2 hlt).trans_le (hx.trans (nearby_ball_volume H hy))

/-- A common positive volume floor and a full unit neighborhood of points meeting
the curvature-radius thickness test in every finite-volume hyperbolic model.
The constants come from the dimension-three Margulis theorem and the Riemannian
volume of an embedded model ball. -/
theorem exists_uniform_hyperbolic_floor :
    ∃ c : ℝ, 0 < c ∧ ∀ H : FiniteVolumeHyperbolicModel.{u},
      ENNReal.ofReal c ≤ modelVolume H ∧
        ∃ x : H.Carrier, ∀ y ∈ riemannianBallOf H.metric x 1,
          curvatureRadius H.metric y = ENNReal.ofReal 2 ∧
          ENNReal.ofReal ((c / 16) * (2 : ℝ) ^ 3) < ballVolume H.metric y 2 := by
  obtain ⟨ε, hε, hA⟩ := GC.LongTime.Ch11.External.exists_thick_uniformization_C12X.{u}
  obtain ⟨c, hc, hB⟩ := GC.LongTime.Ch11.External.exists_ballVolume_lower_of_thick_C12X.{u} hε
  have unitBall (H : FiniteVolumeHyperbolicModel.{u}) :
      ∃ x : H.Carrier, ENNReal.ofReal c ≤ ballVolume H.metric x 1 := by
    obtain ⟨Γ, _, _, e, he, hmetric, x, hx⟩ := hA H
    exact ⟨e (Quotient.mk _ x), hB H Γ e he hmetric x hx⟩
  exact ⟨c, hc, thick_neighborhoods_of_unit_ball_floor hc unitBall⟩

end RicciFlowStacksProject.HyperbolicCores
end

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold Topology ENNReal

namespace DifferentialGeometry
open Integral.Measure CheegerGromovCompactness

universe u v w
namespace CheegerGromovCompactness

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact
private local instance (P : PointedRiemannianManifold.{u, v, w} I) : MeasurableSpace P.M :=
  borel P.M
private local instance (P : PointedRiemannianManifold.{u, v, w} I) : BorelSpace P.M := ⟨rfl⟩

/-- Total Riemannian volume; its value may be infinite on a noncompact manifold. -/
def PointedRiemannianManifold.totalVolume (P : PointedRiemannianManifold.{u, v, w} I) : ℝ≥0∞ :=
  riemannianVolumeMeasure I P.M P.metric univ


variable {X : PointedRiemannianSeq.{u, v, w} I} {L : PointedRiemannianManifold.{u, v, w} I} {φ : ℕ → ℕ}
theorem PointedRiemannianConvergenceMaps.tendsto_volume_image_compact
    (F : PointedRiemannianConvergenceMaps X L φ) (C : MetricConvergenceData F)
    (hC : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    {K : Set L.M} (hK : IsCompact K) :
    Tendsto (fun i => riemannianVolumeMeasure I (X.obj (φ i)).M (X.obj (φ i)).metric
        (F.map i '' K)) atTop (𝓝 (riemannianVolumeMeasure I L.M L.metric K)) := by
  have h := F.tendsto_setLIntegral_image C hC hK (fun _ _ => (1 : ℝ≥0∞))
    (fun _ => measurable_const) (B := 1) (f := fun _ => 1) ENNReal.one_ne_top
    (Eventually.of_forall fun _ _ _ => le_rfl) (fun _ _ => tendsto_const_nhds)
  simpa only [setLIntegral_one] using h

/-- Disjoint compact regions of finitely many pointed limits draw on the
volume of a single ambient sequence. Completeness and connectedness of each
limit place every fixed compact set in a bounded neighborhood of its mark. -/
theorem finset_pointedLimit_volumes_le_liminf
    {ι : Type*} {X : PointedRiemannianSeq.{u, v, w} I} {φ : ℕ → ℕ}
    (p : ι → (i : ℕ) → (X.obj i).M) (L : ι → PointedRiemannianManifold.{u, v, w} I)
    [NeZero (Module.finrank ℝ E)] [∀ a, PreconnectedSpace (L a).M]
    (F : ∀ a, PointedRiemannianConvergenceMaps (X.repoint (p a)) (L a) φ)
    (C : ∀ a, MetricConvergenceData (F a))
    (hC : ∀ a i, (C a).domain i = CanonicalMetricCompactness.canonicalSourceData (F a) i)
    (hL : ∀ a, MetricComplete (L a))
    (hsep : ∀ a b, a ≠ b → Tendsto (fun i =>
      riemannianEDistOf (X.obj (φ i)).metric (p a (φ i)) (p b (φ i))) atTop (𝓝 ⊤))
    (s : Finset ι) :
    ∑ a ∈ s, (L a).totalVolume ≤ liminf (fun i => (X.obj (φ i)).totalVolume) atTop := by
  classical
  let μ := fun a => riemannianVolumeMeasure I (L a).M (L a).metric
  let ν := fun i => riemannianVolumeMeasure I (X.obj (φ i)).M (X.obj (φ i)).metric
  have hcompact (K : ∀ a, Set (L a).M) (hK : ∀ a, IsCompact (K a)) :
      ∑ a ∈ s, μ a (K a) ≤ liminf (fun i => (X.obj (φ i)).totalVolume) atTop := by
    choose A _ hA using fun a => (F a).exists_eventually_image_compact_subset_ball (C a)
      (fun i => by rw [hC a i]; rfl) (hL a) (hK a)
    let V : ι → (i : ℕ) → Set (X.obj (φ i)).M := fun a i => (F a).map i '' K a
    have hlim (a : ι) : Tendsto (fun i => ν i (V a i)) atTop (𝓝 (μ a (K a))) :=
      (F a).tendsto_volume_image_compact (C a) (hC a) (hK a)
    apply (le_of_eq (tendsto_finsetSum s (fun a _ => hlim a)).liminf_eq.symm).trans
    refine liminf_le_liminf ?_
    have hnear := (eventually_all_finset s).2 (fun a _ => hA a)
    have hfar : ∀ᶠ i in atTop, ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        ENNReal.ofReal (A a) + ENNReal.ofReal (A b) <
          riemannianEDistOf (X.obj (φ i)).metric (p a (φ i)) (p b (φ i)) := by
      apply (eventually_all_finset s).2
      intro a _
      apply (eventually_all_finset s).2
      intro b _
      by_cases hab : a = b
      · exact Eventually.of_forall fun _ hn => (hn hab).elim
      · exact ((hsep a b hab).eventually (Ioi_mem_nhds
          (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩))).mono
          (fun _ hi _ => hi)
    filter_upwards [hnear, hfar] with i hnear hfar
    change ∑ a ∈ s, ν i (V a i) ≤ ν i univ
    have hdis : (s : Set ι).PairwiseDisjoint (fun a => V a i) := by
      intro a ha b hb hab
      apply Set.disjoint_left.mpr
      intro z hza hzb
      have h₁ := (hnear a ha).2 hza
      have h₂ := (hnear b hb).2 hzb
      change riemannianEDistOf (X.obj (φ i)).metric (p a (φ i)) z ≤ ENNReal.ofReal (A a) at h₁
      change riemannianEDistOf (X.obj (φ i)).metric (p b (φ i)) z ≤ ENNReal.ofReal (A b) at h₂
      rw [riemannianEDistOf_comm _ (p b (φ i)) z] at h₂
      exact ((riemannianEDistOf_triangle _ (p a (φ i)) z (p b (φ i))).trans
        (add_le_add h₁ h₂)).not_gt (hfar a ha b hb hab)
    have hmeas (a : ι) (ha : a ∈ s) : MeasurableSet (V a i) :=
      ((hK a).image_of_continuousOn
        (((F a).partialDiffeomorph i).contMDiffOn_toFun.continuousOn.mono
          (hnear a ha).1)).measurableSet
    rw [← measure_biUnion_finset hdis hmeas]
    exact measure_mono (subset_univ _)
  have hexh (a : ι) : Tendsto (fun n => μ a (compactCovering (L a).M n)) atTop
      (𝓝 ((L a).totalVolume)) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ a) (compactCovering_subset (L a).M)
    rwa [iUnion_compactCovering] at h
  exact le_of_tendsto' (tendsto_finsetSum s (fun a _ => hexh a))
    (fun n => hcompact (fun a => compactCovering (L a).M n)
      (fun a => isCompact_compactCovering (L a).M n))

/-- A positive lower volume per observer bounds the cardinality sharply.
The conclusion rules out infinitely many observers even when the indexing
type was allowed to be infinite from the start. -/
theorem finite_and_card_le_of_volume_budget {ι : Type*} (m : ι → ℝ≥0∞)
    {v B : ℝ} (hv : 0 < v) (hB : 0 ≤ B) (hm : ∀ a, ENNReal.ofReal v ≤ m a)
    (hbudget : ∀ s : Finset ι, ∑ a ∈ s, m a ≤ ENNReal.ofReal B) :
    Finite ι ∧ Nat.card ι ≤ ⌊B / v⌋₊ := by
  classical
  have hcard (s : Finset ι) : s.card ≤ ⌊B / v⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ hv).2
    apply (ENNReal.ofReal_le_ofReal_iff hB).1
    calc ENNReal.ofReal ((s.card : ℝ) * v) = ∑ _ ∈ s, ENNReal.ofReal v := by
          simp [ENNReal.ofReal_mul, nsmul_eq_mul]
      _ ≤ ∑ a ∈ s, m a := Finset.sum_le_sum fun a _ => hm a
      _ ≤ _ := hbudget s
  have hfin : Finite ι := by
    by_contra! h
    let := h
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι (⌊B / v⌋₊ + 1)
    have := hcard s
    omega
  let := Fintype.ofFinite ι
  exact ⟨hfin, by simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using hcard Finset.univ⟩

end CheegerGromovCompactness
end DifferentialGeometry
end

noncomputable section

open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold Topology ENNReal

namespace RicciFlowStacksProject.HyperbolicCores

universe u v

/-- Equip the entire hyperbolic model with its chosen mark. -/
def markedModel (H : FiniteVolumeHyperbolicModel.{u}) : PointedRiemannianManifold (𝓡 3) where
  M := H.Carrier
  metric := H.metric
  basepoint := H.basepoint

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

/-- The count applies to an arbitrary ambient sequence. The volume input concerns
the slices themselves, and the separation test uses their actual intrinsic distances. -/
theorem count_from_common_floor {ι : Type v} {X : PointedRiemannianSeq.{u} (𝓡 3)} {φ : ℕ → ℕ}
    (p : ι → (i : ℕ) → (X.obj i).M) (H : ι → FiniteVolumeHyperbolicModel.{u})
    (F : ∀ a, PointedRiemannianConvergenceMaps (X.repoint (p a)) (markedModel (H a)) φ)
    (C : ∀ a, MetricConvergenceData (F a))
    (hC : ∀ a i, (C a).domain i = CanonicalMetricCompactness.canonicalSourceData (F a) i)
    (hsep : ∀ a b, a ≠ b → Tendsto (fun i =>
      riemannianEDistOf (X.obj (φ i)).metric (p a (φ i)) (p b (φ i))) atTop (𝓝 ⊤))
    {v B : ℝ} (hv : 0 < v) (hfloor : ∀ a, ENNReal.ofReal v ≤ modelVolume (H a)) (hB : 0 ≤ B)
    (hvol : liminf (fun i => (X.obj (φ i)).totalVolume) atTop ≤ ENNReal.ofReal B) :
    Finite ι ∧ Nat.card ι ≤ ⌊B / v⌋₊ := by
  let conn (a : ι) : PreconnectedSpace (markedModel (H a)).M :=
    inferInstanceAs (PreconnectedSpace (H a).Carrier)
  have complete (a : ι) : MetricComplete (markedModel (H a)) := (H a).complete.complete
  apply finite_and_card_le_of_volume_budget (fun a => modelVolume (H a)) hv hB hfloor
  intro s
  exact (finset_pointedLimit_volumes_le_liminf p (fun a => markedModel (H a)) F C hC
    complete hsep s).trans hvol

/-- A single strictly positive model-volume constant works for all families
of mutually escaping hyperbolic limits on all ambient slice sequences.
The upper bound is on the actual volumes of the approximating manifolds. -/
theorem uniform_count_on_slices :
    ∃ c : ℝ, 0 < c ∧ ∀ {ι : Type v} {X : PointedRiemannianSeq.{u} (𝓡 3)} {φ : ℕ → ℕ}
    (p : ι → (i : ℕ) → (X.obj i).M) (H : ι → FiniteVolumeHyperbolicModel.{u})
    (F : ∀ a, PointedRiemannianConvergenceMaps (X.repoint (p a)) (markedModel (H a)) φ)
    (C : ∀ a, MetricConvergenceData (F a))
    (_ : ∀ a i, (C a).domain i = CanonicalMetricCompactness.canonicalSourceData (F a) i)
    (_ : ∀ a b, a ≠ b → Tendsto (fun i =>
      riemannianEDistOf (X.obj (φ i)).metric (p a (φ i)) (p b (φ i))) atTop (𝓝 ⊤))
    {B : ℝ}, 0 ≤ B →
    liminf (fun i => (X.obj (φ i)).totalVolume) atTop ≤ ENNReal.ofReal B →
    Finite ι ∧ Nat.card ι ≤ ⌊B / c⌋₊ := by
  obtain ⟨c, hc, h⟩ := exists_uniform_hyperbolic_floor.{u}
  refine ⟨c, hc, ?_⟩
  intro ι X φ p H F C hC hsep B hB hvol
  exact count_from_common_floor p H F C hC hsep hc (fun a => (h (H a)).1) hB hvol

end RicciFlowStacksProject.HyperbolicCores
end
