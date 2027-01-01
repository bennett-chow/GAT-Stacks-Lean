/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianChartVolume
import RicciFlow.Analysis.Integration.Measure.RiemannianHausdorff
import RicciFlow.Analysis.Integration.Measure.HausdorffLocalComparison
import RicciFlow.Geometry.Metric.Coordinates.Frozen
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Riemannian volume and normalized Hausdorff measure -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Manifold.Coarea
open RicciFlow.Geometry.Metric.Coordinates
open scoped ContDiff Manifold Topology ENNReal NNReal
namespace RicciFlow.Analysis.Integration.Measure
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
private local instance : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private abbrev metricEMetric (g : SmoothRiemannianMetric I M) : EMetricSpace M :=
  letI : IsManifold I 1 M := IsManifold.of_le (by simp : 1 ≤ (∞ : WithTop ℕ∞))
  letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  letI : T3Space M := inferInstance
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  EMetricSpace.ofRiemannianMetric I M

omit [I.Boundaryless] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem metricEMetric_edist (g : SmoothRiemannianMetric I M) (x y : M) :
    @edist M (metricEMetric g).toPseudoEMetricSpace.toEDist x y =
      riemannianEDistOf g x y := by
  let : IsManifold I 1 M := IsManifold.of_le (by simp : 1 ≤ (∞ : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  change Manifold.riemannianEDist I x y = riemannianEDistOf g x y
  exact (riemannianEDistOf_eq_riemannianEDist g
    (DifferentialGeometry.Geometry.Riemannian.isMetricNorm_of_riemannianBundle g) x y).symm


/-- Local comparison of actual volume with the measure of its frozen linear
coordinate image, in both directions and without a finite-volume hypothesis. -/
theorem chart_volume_comparison (g : SmoothRiemannianMetric I M) (p : M)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hdet : |A.toLinearEquiv.toLinearMap.det| = euclideanChartDensity g p p)
    {K : ℝ≥0} {S : Set M} (hS : MeasurableSet S)
    (hSt : S ⊆ (extChartAt I p).source)
    (hD : ∀ x ∈ S, euclideanChartDensity g p p ≤ K * euclideanChartDensity g p x ∧
      euclideanChartDensity g p x ≤ K * euclideanChartDensity g p p) :
    riemannianVolumeMeasure (I := I) (M := M) g S ≤
        K * volume ((fun x => A (extChartAt I p x)) '' S) ∧
      volume ((fun x => A (extChartAt I p x)) '' S) ≤
        K * riemannianVolumeMeasure (I := I) (M := M) g S := by
  have him : (fun x => A (extChartAt I p x)) '' S = A '' (extChartAt I p '' S) :=
    (image_image A (extChartAt I p) S).symm
  rw [him, volume.addHaar_image_continuousLinearEquiv, hdet,
    riemannianVolumeMeasure_chart_set_euclidean g p hS hSt]
  have hconst : ENNReal.ofReal (euclideanChartDensity g p p) *
      volume (extChartAt I p '' S) =
      ∫⁻ _y in extChartAt I p '' S, ENNReal.ofReal (euclideanChartDensity g p p) := by
    simp only [lintegral_const, Measure.restrict_apply_univ]
  rw [hconst]
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply setLIntegral_mono' (measurableSet_extChartAt_image p hS hSt)
    rintro y ⟨x, hx, rfl⟩
    rw [(extChartAt I p).left_inv (hSt hx)]
    simpa only [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal] using
      ENNReal.ofReal_le_ofReal (hD x hx).2
  · rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply setLIntegral_mono' (measurableSet_extChartAt_image p hS hSt)
    rintro y ⟨x, hx, rfl⟩
    rw [(extChartAt I p).left_inv (hSt hx)]
    simpa only [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal] using
      ENNReal.ofReal_le_ofReal (hD x hx).1

omit [I.Boundaryless] in
/-- The actual frozen chart distorts normalized Hausdorff measure by at most
K to the dimension in either direction, on every subset of its neighborhood. -/
theorem frozen_chart_hausdorff_comparison (g : SmoothRiemannianMetric I M) (p : M)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {K : ℝ≥0} {U : Set M} (hU : U ⊆ (extChartAt I p).source)
    (hdist : ∀ x ∈ U, ∀ y ∈ U,
      ENNReal.ofReal ‖A (extChartAt I p y - extChartAt I p x)‖ ≤
        K * riemannianEDistOf g x y ∧
      riemannianEDistOf g x y ≤
        K * ENNReal.ofReal ‖A (extChartAt I p y - extChartAt I p x)‖)
    {S : Set M} (hS : S ⊆ U) :
    volume ((fun x => A (extChartAt I p x)) '' S) ≤
        (K : ℝ≥0∞) ^ n * riemannianHausdorffMeasure g n S ∧
      riemannianHausdorffMeasure g n S ≤
        (K : ℝ≥0∞) ^ n * volume ((fun x => A (extChartAt I p x)) '' S) := by
  let : EMetricSpace M := metricEMetric g
  let f : M → EuclideanSpace ℝ (Fin n) := fun x => A (extChartAt I p x)
  let f' : EuclideanSpace ℝ (Fin n) → M := fun y => (extChartAt I p).symm (A.symm y)
  have hf : LipschitzOnWith K f U := by
    intro x hx y hy
    rw [metricEMetric_edist]
    simpa only [f, edist_dist, dist_eq_norm, map_sub, riemannianEDistOf_comm] using
      (hdist y hy x hx).1
  have hinv (x : M) (hx : x ∈ U) : f' (f x) = x := by
    simp only [f', f, A.symm_apply_apply, (extChartAt I p).left_inv (hU hx)]
  have hf' : LipschitzOnWith K f' (f '' U) := by
    rintro a ⟨x, hx, rfl⟩ b ⟨y, hy, rfl⟩
    rw [hinv x hx, hinv y hy, metricEMetric_edist]
    simpa only [f, edist_dist, dist_eq_norm, map_sub, riemannianEDistOf_comm] using
      (hdist y hy x hx).2
  have he : f' '' (f '' S) = S := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa only [hinv z (hS hz)] using hz
    · intro hx
      exact ⟨f x, ⟨x, hx, rfl⟩, hinv x (hS hx)⟩
  have h1 := euclideanHausdorffMeasure_image_le_of_lipschitzOn (hf.mono hS) n
  have h2 := euclideanHausdorffMeasure_image_le_of_lipschitzOn
    (hf'.mono (image_mono hS)) n
  have hvol : (Measure.euclideanHausdorffMeasure n :
      Measure (EuclideanSpace ℝ (Fin n))) = volume := by
    simpa only [finrank_euclideanSpace_fin] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := EuclideanSpace ℝ (Fin n)))
  rw [hvol] at h1 h2
  rw [he] at h2
  exact ⟨h1, h2⟩

/-- Actual Riemannian volume and actual normalized Hausdorff measure admit
arbitrarily sharp local comparison, with all geometric inputs produced. -/
theorem exists_open_volume_hausdorff_comparison (g : SmoothRiemannianMetric I M)
    (K : ℝ≥0) (hK : 1 < K) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ S : Set M, MeasurableSet S → S ⊆ U →
      riemannianVolumeMeasure (I := I) (M := M) g S ≤
          (K : ℝ≥0∞) ^ (n + 1) * riemannianHausdorffMeasure g n S ∧
        riemannianHausdorffMeasure g n S ≤
          (K : ℝ≥0∞) ^ (n + 1) * riemannianVolumeMeasure (I := I) (M := M) g S := by
  let : IsManifold I 1 M := IsManifold.of_le (by simp : 1 ≤ (∞ : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  have hKr : (1 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨A, hA⟩ := exists_frozen_chart_linear_isometry g p
  obtain ⟨V, hpV, hV, hdist⟩ := exists_open_frozen_chart_comparison g p A hA hKr
  obtain ⟨W, hpW, _hW, hD⟩ := exists_open_chartDensity_comparison g p hKr
  refine ⟨(V : Set M) ∩ W, V.isOpen.inter W.isOpen, ⟨hpV, hpW⟩, ?_⟩
  intro S hS hSU
  have hSt : S ⊆ (extChartAt I p).source := by
    intro x hx
    simpa only [extChartAt_source] using hV (hSU hx).1
  have hvol := chart_volume_comparison g p A (abs_det_frozen_chart g p A hA) hS hSt
    (fun x hx => hD x (hSU hx).2)
  have hhaus := frozen_chart_hausdorff_comparison g p A
    (by simpa only [extChartAt_source] using hV)
    (by
      intro x hx y hy
      simpa only [ENNReal.ofReal_coe_nnreal] using hdist x hx y hy)
    (fun x hx => (hSU hx).1)
  constructor
  · calc
      _ ≤ K * volume ((fun x => A (extChartAt I p x)) '' S) := hvol.1
      _ ≤ K * ((K : ℝ≥0∞) ^ n * riemannianHausdorffMeasure g n S) :=
        mul_le_mul_right hhaus.1 _
      _ = _ := by rw [pow_succ]; ac_rfl
  · calc
      _ ≤ (K : ℝ≥0∞) ^ n * volume ((fun x => A (extChartAt I p x)) '' S) := hhaus.2
      _ ≤ (K : ℝ≥0∞) ^ n * (K * riemannianVolumeMeasure (I := I) (M := M) g S) :=
        mul_le_mul_right hvol.2 _
      _ = _ := by rw [pow_succ, mul_assoc]

/-- Actual smooth Riemannian volume equals Euclidean-normalized Hausdorff
measure of its actual Riemannian distance. No completeness, compactness or
finite-volume hypothesis is used. -/
theorem riemannianVolumeMeasure_eq_riemannianHausdorffMeasure
    (g : SmoothRiemannianMetric I M) :
    riemannianVolumeMeasure (I := I) (M := M) g = riemannianHausdorffMeasure g n := by
  apply le_antisymm
  · apply le_of_locally_restrict_le_smul_pow (n + 1)
    intro K hK p
    obtain ⟨U, hU, hp, hlocal⟩ := exists_open_volume_hausdorff_comparison g K hK p
    refine ⟨U, hU, hp, Measure.le_iff.mpr ?_⟩
    intro S hS
    rw [Measure.restrict_apply hS, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hS]
    exact (hlocal (S ∩ U) (hS.inter hU.measurableSet) inter_subset_right).1
  · apply le_of_locally_restrict_le_smul_pow (n + 1)
    intro K hK p
    obtain ⟨U, hU, hp, hlocal⟩ := exists_open_volume_hausdorff_comparison g K hK p
    refine ⟨U, hU, hp, Measure.le_iff.mpr ?_⟩
    intro S hS
    rw [Measure.restrict_apply hS, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hS]
    exact (hlocal (S ∩ U) (hS.inter hU.measurableSet) inter_subset_right).2

end RicciFlow.Analysis.Integration.Measure
