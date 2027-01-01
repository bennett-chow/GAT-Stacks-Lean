/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.LocalIsometryOn
import DifferentialGeometry.Geometry.Comparison.Volume.VolumeNaturality

/-! # Two-sided Riemannian volume distortion on an embedded chart -/
noncomputable section
open Set MeasureTheory TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Measure
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (U : Opens M) : MeasurableSpace U := borel U
private local instance (U : Opens M) : BorelSpace U := ⟨rfl⟩

/-- Bounds for the metric tensor on a measurable part of a locally diffeomorphic
coordinate sheet bound the volume distortion on that same part. -/
theorem chart_volume_distortion (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (e : M → N) (U : Opens M) (he : IsLocalDiffeomorphOn I J ∞ e U) (hi : InjOn e U)
    {K : Set M} (hK : MeasurableSet K) (hKU : K ⊆ U) {A C : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hcomp : ∀ x ∈ K, ∀ v : TangentSpace I x,
      g.inner x v v ≤ A * h.inner (e x) (mfderiv I J e x v) (mfderiv I J e x v) ∧
      h.inner (e x) (mfderiv I J e x v) (mfderiv I J e x v) ≤ C * g.inner x v v) :
    riemannianVolumeMeasure I M g K ≤ ENNReal.ofReal (Real.sqrt (A ^ Module.finrank ℝ E)) *
      riemannianVolumeMeasure J N h (e '' K) ∧
    riemannianVolumeMeasure J N h (e '' K) ≤ ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E)) *
      riemannianVolumeMeasure I M g K := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (isSigmaCompact_of_isOpen I U.isOpen)
  let eU : U → N := fun x => e x
  let hU : IsLocalDiffeomorph I J ∞ eU := isLocalDiffeomorph_restrict_open U he
  let hiU : Function.Injective eU := fun x y h => Subtype.ext (hi x.2 y.2 h)
  let G := localPullMetric h eU hU
  let T : Set U := Subtype.val ⁻¹' K
  have hT : MeasurableSet T := continuous_subtype_val.measurable hK
  have hPull : riemannianVolumeMeasure I U G T = riemannianVolumeMeasure J N h (e '' K) := by
    have h := riemannianVolumeMeasure_image_eq_of_injective_local_isometry G h eU hU hiU
      (fun x v w => localPullMetric_inner h eU hU x v w) hT
    have himg : eU '' T = e '' K := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,hx,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,hKU hx⟩, hx, rfl⟩
    exact himg ▸ h
  have hcomp' (x : U) (hx : x ∈ T) (v : TangentSpace I x) :
      (g.restrictOpen U).inner x v v ≤ A * G.inner x v v ∧
      G.inner x v v ≤ C * (g.restrictOpen U).inner x v v := by
    rw [localPullMetric_inner, mfderiv_restrict_open]
    exact hcomp x hx v
  have hl := riemannianVolumeMeasure_apply_le_of_inner_le_on G (g.restrictOpen U) hT hA
    fun x hx v => (hcomp' x hx v).1
  have hr := riemannianVolumeMeasure_apply_le_of_inner_le_on (g.restrictOpen U) G hT hC
    fun x hx v => (hcomp' x hx v).2
  have hbase : riemannianVolumeMeasure I U (g.restrictOpen U) T = riemannianVolumeMeasure I M g K :=
    riemannianVolumeMeasure_restrictOpen_preimage_of_subset g U hK hKU
  rw [hPull,hbase] at hl hr
  exact ⟨hl,hr⟩

/-- Two-sided domination as measures on the image of a Borel chart window. The map
may be extended arbitrarily outside its coordinate domain as long as it is measurable. -/
theorem chart_volume_map_distortion (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (e : M → N) (U : Opens M)
    (he : IsLocalDiffeomorphOn I J ∞ e U) (hi : InjOn e U) (hm : Measurable e)
    {K : Set M} (hK : MeasurableSet K) (hKU : K ⊆ U) {A C : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hcomp : ∀ x ∈ K, ∀ v : TangentSpace I x,
      g.inner x v v ≤ A * h.inner (e x) (mfderiv I J e x v) (mfderiv I J e x v) ∧
      h.inner (e x) (mfderiv I J e x v) (mfderiv I J e x v) ≤ C * g.inner x v v) :
    let m := ((riemannianVolumeMeasure I M g).restrict K).map e
    let n := (riemannianVolumeMeasure J N h).restrict (e '' K)
    m ≤ ENNReal.ofReal (Real.sqrt (A ^ Module.finrank ℝ E)) • n ∧
      n ≤ ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E)) • m := by
  have bound (T : Set N) (hT : MeasurableSet T) :=
    chart_volume_distortion g h e U he hi ((hm hT).inter hK) (inter_subset_right.trans hKU) hA hC
      (fun x hx => hcomp x hx.2)
  have heq (T : Set N) : e '' (e ⁻¹' T ∩ K) = T ∩ e '' K := image_preimage_inter e K T
  constructor <;> apply Measure.le_iff.mpr <;> intro T hT
  · simpa only [Measure.smul_apply, smul_eq_mul, Measure.map_apply hm hT,
      Measure.restrict_apply hT, Measure.restrict_apply (hm hT), heq] using (bound T hT).1
  · simpa only [Measure.smul_apply, smul_eq_mul, Measure.map_apply hm hT,
      Measure.restrict_apply hT, Measure.restrict_apply (hm hT), heq] using (bound T hT).2

end DifferentialGeometry.Geometry.Measure
