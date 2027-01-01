/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.CompactCoefficientBounds
import DifferentialGeometry.Geometry.Metric.QuadraticBounds.Compact
import DifferentialGeometry.Geometry.Metric.Family.UniformEquivalence

/-! SOURCE candidate deriving metric constants on a compact spatial subset, without
assuming the entire original manifold compact. Unit-bundle compactness is reused. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff Manifold Topology
namespace Pro.MovingMass
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Compact spatial and temporal parameters produce both metric comparisons. Positive
dimension, a nonempty unit sphere, connectedness, and ambient compactness are not inputs. -/
theorem compact_metric_equivalence_source
    (G : ℝ → SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I M)
    {T : Set ℝ} (hT : IsCompact T) {K : Set M} (hK : IsCompact K)
    (hG : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 T
      (fun t x => metricTensorField (I := I) (G t) x)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ T, ∀ x ∈ K, ∀ v : TangentSpace I x,
      C⁻¹ * h.inner x v v ≤ (G t).inner x v v ∧
        (G t).inner x v v ≤ C * h.inner x v v := by
  let U := {p : MetricUnitTangent (I := I) (M := M) h | MetricUnitTangent.base p ∈ K}
  let P := T × U
  let : CompactSpace T := isCompact_iff_compactSpace.mp hT
  let : CompactSpace U := isCompact_iff_compactSpace.mp (metricUnitOn_compact h hK)
  let q : P → ℝ := fun p => (G p.1.val).inner (MetricUnitTangent.base p.2.val)
    (MetricUnitTangent.vec p.2.val) (MetricUnitTangent.vec p.2.val)
  have hquad : Continuous (metricTimeBundleQuad (I := I) (M := M) G T) := by
    exact (tensor0SFamily_quadCont hG).congr (fun _ => rfl)
  have hq : Continuous q :=
    (metricUnitTimeSlabRefQuad_cont_of_bundle G T h hquad).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hpos : ∀ p : P, 0 < q p := by
    intro p
    apply (G p.1.val).pos
    intro hz
    have he := MetricUnitTangent.unit p.2.val
    rw [hz] at he
    simp at he
  have hqi : Continuous (fun p => (q p)⁻¹) := hq.inv₀ (fun p => (hpos p).ne')
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuousOn
  obtain ⟨Ri,hRi⟩ := isCompact_univ.exists_bound_of_continuousOn hqi.continuousOn
  let C := max 1 (max R Ri)
  have hC : 1 ≤ C := le_max_left _ _
  have hCp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hunit : ∀ p : P, C⁻¹ ≤ q p ∧ q p ≤ C := by
    intro p
    have huR : |q p| ≤ R := by
      simpa only [Real.norm_eq_abs] using hR p (mem_univ p)
    have hiR : |(q p)⁻¹| ≤ Ri := by
      simpa only [Real.norm_eq_abs] using hRi p (mem_univ p)
    have hu : q p ≤ C := (le_abs_self _).trans
      (huR.trans ((le_max_left R Ri).trans (le_max_right 1 _)))
    have hi : (q p)⁻¹ ≤ C := (le_abs_self _).trans
      (hiR.trans ((le_max_right R Ri).trans (le_max_right 1 _)))
    have hmul : 1 ≤ C * q p := (div_le_iff₀ (hpos p)).mp
      (by simpa only [one_div] using hi)
    have hlo : C⁻¹ ≤ q p := by
      rw [inv_eq_one_div, div_le_iff₀ hCp]
      simpa only [mul_comm] using hmul
    exact ⟨hlo,hu⟩
  refine ⟨C,hC,?_⟩
  intro t ht x hx v
  by_cases hv : v = 0
  · subst v
    simp
  have hrv : 0 < h.inner x v v := h.pos x v hv
  let r := Real.sqrt (h.inner x v v)
  have hrp : 0 < r := Real.sqrt_pos.mpr hrv
  have hrne : r ≠ 0 := hrp.ne'
  have hrr : r * r = h.inner x v v := by
    simpa only [r,sq] using Real.sq_sqrt hrv.le
  let u : TangentSpace I x := r⁻¹ • v
  have hu : h.inner x u u = 1 := by
    rw [show u = r⁻¹ • v from rfl, metric_smul2, ← hrr]
    field_simp
  let p : P := (⟨t,ht⟩,⟨⟨(⟨x,u⟩ : TangentBundle I M),hu⟩,hx⟩)
  have hp := hunit p
  change C⁻¹ ≤ (G t).inner x u u ∧ (G t).inner x u u ≤ C at hp
  have hvu : r • u = v := by simp [u,smul_smul,hrne]
  have hscale : (G t).inner x v v = r*r*(G t).inner x u u := by
    conv_lhs => rw [← hvu]
    rw [metric_smul2]
  constructor
  · rw [← hrr,hscale]
    nlinarith [mul_le_mul_of_nonneg_left hp.1 (mul_nonneg hrp.le hrp.le)]
  · rw [← hrr,hscale]
    nlinarith [mul_le_mul_of_nonneg_left hp.2 (mul_nonneg hrp.le hrp.le)]

/-- Actual solution smoothness supplies the preceding native continuity premise. -/
theorem compactMetric_source_candidate {D : RealTimeInterval} :
    CompactMetricContract (I := I) (M := M) (D := D) := by
  intro S hS a b hab hreg K hK
  exact compact_metric_equivalence_source S.base.metric (S.base.metric a)
    isCompact_Icc hK
    (metricTensor_cont_restrict_of_metricFamilySmoothOn S.base.metric hS.smoothMetric
      (hreg.trans D.regular_subset))
end Pro.MovingMass
