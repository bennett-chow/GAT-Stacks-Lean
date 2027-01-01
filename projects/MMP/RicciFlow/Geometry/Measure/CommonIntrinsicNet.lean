/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.CommonIntrinsicCore
import DifferentialGeometry.Geometry.Metric.LocalChartDistance
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal

/-!
# Common finite regular nets from native local metric bounds

Uniform quadratic bounds control actual distances on one neighborhood before
the metric index. Compactness chooses finitely many original centers, and
the common-core theorem extends this finite net to every actual completion.
-/

noncomputable section
open Set Filter Manifold MeasureTheory UniformSpace Bundle
open scoped Topology ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A uniform local quadratic bound controls actual distances on one original
neighborhood, chosen before every index in the metric family. -/
theorem eventually_forall_intrinsic_edist_lt_of_local_quad [RegularSpace M]
    {ι : Type*} (g : ι → SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) (x : M) {U : Set M} (hU : U ∈ 𝓝 x)
    {C : ℝ} (hC : 0 < C)
    (hquad : ∀ i y, y ∈ U → ∀ v : TangentSpace I y,
      (g i).inner y v v ≤ C ^ 2 * gRef.inner y v v)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ y in 𝓝 x, ∀ i, riemannianEDistOf (g i) x y < ENNReal.ofReal r := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨gRef.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨gRef.inner, gRef.contMDiff.continuous, fun _ _ _ => rfl⟩
  obtain ⟨δ, hδ, hstay⟩ := Geometry.Metric.exists_pos_short_path_mapsTo gRef x U hU
  let R : ENNReal := min δ (ENNReal.ofReal (r / C))
  have hR : 0 < R := lt_min (by exact_mod_cast hδ)
    (ENNReal.ofReal_pos.mpr (div_pos hr hC))
  filter_upwards [eventually_riemannianEDist_lt I x hR] with y hy
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_edistOf_lt gRef hy
  have hγU : MapsTo γ (Icc (0 : ℝ) 1) U := by
    apply hstay γ hγ
    · rw [hγ0, riemannianEDistOf_self]
      exact_mod_cast hδ
    · exact hlen.trans_le (min_le_left _ _)
  intro i
  have hcomp : metricPathELength (g i) γ 0 1 ≤
      ENNReal.ofReal C * metricPathELength gRef γ 0 1 := by
    rw [metricPathELength_eq, metricPathELength_eq,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' measurableSet_Ioo
    intro t ht
    have hb := Real.sqrt_le_sqrt (hquad i (γ t) (hγU ⟨ht.1.le, ht.2.le⟩)
      (mfderiv 𝓘(ℝ, ℝ) I γ t 1))
    rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC.le] at hb
    rw [← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal hb
  have hd := (edistOf_le_metricPathELength (g i) zero_le_one hγ).trans hcomp
  rw [hγ0, hγ1] at hd
  apply hd.trans_lt
  calc
    ENNReal.ofReal C * metricPathELength gRef γ 0 1 <
        ENNReal.ofReal C * ENNReal.ofReal (r / C) :=
      ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top
        (hlen.trans_le (min_le_right _ _))
    _ = ENNReal.ofReal r := by rw [← ENNReal.ofReal_mul hC.le, mul_div_cancel₀ r hC.ne']

/-- One finite set of original core points is a net on the fixed compact core
simultaneously for every actual metric in the family. -/
theorem exists_common_finite_intrinsic_net_on_compact
    [FiniteDimensional ℝ E] [T2Space M]
    {ι : Type*} (g : ι → SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K)
    (hupper : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∃ C : ℝ, 0 < C ∧
      ∀ i y, y ∈ U → ∀ v : TangentSpace I y,
        (g i).inner y v v ≤ C ^ 2 * gRef.inner y v v)
    {r : ℝ} (hr : 0 < r) :
    ∃ A : Finset M, (↑A : Set M) ⊆ K ∧
      ∀ i x, x ∈ K → ∃ y ∈ A, riemannianEDistOf (g i) x y < ENNReal.ofReal r := by
  classical
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let V (x : M) := {y | ∀ i, riemannianEDistOf (g i) x y < ENNReal.ofReal r}
  have hV (x : M) (hx : x ∈ K) : V x ∈ 𝓝 x := by
    obtain ⟨U, hU, C, hC, hquad⟩ := hupper x hx
    exact eventually_forall_intrinsic_edist_lt_of_local_quad g gRef x hU hC hquad hr
  obtain ⟨A, hAK, hcover⟩ := hK.elim_nhds_subcover V hV
  refine ⟨A, hAK, ?_⟩
  intro i x hx
  obtain ⟨y, hyA, hxy⟩ := mem_iUnion₂.mp (hcover hx)
  refine ⟨y, hyA, ?_⟩
  simpa only [riemannianEDistOf_comm] using hxy i

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Finite domination, original-volume noncollapse and local uniform metric
bounds produce one finite original net for every actual intrinsic completion. -/
theorem exists_common_finite_intrinsic_completion_net
    [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
    {ι : Type*} [Nonempty ι] (g : ι → SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) (Ω : MeasureTheory.Measure M) [IsFiniteMeasure Ω]
    (hupper : ∀ x : M, ∃ U ∈ 𝓝 x, ∃ C : ℝ, 0 < C ∧
      ∀ i y, y ∈ U → ∀ v : TangentSpace I y,
        (g i).inner y v v ≤ C ^ 2 * gRef.inner y v v)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hdom : ∀ i, riemannianVolumeMeasure I M (g i) ≤ Ω)
    (hlower : ∀ i (x : M), ENNReal.ofReal b ≤
      riemannianVolumeMeasure I M (g i)
        {y | riemannianEDistOf (g i) x y < ENNReal.ofReal (r / 4)}) :
    let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    ∃ A : Finset M, ∀ i,
      let : PseudoMetricSpace M := (g i).toPseudoMetricSpace
      ∀ z : Completion M, ∃ x ∈ A, dist z (x : Completion M) < r := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  dsimp only
  have hlower' (i : ι) (x : M) : ENNReal.ofReal b ≤
      riemannianVolumeMeasure I M (g i)
        {y | riemannianEDistOf (g i) x y < ENNReal.ofReal (r / 2 / 2)} := by
    simpa only [show r / 2 / 2 = r / 4 by ring] using hlower i x
  obtain ⟨K, hK, _, hnet⟩ :=
    exists_common_compact_intrinsic_core g Ω (half_pos hr) hb hdom hlower'
  obtain ⟨A, _, hA⟩ := exists_common_finite_intrinsic_net_on_compact g gRef hK
    (fun x _ => hupper x) (half_pos hr)
  refine ⟨A, ?_⟩
  intro i
  let : PseudoMetricSpace M := (g i).toPseudoMetricSpace
  intro z
  obtain ⟨x, hx, hzx⟩ := hnet i z
  obtain ⟨y, hy, hxy⟩ := hA i x hx
  have hxy' : dist (x : Completion M) (y : Completion M) < r / 2 := by
    rw [← (g i).toPseudoMetricSpace_edist, ← Completion.edist_eq x y, edist_dist] at hxy
    exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hr)).mp hxy
  refine ⟨y, hy, ?_⟩
  calc
    dist z (y : Completion M) ≤ dist z (x : Completion M) +
        dist (x : Completion M) (y : Completion M) := dist_triangle _ _ _
    _ < r / 2 + r / 2 := add_lt_add hzx hxy'
    _ = r := add_halves r

end DifferentialGeometry.Geometry.Measure
