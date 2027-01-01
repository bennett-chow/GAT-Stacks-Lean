/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.CommonIntrinsicNet
import DifferentialGeometry.Geometry.Metric.QuadraticBounds.Unit

/-!
# Common intrinsic nets for continuous compact metric families

Joint continuity on the actual tangent bundle gives a uniform quadratic bound
on each compact set. Compact neighborhoods then supply the local hypothesis
of the common finite-net theorem. Continuity at any terminal parameter is an
explicit input, not a consequence of proper-slab smoothness.
-/

noncomputable section
open Set Filter Manifold MeasureTheory UniformSpace Bundle
open scoped Topology ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {P : Type*} [TopologicalSpace P] [CompactSpace P]

/-- A jointly continuous compact family of actual metrics is uniformly bounded
above by a fixed metric on each compact subset of the original manifold. -/
theorem exists_uniform_metric_quad_bound_on_compact
    (g : P → SmoothRiemannianMetric I M) (gRef : SmoothRiemannianMetric I M)
    (hcont : Continuous (fun q : P × TangentBundle I M =>
      (g q.1).inner q.2.proj q.2.2 q.2.2))
    {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ p x, x ∈ K → ∀ v : TangentSpace I x,
      (g p).inner x v v ≤ C ^ 2 * gRef.inner x v v := by
  let F (q : P × MetricUnitTangent gRef) : ℝ :=
    (g q.1).inner q.2.val.proj q.2.val.2 q.2.val.2
  have hF : Continuous F := hcont.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨B, hB⟩ :=
    (((isCompact_univ : IsCompact (univ : Set P)).prod
      (metricUnitOn_compact gRef hK)).image hF).isBounded.exists_norm_le
  let C : ℝ := max B 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hBC : B ≤ C ^ 2 := by
    have hBC' : B ≤ C := le_max_left _ _
    nlinarith
  refine ⟨C, hC, ?_⟩
  intro p x hx v
  by_cases hv : v = 0
  · subst v
    simp
  · let s : ℝ := Real.sqrt (gRef.inner x v v)
    have hs : 0 < s := Real.sqrt_pos.mpr (gRef.pos x v hv)
    have hss : s * s = gRef.inner x v v := Real.mul_self_sqrt (gRef.pos x v hv).le
    let w : TangentSpace I x := s⁻¹ • v
    have hw : gRef.inner x w w = 1 := by
      dsimp [w]
      rw [metric_smul2, ← hss]
      field_simp
    let q : MetricUnitTangent gRef := ⟨TotalSpace.mk' E x w, hw⟩
    have hbound : (g p).inner x w w ≤ C ^ 2 := by
      have hb := hB (F (p, q)) ⟨(p, q), ⟨mem_univ _, hx⟩, rfl⟩
      have hle : F (p, q) ≤ B := (le_abs_self _).trans (by simpa using hb)
      exact hle.trans hBC
    have hvec : v = s • w := by simp [w, smul_smul, hs.ne']
    calc
      (g p).inner x v v = s * s * (g p).inner x w w := by
        conv_lhs => rw [hvec]
        rw [metric_smul2]
      _ ≤ s * s * C ^ 2 := mul_le_mul_of_nonneg_left hbound (mul_self_nonneg s)
      _ = C ^ 2 * gRef.inner x v v := by rw [← hss]; ring

/-- A compact continuous parameter family has one quadratic upper bound on
one neighborhood of each point, before choosing the parameter. -/
theorem exists_local_uniform_metric_quad_bound
    (g : P → SmoothRiemannianMetric I M) (gRef : SmoothRiemannianMetric I M)
    (hcont : Continuous (fun q : P × TangentBundle I M =>
      (g q.1).inner q.2.proj q.2.2 q.2.2)) (x : M) :
    ∃ U ∈ 𝓝 x, ∃ C : ℝ, 0 < C ∧ ∀ p y, y ∈ U → ∀ v : TangentSpace I y,
      (g p).inner y v v ≤ C ^ 2 * gRef.inner y v v := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨C, hC, hbound⟩ := exists_uniform_metric_quad_bound_on_compact g gRef hcont hK
  exact ⟨K, hKx, C, hC, hbound⟩

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Joint continuity, actual-volume domination and noncollapse give a single
finite set of original points covering every actual intrinsic completion. -/
theorem exists_common_finite_intrinsic_net_of_continuous_family
    [SigmaCompactSpace M] [PreconnectedSpace M] [Nonempty P]
    (g : P → SmoothRiemannianMetric I M) (gRef : SmoothRiemannianMetric I M)
    (hcont : Continuous (fun q : P × TangentBundle I M =>
      (g q.1).inner q.2.proj q.2.2 q.2.2))
    (Ω : MeasureTheory.Measure M) [IsFiniteMeasure Ω]
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hdom : ∀ p, riemannianVolumeMeasure I M (g p) ≤ Ω)
    (hlower : ∀ p (x : M), ENNReal.ofReal b ≤
      riemannianVolumeMeasure I M (g p)
        {y | riemannianEDistOf (g p) x y < ENNReal.ofReal (r / 4)}) :
    let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    ∃ A : Finset M, ∀ p,
      let : PseudoMetricSpace M := (g p).toPseudoMetricSpace
      ∀ z : Completion M, ∃ x ∈ A, dist z (x : Completion M) < r :=
  exists_common_finite_intrinsic_completion_net g gRef Ω
    (exists_local_uniform_metric_quad_bound g gRef hcont) hr hb hdom hlower

end DifferentialGeometry.Geometry.Measure
