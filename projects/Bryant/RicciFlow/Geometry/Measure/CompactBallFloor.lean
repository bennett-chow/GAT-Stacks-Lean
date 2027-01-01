/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Measure.BallComparison
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # A uniform volume floor for fixed-radius balls of a compact reference metric -/
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At any fixed positive radius every intrinsic ball of a compact smooth
reference metric carries a common strictly positive volume. -/
theorem exists_pos_le_compact_ball_volume (h : SmoothRiemannianMetric I M) {r : ℝ} (hr : 0 < r) :
    ∃ b : ℝ, 0 < b ∧ ∀ x : M,
      ENNReal.ofReal b ≤ riemannianVolumeMeasure I M h (riemannianBallOf h x r) := by
  classical
  let μ := riemannianVolumeMeasure I M h
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure h
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  let U (x : M) := riemannianBallOf h x (r/2)
  have hopen (x : M) : IsOpen (U x) := isOpen_lt
    (Geometry.Riemannian.continuous_riemannianEDist h x) continuous_const
  have hself (x : M) : x ∈ U x := by
    change riemannianEDistOf h x x < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (half_pos hr)
  obtain ⟨A,hA⟩ := isCompact_univ.elim_finite_subcover U hopen
    (fun x _ => mem_iUnion.mpr ⟨x,hself x⟩)
  have hne : A.Nonempty := by
    obtain ⟨y,hy,_⟩ := mem_iUnion₂.mp (hA (mem_univ (Classical.arbitrary M)))
    exact ⟨y,hy⟩
  obtain ⟨q,hq,hmin⟩ := A.exists_min_image (fun x => μ (U x)) hne
  have hpos : 0 < μ (U q) := (hopen q).measure_pos μ ⟨q,hself q⟩
  refine ⟨(μ (U q)).toReal,ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _),fun x => ?_⟩
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  obtain ⟨y,hy,hx⟩ := mem_iUnion₂.mp (hA (mem_univ x))
  apply (hmin y hy).trans (measure_mono ?_)
  intro z hz
  change riemannianEDistOf h x z < ENNReal.ofReal r
  have hx' : riemannianEDistOf h x y < ENNReal.ofReal (r/2) :=
    (riemannianEDistOf_comm h x y) ▸ hx
  have hh := (riemannianEDistOf_triangle h x y z).trans_lt (ENNReal.add_lt_add hx' hz)
  rwa [← ENNReal.ofReal_add (half_pos hr).le (half_pos hr).le,add_halves] at hh

end DifferentialGeometry.Geometry.Measure
