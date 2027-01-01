/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Agreement
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.Basic

/-!
# Canonical exponential balls for an explicit complete metric

The metric, its distance and its tangent norm stay explicit. The private
radial-law bridge installs Riemannian instances only for the selected metric.
A minimizing preimage identifies the distance on every injective metric disk.
These lemmas require no chosen continuous injectivity-radius function and no
family-wide metric norm. They provide no uniform radius or smooth inverse.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison (gBall)

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem actual_complete_radial_laws
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g) (p : M) :
    (∀ v : TangentSpace I p, riemannianEDistOf g p (expMap g p v) ≤
      ENNReal.ofReal (Real.sqrt (g.inner p v v))) ∧
    (∀ q : M, riemannianEDistOf g p q ≠ ⊤ →
      ∃ v : TangentSpace I p, expMap g p v = q ∧
        Real.sqrt (g.inner p v v) = (riemannianEDistOf g p q).toReal) := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  constructor
  · intro v
    change riemannianEDist I p (expMap g p v) ≤ _
    rw [expMap_eq_expMapIntrinsic g hEnorm]
    have h := intrinsicGeodesic_riemannianEDist_le g hEnorm p v
      (s := 0) (t := 1) zero_le_one
    simpa only [intrinsicGeodesic_zero, ← expMapIntrinsic_def,
      sub_zero, mul_one] using h
  · intro q hq
    change riemannianEDist I p q ≠ ⊤ at hq
    obtain ⟨v, hv, hn⟩ := minExp_of_ne_top g hEnorm p q hq
    refine ⟨v, ?_, hn⟩
    rw [expMap_eq_expMapIntrinsic g hEnorm]
    exact hv

/-- The canonical exponential sends its actual metric-norm ball onto the actual
Riemannian distance ball. Completeness supplies minimizing preimages; injectivity
is not needed, and nonpositive radii give empty balls. -/
theorem image_expMap_gBall
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g) (p : M) (r : ℝ) :
    expMap g p '' gBall g p r = riemannianBallOf g p r := by
  obtain ⟨hle, hmin⟩ := actual_complete_radial_laws g hcomplete p
  ext q
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (hle v).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.sqrt_nonneg _)).mpr hv)
  · intro hq
    obtain ⟨v, hv, hn⟩ := hmin q (ne_top_of_lt hq)
    refine ⟨v, ?_, hv⟩
    change Real.sqrt (g.inner p v v) < r
    rw [hn]
    exact ENNReal.toReal_lt_of_lt_ofReal hq

/-- On any metric-norm ball where the canonical exponential is injective,
the distance of its image from the center equals the actual tangent norm. -/
theorem riemannianEDistOf_expMap_eq_of_injOn_gBall
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g) (p : M) {r : ℝ}
    (hinj : InjOn (expMap g p) (gBall g p r))
    {v : TangentSpace I p} (hv : Real.sqrt (g.inner p v v) < r) :
    riemannianEDistOf g p (expMap g p v) =
      ENNReal.ofReal (Real.sqrt (g.inner p v v)) := by
  obtain ⟨hle, hmin⟩ := actual_complete_radial_laws g hcomplete p
  have hd : riemannianEDistOf g p (expMap g p v) < ENNReal.ofReal r :=
    (hle v).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.sqrt_nonneg _)).mpr hv)
  obtain ⟨w, hw, hn⟩ := hmin (expMap g p v) (ne_top_of_lt hd)
  have hwr : Real.sqrt (g.inner p w w) < r := by
    rw [hn]
    exact ENNReal.toReal_lt_of_lt_ofReal hd
  have hwv : w = v := hinj hwr hv hw
  rw [hwv] at hn
  rw [hn, ENNReal.ofReal_toReal (ne_top_of_lt hd)]

end DifferentialGeometry.Geometry.Riemannian.Exponential
