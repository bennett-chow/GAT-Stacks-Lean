/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Comparison.Convexity.Geodesic
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz

/-! A sharp inner-ball Lipschitz estimate for smooth vector-valued maps.
A minimizing geodesic between points of a ball stays in the doubled ball.
Integrating the actual joint differential along this curve preserves its
operator bound as the Lipschitz constant for the ambient Riemannian distance. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A joint differential bound on the doubled ball controls differences of
vector values on the inner ball, with the actual Riemannian distance. -/
theorem enorm_sub_le_mul_edist_of_differential_bound_on_double_ball
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {r L : ℝ} (hL : 0 ≤ L) {f : M → F}
    (hf : ContMDiffOn I 𝓘(ℝ, F) 1 f (riemannianBallOf g o (2 * r)))
    (hbound : ∀ z ∈ riemannianBallOf g o (2 * r), ∀ v : TangentSpace I z,
      ‖mvfderiv I f z v‖ ≤ L * Real.sqrt (g.inner z v v))
    {x y : M} (hx : x ∈ riemannianBallOf g o r) (hy : y ∈ riemannianBallOf g o r) :
    ‖f y - f x‖ₑ ≤ ENNReal.ofReal L * riemannianEDistOf g x y := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hr : 0 < r := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hx)
  have hxy : riemannianEDist I x y < ENNReal.ofReal (2 * r) := by
    calc
      _ ≤ riemannianEDist I x o + riemannianEDist I o y := riemannianEDist_triangle
      _ < ENNReal.ofReal r + ENNReal.ofReal r :=
        ENNReal.add_lt_add (by rw [riemannianEDist_comm]; exact hx) hy
      _ = _ := by rw [← ENNReal.ofReal_add hr.le hr.le]; congr 1; ring
  have hD : (riemannianEDist I x y).toReal < 2 * r :=
    (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDist_ne_top (I := I) x y)).mp hxy
  have hpath {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      minJoin g hEnorm x y t ∈ riemannianBallOf g o (2 * r) := by
    rcases le_total t (1 / 2) with ht2 | ht2
    · have hleft := minJoin_edist_le g hEnorm x y ht.1
      have hshort : (riemannianEDist I x y).toReal * t ≤ r := by
        nlinarith [ENNReal.toReal_nonneg (a := riemannianEDist I x y)]
      calc
        _ ≤ riemannianEDist I o x + riemannianEDist I x (minJoin g hEnorm x y t) :=
          riemannianEDist_triangle
        _ < ENNReal.ofReal r + ENNReal.ofReal r :=
          ENNReal.add_lt_add_of_lt_of_le (riemannianEDist_ne_top (I := I) _ _)
            hx (hleft.trans (ENNReal.ofReal_le_ofReal hshort))
        _ = _ := by rw [← ENNReal.ofReal_add hr.le hr.le]; congr 1; ring
    · have hright : riemannianEDist I y (minJoin g hEnorm x y t) ≤
          ENNReal.ofReal ((riemannianEDist I x y).toReal * (1 - t)) := by
        have hh := intrinsicGeodesic_riemannianEDist_le g hEnorm x
          (minimizingVec g hEnorm x y) ht.2
        change riemannianEDist I (minJoin g hEnorm x y t) (minJoin g hEnorm x y 1) ≤ _ at hh
        simpa only [minimizingVec_len, minJoin_one, riemannianEDist_comm] using hh
      have hshort : (riemannianEDist I x y).toReal * (1 - t) ≤ r := by
        nlinarith [ENNReal.toReal_nonneg (a := riemannianEDist I x y)]
      calc
        _ ≤ riemannianEDist I o y + riemannianEDist I y (minJoin g hEnorm x y t) :=
          riemannianEDist_triangle
        _ < ENNReal.ofReal r + ENNReal.ofReal r :=
          ENNReal.add_lt_add_of_lt_of_le (riemannianEDist_ne_top (I := I) _ _)
            hy (hright.trans (ENNReal.ofReal_le_ofReal hshort))
        _ = _ := by rw [← ENNReal.ofReal_add hr.le hr.le]; congr 1; ring
  have hopen : IsOpen (riemannianBallOf g o (2 * r)) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hγ : ContMDiffOn 𝓘(ℝ) I 1 (minJoin g hEnorm x y) (Icc (0 : ℝ) 1) :=
    (intrinsicGeodesic_contMDiffOn g hEnorm x (minimizingVec g hEnorm x y)).mono
      (subset_univ _)
  have hvar := Geometry.edist_comp_le_lintegral_of_metric_mfderiv_bound g zero_le_one hL hγ
    (fun t ht => hf.contMDiffAt (hopen.mem_nhds (hpath ht)))
    (fun t ht => hbound _ (hpath ⟨ht.1.le, ht.2.le⟩))
  rw [minJoin_zero, minJoin_one, edist_comm, edist_eq_enorm_sub] at hvar
  apply hvar.trans_eq
  congr 1
  have hspeed (t : ℝ) :
      Real.sqrt (g.inner (minJoin g hEnorm x y t)
        (mfderiv 𝓘(ℝ) I (minJoin g hEnorm x y) t (1 : ℝ))
        (mfderiv 𝓘(ℝ) I (minJoin g hEnorm x y) t (1 : ℝ))) =
        (riemannianEDist I x y).toReal := by
    have hs := intrinsicGeodesic_speedSq_eq g hEnorm x (minimizingVec g hEnorm x y) t
    change g.inner (minJoin g hEnorm x y t)
      (mfderiv 𝓘(ℝ) I (minJoin g hEnorm x y) t (1 : ℝ))
      (mfderiv 𝓘(ℝ) I (minJoin g hEnorm x y) t (1 : ℝ)) = _ at hs
    exact (congrArg Real.sqrt hs).trans (minimizingVec_len g hEnorm x y)
  simp only [hspeed, ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := I) x y)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one, mul_one]
  rfl


/-- A differential bound on the doubled ball gives the same Lipschitz constant
on the inner ball for the canonical ambient Riemannian distance. -/
theorem lipschitzOnWith_of_differential_bound_on_double_ball
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {r L : ℝ} (hL : 0 ≤ L) {f : M → F}
    (hf : ContMDiffOn I 𝓘(ℝ, F) 1 f (riemannianBallOf g o (2 * r)))
    (hbound : ∀ z ∈ riemannianBallOf g o (2 * r), ∀ v : TangentSpace I z,
      ‖mvfderiv I f z v‖ ≤ L * Real.sqrt (g.inner z v v)) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    LipschitzOnWith (Real.toNNReal L) f (Metric.ball o r) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hball : riemannianBallOf g o r = Metric.ball o r := by
    ext z
    change edist o z < ENNReal.ofReal r ↔ dist z o < r
    rw [edist_lt_ofReal, dist_comm]
  intro x hx y hy
  have hh := enorm_sub_le_mul_edist_of_differential_bound_on_double_ball g hg o hL hf hbound
    (hball.symm ▸ hy) (hball.symm ▸ hx)
  change edist (f x) (f y) ≤ ENNReal.ofReal L * riemannianEDistOf g x y
  simpa only [← edist_eq_enorm_sub, riemannianEDistOf_comm g y x] using hh

end DifferentialGeometry
