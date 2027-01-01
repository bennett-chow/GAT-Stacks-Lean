/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.ImageVolume
import RicciFlow.CheegerNaber2015.Splitting.Component
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.BallGradientLipschitz

/-! Euclidean image-volume estimate (4.15) from actual splitting gradients. -/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)] [ConnectedSpace M]

/-- A gradient bound on an open ball controls oscillation along every segment
from its center. All points used along the segment stay in that ball. -/
theorem abs_sub_le_radius_mul_of_gradient_bound (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (p : M) {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (riemannianBallOf g p r))
    (hb : ∀ x ∈ riemannianBallOf g p r, Real.sqrt (normGradSqFun g f x) ≤ L)
    {y : M} (hy : y ∈ riemannianBallOf g p r) : |f y - f p| ≤ r * L := by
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
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      minJoin g hEnorm p y t ∈ riemannianBallOf g p r := by
    change riemannianEDist I p (minJoin g hEnorm p y t) < ENNReal.ofReal r
    apply lt_of_le_of_lt _ (show riemannianEDist I p y < ENNReal.ofReal r from hy)
    apply (minJoin_edist_le g hEnorm p y ht.1).trans
    exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right ENNReal.toReal_nonneg ht.2)).trans
      ENNReal.ofReal_toReal_le
  have hopen : IsOpen (riemannianBallOf g p r) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hvar := enorm_sub_le_lintegral_gradient_minJoin g hEnorm p y
    (fun t ht => hf.contMDiffAt (hopen.mem_nhds (hpath t ht)))
  have he : ‖f y - f p‖ₑ ≤ ENNReal.ofReal r * ENNReal.ofReal L := by
    apply hvar.trans
    apply mul_le_mul' (show riemannianEDist I p y ≤ ENNReal.ofReal r from le_of_lt hy)
    apply le_trans (setLIntegral_mono' (g := fun _ => ENNReal.ofReal L) measurableSet_Icc ?_)
    · simp
    · intro t ht
      exact ENNReal.ofReal_le_ofReal (hb _ (hpath t ht))
  rw [← ENNReal.ofReal_mul hr.le, ← ofReal_norm, Real.norm_eq_abs] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr.le hL)).mp he

/-- A splitting map on B_R(p) sends the smaller radius-r ball to a set of
Euclidean outer volume at most (2r(1+ε))^k, including k = 0. -/
theorem IsComponentSplittingOnBall.volume_image_le
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {R r ε : ℝ} (h : IsComponentSplittingOnBall g u p R ε)
    (hr : 0 < r) (hrR : r ≤ R) :
    volume (euclideanTuple u '' riemannianBallOf g p r) ≤
      ENNReal.ofReal ((2 * (r * (1 + ε))) ^ k) := by
  have hsub := riemannianBallOf_mono g p hrR
  have hε : 0 ≤ 1 + ε := by linarith [h.tolerance_pos]
  apply volume_image_euclideanTuple_le_of_coord_bound u _ (fun a => u a p) (mul_nonneg hr.le hε)
  intro y hy a
  exact abs_sub_le_radius_mul_of_gradient_bound g hg p hr hε
    (((h.smooth a).mono hsub).of_le (by simp)) (fun x hx => h.gradient a x (hsub hx)) hy

end DifferentialGeometry
