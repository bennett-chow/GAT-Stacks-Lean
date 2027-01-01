/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.BasedBallScale
import CheegerColdingNaber.Topology.MetricSpace.GHScaleTransport
import CheegerColdingNaber.Topology.MetricSpace.Rescale
import CheegerColdingNaber.Topology.MetricSpace.L2Product
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.GromovHausdorff
import CheegerColdingNaber.Geometry.Comparison.UnitBallProductApproximation
import CheegerColdingNaber.Analysis.Elliptic.OriginalRadiusGradientTolerance
import CheegerColdingNaber.Geometry.Metric.Rescaling

/-! Rescaling a Euclidean metric product, including its real coordinate. -/
noncomputable section
open WithLp Metric
namespace Metric

private def l2ProductScaleMap {Y : Type*} (R : ℝ) (p : WithLp 2 (ℝ × Y)) :
    WithLp 2 (ℝ × Y) := toLp 2 (p.fst / R, p.snd)

private theorem l2ProductScaleMap_surjective {Y : Type*} {R : ℝ} (hR : 0 < R) :
    Function.Surjective (l2ProductScaleMap (Y := Y) R) := by
  intro p
  refine ⟨toLp 2 (R * p.fst, p.snd), ?_⟩
  apply (WithLp.ofLp_injective 2)
  apply Prod.ext
  · change R * p.fst / R = p.fst
    field_simp
  · rfl

private theorem l2ProductScaleMap_distance
    {Y : Type*} [dY : MetricSpace Y] {R : ℝ} (hR : 0 < R) :
    let dP : MetricSpace (WithLp 2 (ℝ × Y)) := inferInstance
    letI : MetricSpace Y := dY.rescale R hR
    ∀ p q : WithLp 2 (ℝ × Y),
      dist p q = R * @dist (WithLp 2 (ℝ × Y)) dP.toDist
        (l2ProductScaleMap R p) (l2ProductScaleMap R q) := by
  let dP : MetricSpace (WithLp 2 (ℝ × Y)) := inferInstance
  have hsq (p q : WithLp 2 (ℝ × Y)) :
      @dist _ dP.toDist (l2ProductScaleMap R p) (l2ProductScaleMap R q) ^ 2 =
        ((p.fst - q.fst) / R) ^ 2 + @dist Y dY.toDist p.snd q.snd ^ 2 := by
    rw [WithLp.prod_dist_sq_eq_of_L2]
    change dist (p.fst / R) (q.fst / R) ^ 2 + dist p.snd q.snd ^ 2 = _
    rw [Real.dist_eq, sq_abs, ← sub_div]
  let : MetricSpace Y := dY.rescale R hR
  dsimp only
  intro p q
  have hp := WithLp.prod_dist_sq_eq_of_L2 p q
  change dist p q ^ 2 = dist p.fst q.fst ^ 2 +
    (R * @dist Y dY.toDist p.snd q.snd) ^ 2 at hp
  rw [Real.dist_eq, sq_abs] at hp
  have hq := hsq p q
  have hscaled : (R * @dist _ dP.toDist
      (l2ProductScaleMap R p) (l2ProductScaleMap R q)) ^ 2 = dist p q ^ 2 := by
    rw [mul_pow, hq, hp]
    field_simp
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hR.le (@dist_nonneg _ dP.toPseudoMetricSpace _ _))).mp
  exact hscaled.symm
end Metric

/-! Transport of an actual unit-ball product approximation to another scale. -/
noncomputable section
open Set Metric WithLp GromovHausdorff
namespace Metric

private theorem ghDist_product_closedBall_scale_transfer
    {X X' Y : Type*} [mX : MetricSpace X] [ProperSpace X]
    [mX' : MetricSpace X'] [ProperSpace X'] [dY : MetricSpace Y] [CompactSpace Y]
    {R : ℝ} (hR : 0 < R) (f : X' → X) (hf : Function.Surjective f)
    (hfd : ∀ x y, dist x y = R * dist (f x) (f y)) (o : X') (y₀ : Y) :
    let p : WithLp 2 (ℝ × Y) := toLp 2 (0, y₀)
    letI : Nonempty (closedBall (f o) (1 : ℝ)) :=
      ⟨⟨f o, mem_closedBall_self (by norm_num)⟩⟩
    letI : Nonempty (closedBall p (1 : ℝ)) := ⟨⟨p, mem_closedBall_self (by norm_num)⟩⟩
    let e := ghDist (closedBall (f o) (1 : ℝ)) (closedBall p (1 : ℝ))
    letI : MetricSpace Y := dY.rescale R hR
    letI : Nonempty (closedBall o R) := ⟨⟨o, mem_closedBall_self hR.le⟩⟩
    letI : Nonempty (closedBall p R) := ⟨⟨p, mem_closedBall_self hR.le⟩⟩
    ghDist (closedBall o R) (closedBall p R) ≤ R * e := by
  let dP : MetricSpace (WithLp 2 (ℝ × Y)) := inferInstance
  let p : WithLp 2 (ℝ × Y) := toLp 2 (0, y₀)
  let : Nonempty (closedBall (f o) (1 : ℝ)) :=
    ⟨⟨f o, mem_closedBall_self (by norm_num)⟩⟩
  let : Nonempty (closedBall p (1 : ℝ)) := ⟨⟨p, mem_closedBall_self (by norm_num)⟩⟩
  let e := ghDist (closedBall (f o) (1 : ℝ)) (closedBall p (1 : ℝ))
  let H (q : WithLp 2 (ℝ × Y)) : ℝ :=
    let : Nonempty (closedBall q (1 : ℝ)) := ⟨⟨q, mem_closedBall_self (by norm_num)⟩⟩
    ghDist (closedBall (f o) (1 : ℝ)) (closedBall q (1 : ℝ))
  have hp : l2ProductScaleMap R p = p := by
    apply WithLp.ofLp_injective 2
    change (0 / R, y₀) = (0, y₀)
    rw [zero_div]
  have hd := l2ProductScaleMap_distance (dY := dY) hR
  let : MetricSpace Y := dY.rescale R hR
  let : Nonempty (closedBall o R) := ⟨⟨o, mem_closedBall_self hR.le⟩⟩
  let : Nonempty (closedBall p R) := ⟨⟨p, mem_closedBall_self hR.le⟩⟩
  let dPscaled : MetricSpace (WithLp 2 (ℝ × Y)) := WithLp.instProdMetricSpace 2 ℝ Y
  have hd' : ∀ p q : WithLp 2 (ℝ × Y), dist p q = R *
      @dist _ dP.toDist (l2ProductScaleMap R p) (l2ProductScaleMap R q) := hd
  have hbound := @ghDist_closedBall_le_mul_of_surjective_distance_scaling
    X (WithLp 2 (ℝ × Y)) X' (WithLp 2 (ℝ × Y))
    mX inferInstance dP (by let : MetricSpace Y := dY; infer_instance)
    mX' inferInstance dPscaled inferInstance R hR f (l2ProductScaleMap R)
    hf (l2ProductScaleMap_surjective hR) hfd hd' o p
  change _ ≤ R * H (l2ProductScaleMap R p) at hbound
  change _ ≤ R * H p
  exact hbound.trans_eq (congrArg (fun t : ℝ => R * t) (congrArg H hp))
end Metric

/-! Product approximation at every positive radius, with one dimensional tolerance. -/
noncomputable section
universe uE uH uM
open Bundle Manifold Set MeasureTheory Metric GromovHausdorff
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Curvature Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private theorem radius_product_proper
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M) :
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : PseudoMetricSpace M := g.toPseudoMetricSpace
    ProperSpace M := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  by_cases hn : Module.finrank ℝ E = 0
  · let : Subsingleton M := subsingleton_of_preconnected_of_finrank_eq_zero I hn
    infer_instance
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
    let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
    let : T2Space (TangentBundle I M) := inferInstance
    exact hg.properSpace_toPseudoMetricSpace

/-- The same constants work at every positive radius after scaling the actual
metric, both compact balls, and the Euclidean product factor. -/
theorem exists_ball_product_approximation_constants
    (n : ℕ) (hn2 : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ L : ℝ, 0 < L ∧
      ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E], Module.finrank ℝ E = n →
      ∀ (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
        (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g),
      ∀ (o p₁ p₂ : M) (R : ℝ) (hR : 0 < R),
        ricciBoundedBelowOn g (riemannianBallOf g o (2 * L * R))
          (((n - 1 : ℕ) : ℝ) * (-τ) / R ^ 2) →
        L * R ≤ (riemannianEDistOf g o p₁).toReal →
        L * R ≤ (riemannianEDistOf g o p₂).toReal →
        (riemannianEDistOf g p₁ o).toReal + (riemannianEDistOf g p₂ o).toReal -
          (riemannianEDistOf g p₁ p₂).toReal ≤ τ * R →
        letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
        letI : PseudoMetricSpace M := g.toPseudoMetricSpace
        letI : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
        letI : ProperSpace M := radius_product_proper g hg o
        ∃ (Y : Type uM) (dY : MetricSpace Y),
          letI := dY
          ∃ (cY : CompactSpace Y) (y₀ : Y),
            letI := cY
            let p : WithLp 2 (ℝ × Y) := WithLp.toLp 2 (0, y₀)
            letI : Nonempty (closedBall o R) :=
              ⟨⟨o, mem_closedBall_self hR.le⟩⟩
            letI : Nonempty (closedBall p R) :=
              ⟨⟨p, mem_closedBall_self hR.le⟩⟩
            ghDist (closedBall o R) (closedBall p R) ≤ ε * R := by
  obtain ⟨τ, hτ, L, hL, hunit⟩ :=
    exists_unit_ball_product_approximation_constants.{uE, uH, uM} n hn2 hε
  refine ⟨τ, hτ, L, hL, ?_⟩
  intro E _ _ _ hn H _ I _ M _ _ _ _ _ _ g hg o p₁ p₂ R hR hRic hfar₁ hfar₂ hbase
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let a := (R⁻¹) ^ 2
  have ha : 0 < a := sq_pos_of_pos (inv_pos.mpr hR)
  let g' := scaleMetric a ha g
  have hg' : RiemannianMetricComplete g' := hg.scaleMetric a ha
  have hball (t : ℝ) : riemannianBallOf g' o t = riemannianBallOf g o (t * R) := by
    have hh := riemannianBallOf_scaleMetric a ha g o (t * R)
    have heq : Real.sqrt a * (t * R) = t := by
      rw [show Real.sqrt a = R⁻¹ from Real.sqrt_sq (inv_nonneg.mpr hR.le)]
      field_simp
    rwa [heq] at hh
  have hd (x y : M) : (riemannianEDistOf g' x y).toReal =
      (riemannianEDistOf g x y).toReal / R := by
    change (riemannianEDistOf (scaleMetric a ha g) x y).toReal = _
    rw [edistOf_scale, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg a),
      show Real.sqrt a = R⁻¹ from Real.sqrt_sq (inv_nonneg.mpr hR.le)]
    ring
  have hRic' : ricciBoundedBelowOn g' (riemannianBallOf g' o (2 * L))
      (((n - 1 : ℕ) : ℝ) * (-τ)) := by
    intro x hx v
    change _ * (scaleMetric a ha g).inner x v v ≤ ricciTensor (scaleMetric a ha g) x v v
    rw [scaleMetric_inner, ricciTensor_scaleMetric]
    have hx' : x ∈ riemannianBallOf g o (2 * L * R) := by rwa [hball] at hx
    convert hRic x hx' v using 1
    dsimp only [a]
    ring
  have hfar₁' : L ≤ (riemannianEDistOf g' o p₁).toReal := by
    rw [hd, le_div_iff₀ hR]
    exact hfar₁
  have hfar₂' : L ≤ (riemannianEDistOf g' o p₂).toReal := by
    rw [hd, le_div_iff₀ hR]
    exact hfar₂
  have hbase' : (riemannianEDistOf g' p₁ o).toReal +
      (riemannianEDistOf g' p₂ o).toReal - (riemannianEDistOf g' p₁ p₂).toReal ≤ τ := by
    simp only [hd]
    rw [← add_div, ← sub_div, div_le_iff₀ hR]
    exact hbase
  have hout := hunit E hn H I M g' hg' o p₁ p₂ hRic' hfar₁' hfar₂' hbase'
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let mOrig : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : MetricSpace M := mOrig
  have hpOrig : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : PseudoMetricSpace M := g'.toPseudoMetricSpace
  let mScaled : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : MetricSpace M := mScaled
  have hpScaled : ProperSpace M := hg'.properSpace_toPseudoMetricSpace
  let : ProperSpace M := hpScaled
  have hfd : ∀ x y : M, @dist M mOrig.toDist x y = R * @dist M mScaled.toDist x y := by
    intro x y
    change (riemannianEDistOf g x y).toReal = R * (riemannianEDistOf g' x y).toReal
    rw [hd]
    field_simp
  obtain ⟨Y, dY, cY, y₀, hGH⟩ := hout
  let : MetricSpace Y := dY
  let : CompactSpace Y := cY
  let p : WithLp 2 (ℝ × Y) := WithLp.toLp 2 (0, y₀)
  let : Nonempty (closedBall o (1 : ℝ)) := ⟨⟨o, mem_closedBall_self (by norm_num)⟩⟩
  let : Nonempty (closedBall p (1 : ℝ)) := ⟨⟨p, mem_closedBall_self (by norm_num)⟩⟩
  have htransfer := @Metric.ghDist_product_closedBall_scale_transfer M M Y
    mScaled hpScaled mOrig hpOrig dY cY R hR id Function.surjective_id hfd o y₀
  have hmul := mul_le_mul_of_nonneg_left hGH hR.le
  refine ⟨Y, dY.rescale R hR, cY, y₀, ?_⟩
  exact htransfer.trans (by simpa only [id_eq, mul_comm] using hmul)
end DifferentialGeometry

/-! Transport of actual based product maps through positive metric scaling. -/
noncomputable section
open Set Metric WithLp
namespace Metric

private theorem based_product_closedBall_scale_transfer
    {X X' Y : Type*} [mX : MetricSpace X] [mX' : MetricSpace X'] [dY : MetricSpace Y]
    {R ε : ℝ} (hR : 0 < R) (f : X' → X) (hf : Function.Surjective f)
    (hfd : ∀ x y, dist x y = R * dist (f x) (f y)) (o : X') (y₀ : Y) :
    let p : WithLp 2 (ℝ × Y) := toLp 2 (0, y₀)
    ∀ F : closedBall (f o) (1 : ℝ) → closedBall p (1 : ℝ),
      F ⟨f o, mem_closedBall_self (by norm_num)⟩ =
        ⟨p, mem_closedBall_self (by norm_num)⟩ →
      (∀ x y, |dist (F x) (F y) - dist x y| ≤ ε) →
      (∀ y, ∃ x, dist (F x) y ≤ ε) →
      letI : MetricSpace Y := dY.rescale R hR
      ∃ F' : closedBall o R → closedBall p R,
        F' ⟨o, mem_closedBall_self hR.le⟩ = ⟨p, mem_closedBall_self hR.le⟩ ∧
        (∀ x y, |dist (F' x) (F' y) - dist x y| ≤ R * ε) ∧
        ∀ y, ∃ x, dist (F' x) y ≤ R * ε := by
  dsimp only
  intro F hF0 hFd hFden
  let dP : MetricSpace (WithLp 2 (ℝ × Y)) := WithLp.instProdMetricSpace 2 ℝ Y
  let p : WithLp 2 (ℝ × Y) := toLp 2 (0, y₀)
  let result : Prop :=
    letI : MetricSpace Y := dY.rescale R hR
    letI : MetricSpace (WithLp 2 (ℝ × Y)) := WithLp.instProdMetricSpace 2 ℝ Y
    ∃ F' : closedBall o R → closedBall p R,
      F' ⟨o, mem_closedBall_self hR.le⟩ = ⟨p, mem_closedBall_self hR.le⟩ ∧
      (∀ x y, |dist (F' x) (F' y) - dist x y| ≤ R * ε) ∧
      ∀ y, ∃ x, dist (F' x) y ≤ R * ε
  let Q (q : WithLp 2 (ℝ × Y)) : Prop :=
    ∀ G : closedBall (f o) (1 : ℝ) → closedBall q (1 : ℝ),
      G ⟨f o, mem_closedBall_self (by norm_num)⟩ =
        ⟨q, mem_closedBall_self (by norm_num)⟩ →
      (∀ x y, |dist (G x) (G y) - dist x y| ≤ ε) →
      (∀ y, ∃ x, dist (G x) y ≤ ε) → result
  have hp : l2ProductScaleMap R p = p := by
    apply WithLp.ofLp_injective 2
    change (0 / R, y₀) = (0, y₀)
    rw [zero_div]
  have hd := l2ProductScaleMap_distance (dY := dY) hR
  let : MetricSpace Y := dY.rescale R hR
  let dPscaled : MetricSpace (WithLp 2 (ℝ × Y)) := WithLp.instProdMetricSpace 2 ℝ Y
  have hd' : ∀ p q : WithLp 2 (ℝ × Y), dist p q = R *
      @dist _ dP.toDist (l2ProductScaleMap R p) (l2ProductScaleMap R q) := hd
  have hmap := @exists_closedBall_approximation_of_surjective_distance_scaling
    X (WithLp 2 (ℝ × Y)) X' (WithLp 2 (ℝ × Y)) mX dP mX' dPscaled
    R ε hR f (l2ProductScaleMap R) hf (l2ProductScaleMap_surjective hR) hfd hd' o p
  have hmapQ : Q (l2ProductScaleMap R p) := hmap
  exact (Eq.mp (congrArg Q hp) hmapQ) F hF0 hFd hFden
end Metric

/-! Product approximation at every positive radius, with one dimensional tolerance. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Metric GromovHausdorff
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Curvature Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The same constants work at every positive radius after scaling the actual
metric, both compact balls, and the Euclidean product factor. -/
theorem exists_based_ball_product_approximation_constants
    (n : ℕ) (hn2 : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ L : ℝ, 0 < L ∧
      ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E], Module.finrank ℝ E = n →
      ∀ (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
        (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g),
      ∀ (o p₁ p₂ : M) (R : ℝ) (hR : 0 < R),
        ricciBoundedBelowOn g (riemannianBallOf g o (2 * L * R))
          (((n - 1 : ℕ) : ℝ) * (-τ) / R ^ 2) →
        L * R ≤ (riemannianEDistOf g o p₁).toReal →
        L * R ≤ (riemannianEDistOf g o p₂).toReal →
        (riemannianEDistOf g p₁ o).toReal + (riemannianEDistOf g p₂ o).toReal -
          (riemannianEDistOf g p₁ p₂).toReal ≤ τ * R →
        letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
        letI : PseudoMetricSpace M := g.toPseudoMetricSpace
        letI : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
        letI : ProperSpace M := radius_product_proper g hg o
        ∃ (Y : Type uM) (dY : MetricSpace Y),
          letI := dY
          ∃ (cY : CompactSpace Y) (y₀ : Y),
            letI := cY
            let p : WithLp 2 (ℝ × Y) := WithLp.toLp 2 (0, y₀)
            letI : Nonempty (closedBall o R) :=
              ⟨⟨o, mem_closedBall_self hR.le⟩⟩
            letI : Nonempty (closedBall p R) :=
              ⟨⟨p, mem_closedBall_self hR.le⟩⟩
            ∃ F : closedBall o R → closedBall p R,
              F ⟨o, mem_closedBall_self hR.le⟩ = ⟨p, mem_closedBall_self hR.le⟩ ∧
              (∀ x y, |dist (F x) (F y) - dist x y| ≤ ε * R) ∧
              ∀ y, ∃ x, dist (F x) y ≤ ε * R := by
  obtain ⟨τ, hτ, L, hL, hunit⟩ :=
    exists_based_unit_ball_product_approximation_constants.{uE, uH, uM} n hn2 hε
  refine ⟨τ, hτ, L, hL, ?_⟩
  intro E _ _ _ hn H _ I _ M _ _ _ _ _ _ g hg o p₁ p₂ R hR hRic hfar₁ hfar₂ hbase
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let a := (R⁻¹) ^ 2
  have ha : 0 < a := sq_pos_of_pos (inv_pos.mpr hR)
  let g' := scaleMetric a ha g
  have hg' : RiemannianMetricComplete g' := hg.scaleMetric a ha
  have hball (t : ℝ) : riemannianBallOf g' o t = riemannianBallOf g o (t * R) := by
    have hh := riemannianBallOf_scaleMetric a ha g o (t * R)
    have heq : Real.sqrt a * (t * R) = t := by
      rw [show Real.sqrt a = R⁻¹ from Real.sqrt_sq (inv_nonneg.mpr hR.le)]
      field_simp
    rwa [heq] at hh
  have hd (x y : M) : (riemannianEDistOf g' x y).toReal =
      (riemannianEDistOf g x y).toReal / R := by
    change (riemannianEDistOf (scaleMetric a ha g) x y).toReal = _
    rw [edistOf_scale, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg a),
      show Real.sqrt a = R⁻¹ from Real.sqrt_sq (inv_nonneg.mpr hR.le)]
    ring
  have hRic' : ricciBoundedBelowOn g' (riemannianBallOf g' o (2 * L))
      (((n - 1 : ℕ) : ℝ) * (-τ)) := by
    intro x hx v
    change _ * (scaleMetric a ha g).inner x v v ≤ ricciTensor (scaleMetric a ha g) x v v
    rw [scaleMetric_inner, ricciTensor_scaleMetric]
    have hx' : x ∈ riemannianBallOf g o (2 * L * R) := by rwa [hball] at hx
    convert hRic x hx' v using 1
    dsimp only [a]
    ring
  have hfar₁' : L ≤ (riemannianEDistOf g' o p₁).toReal := by
    rw [hd, le_div_iff₀ hR]
    exact hfar₁
  have hfar₂' : L ≤ (riemannianEDistOf g' o p₂).toReal := by
    rw [hd, le_div_iff₀ hR]
    exact hfar₂
  have hbase' : (riemannianEDistOf g' p₁ o).toReal +
      (riemannianEDistOf g' p₂ o).toReal - (riemannianEDistOf g' p₁ p₂).toReal ≤ τ := by
    simp only [hd]
    rw [← add_div, ← sub_div, div_le_iff₀ hR]
    exact hbase
  have hout := hunit E hn H I M g' hg' o p₁ p₂ hRic' hfar₁' hfar₂' hbase'
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let mOrig : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : MetricSpace M := mOrig
  have hpOrig : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : PseudoMetricSpace M := g'.toPseudoMetricSpace
  let mScaled : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : MetricSpace M := mScaled
  have hpScaled : ProperSpace M := hg'.properSpace_toPseudoMetricSpace
  let : ProperSpace M := hpScaled
  have hfd : ∀ x y : M, @dist M mOrig.toDist x y = R * @dist M mScaled.toDist x y := by
    intro x y
    change (riemannianEDistOf g x y).toReal = R * (riemannianEDistOf g' x y).toReal
    rw [hd]
    field_simp
  obtain ⟨Y, dY, cY, y₀, F, hF0, hFd, hFden⟩ := hout
  let : MetricSpace Y := dY
  let : CompactSpace Y := cY
  let p : WithLp 2 (ℝ × Y) := WithLp.toLp 2 (0, y₀)
  let : Nonempty (closedBall o (1 : ℝ)) := ⟨⟨o, mem_closedBall_self (by norm_num)⟩⟩
  let : Nonempty (closedBall p (1 : ℝ)) := ⟨⟨p, mem_closedBall_self (by norm_num)⟩⟩
  have htransfer := @Metric.based_product_closedBall_scale_transfer M M Y
    mScaled mOrig dY R ε hR id Function.surjective_id hfd o y₀ F hF0 hFd hFden
  refine ⟨Y, dY.rescale R hR, cY, y₀, ?_⟩
  simpa only [id_eq, mul_comm] using htransfer
end DifferentialGeometry
