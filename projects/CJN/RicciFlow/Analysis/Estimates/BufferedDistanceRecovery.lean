/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.LocalLipschitzRecovery

/-! Local recovery through actual additive distance maps. Buffered target
patches and nearby source anchors produce a compact source Lipschitz function.
The scalar error, source support and actual almost-everywhere Riemannian
gradient bound retain the same approximation map. The majorant is spatially
varying; no varying-space energy convergence is assumed. -/

noncomputable section
open Set Metric Filter
open scoped NNReal ENNReal Topology
namespace RicciFlow.Analysis.Estimates

/-- A buffered finite target-ball cover transfers through the same additive
distance map and chosen nearby anchors. Both the source supports and their
images stay inside the required outer patches. -/
theorem transfer_buffered_finite_ball_cover
    {X Y ι : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (o : X) (z : Y) {R b B δ : ℝ} (hR : 0 < R) (hbR : b ≤ R)
    (hbB : b + δ ≤ B)
    (F : Metric.closedBall o R → Y)
    (hbase : F ⟨o, mem_closedBall_self hR.le⟩ = z)
    (hdist : ∀ x y : Metric.closedBall o R,
      |dist (F x) (F y) - dist (x : X) y| ≤ δ)
    (c : ι → Y) (r : ι → ℝ) (a : ι → Metric.closedBall o R)
    (hc : ∀ i, c i ∈ Metric.closedBall z B)
    (hr : ∀ i, 0 < r i) (hsmall : ∀ i, 2 * δ ≤ r i)
    (hbuffer : ∀ i, 4 * r i + B + 2 * δ < R)
    (hanchor : ∀ i, dist (F (a i)) (c i) ≤ δ)
    (hcover : ∀ y ∈ Metric.closedBall z B, ∃ i, y ∈ Metric.ball (c i) (r i)) :
    (∀ x ∈ Metric.ball o b, ∃ i, x ∈ Metric.ball (a i : X) (2 * r i)) ∧
      (∀ i, Metric.closedBall (a i : X) (4 * r i) ⊆ Metric.ball o R) ∧
      ∀ i (x : Metric.closedBall o R), x.val ∈ Metric.closedBall (a i : X) (4 * r i) →
        F x ∈ Metric.ball (c i) (8 * r i) := by
  have hup (x y : Metric.closedBall o R) : dist (F x) (F y) ≤ dist (x : X) y + δ := by
    linarith only [(abs_le.mp (hdist x y)).2]
  have hlo (x y : Metric.closedBall o R) : dist (x : X) y ≤ dist (F x) (F y) + δ := by
    linarith only [(abs_le.mp (hdist x y)).1]
  have hbaseup (x : Metric.closedBall o R) : dist (F x) z ≤ dist (x : X) o + δ := by
    simpa only [hbase] using hup x ⟨o, mem_closedBall_self hR.le⟩
  have hbaselow (x : Metric.closedBall o R) : dist (x : X) o ≤ dist (F x) z + δ := by
    simpa only [hbase] using hlo x ⟨o, mem_closedBall_self hR.le⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hxD : x ∈ Metric.closedBall o R := (mem_ball.mp hx).le.trans hbR
    have hxB : F ⟨x, hxD⟩ ∈ Metric.closedBall z B := by
      have ht := hbaseup ⟨x, hxD⟩
      have hx' := mem_ball.mp hx
      change dist (F ⟨x, hxD⟩) z ≤ B
      linarith only [ht, hx', hbB]
    obtain ⟨i, hi⟩ := hcover _ hxB
    refine ⟨i, ?_⟩
    have ht := dist_triangle (F ⟨x, hxD⟩) (c i) (F (a i))
    rw [dist_comm (c i) (F (a i))] at ht
    have hl := hlo ⟨x, hxD⟩ (a i)
    have hi' := mem_ball.mp hi
    change dist x (a i : X) < 2 * r i
    linarith only [ht, hl, hi', hanchor i, hsmall i]
  · intro i x hx
    have ht := dist_triangle x (a i : X) o
    have ha := hbaselow (a i)
    have htar := dist_triangle (F (a i)) (c i) z
    have hc' := mem_closedBall.mp (hc i)
    have hx' := mem_closedBall.mp hx
    change dist x o < R
    linarith only [ht, ha, htar, hc', hx', hanchor i, hbuffer i]
  · intro i x hx
    have ht := dist_triangle (F x) (F (a i)) (c i)
    have hux := hup x (a i)
    have hx' := mem_closedBall.mp hx
    change dist (F x) (c i) < 8 * r i
    linarith only [ht, hux, hx', hanchor i, hsmall i, hr i]

open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual additive distance maps and buffered target patches produce compact
source recovery functions whose gradient is controlled by the pulled-back
spatial slope majorant. -/
theorem exists_compact_recovery_of_buffered_distance_patches
    {Y ι : Type*} [PseudoMetricSpace Y] [Fintype ι]
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (o : M) (z : Y) {R b B t δ η : ℝ} (hR : 0 < R) (hbR : b ≤ R)
    (htb : t + δ < b) (hbB : b + δ ≤ B) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (F : Metric.closedBall o R → Y)
    (hbase : F ⟨o, mem_closedBall_self hR.le⟩ = z)
    (hdist : ∀ x y : Metric.closedBall o R,
      |dist (F x) (F y) - dist (x : M) y| ≤ δ)
    (c : ι → Y) (r : ι → ℝ) (a : ι → Metric.closedBall o R)
    (hc : ∀ i, c i ∈ Metric.closedBall z B)
    (hr : ∀ i, 0 < r i) (hsmall : ∀ i, 2 * δ ≤ r i)
    (hbuffer : ∀ i, 4 * r i + B + 2 * δ < R)
    (hanchor : ∀ i, dist (F (a i)) (c i) ≤ δ)
    (hcover : ∀ y ∈ Metric.closedBall z B, ∃ i, y ∈ Metric.ball (c i) (r i))
    {φ : Y → ℝ} (L C : ℝ≥0) (hC : ∀ y, |φ y| ≤ C)
    (hsupp : tsupport φ ⊆ Metric.closedBall z t)
    (ℓ : ι → ℝ≥0) (hℓ : ∀ i, ℓ i ≤ L)
    (hlocal : ∀ i, LipschitzOnWith (ℓ i) φ (Metric.ball (c i) (8 * r i)))
    (A : Y → ℝ) (hA : ∀ y, 0 ≤ A y)
    (hmajor : ∀ i, ∀ y ∈ Metric.ball (c i) (8 * r i), (ℓ i : ℝ) ≤ A y + η) :
    let P : ℝ≥0 := 2 * ∑ j, Real.toNNReal (1 / (2 * r j))
    ∃ u : M → ℝ, LipschitzWith (∑ i, (C * P + ℓ i)) u ∧ HasCompactSupport u ∧
      tsupport u ⊆ Metric.ball o R ∧ (∀ x, |u x| ≤ C) ∧
      (∀ x : Metric.closedBall o R, |u x - φ (F x)| ≤ (L : ℝ) * δ) ∧
      ∀ᵐ x ∂riemannianVolumeMeasure I M g, ∀ hx : x ∈ Metric.closedBall o R,
        normGradSqFun g u x ≤
          (A (F ⟨x, hx⟩) + η + (L : ℝ) * δ * (Fintype.card ι : ℝ) * (P : ℝ)) ^ 2 := by
  classical
  intro P
  obtain ⟨hsourceCover, hsourceSupport, hpatchImage⟩ :=
    transfer_buffered_finite_ball_cover o z hR hbR hbB F hbase hdist
      c r a hc hr hsmall hbuffer hanchor hcover
  let f : M → ℝ := fun x => if hx : x ∈ Metric.closedBall o R then φ (F ⟨x, hx⟩) else 0
  have hfD (x : Metric.closedBall o R) : f x = φ (F x) := by
    simp only [f, dite_eq_left x.property]
  have hfB (x : M) : |f x| ≤ C := by
    by_cases hx : x ∈ Metric.closedBall o R
    · simpa only [f, dite_eq_left hx] using hC (F ⟨x, hx⟩)
    · simp only [f, dite_eq_right hx, abs_zero]
      exact C.coe_nonneg
  have hfsupp : Function.support f ⊆ interior (Metric.ball o b) := by
    intro x hx
    have hxD : x ∈ Metric.closedBall o R := by
      by_contra hn
      exact hx (by simp only [f, dite_eq_right hn])
    have hfx : φ (F ⟨x, hxD⟩) ≠ 0 := by
      simpa only [f, dite_eq_left hxD] using (show f x ≠ 0 from hx)
    have htarget := hsupp (subset_tsupport φ hfx)
    have hd := (abs_le.mp (hdist ⟨x, hxD⟩ ⟨o, mem_closedBall_self hR.le⟩)).1
    rw [hbase] at hd
    rw [Metric.isOpen_ball.interior_eq]
    change dist x o < b
    have ht := mem_closedBall.mp htarget
    linarith only [hd, ht, htb]
  let A' : M → ℝ := fun x => if hx : x ∈ Metric.closedBall o R then A (F ⟨x, hx⟩) + η else 0
  have hA' (x : M) : 0 ≤ A' x := by
    by_cases hx : x ∈ Metric.closedBall o R
    · simpa only [A', dite_eq_left hx] using add_nonneg (hA (F ⟨x, hx⟩)) hη
    · simp only [A', dite_eq_right hx, le_refl]
  have hmaj (i : ι) (x : M) (hx : x ∈ Metric.closedBall (a i : M) (4 * r i)) :
      (ℓ i : ℝ) ≤ A' x := by
    have hxD := Metric.ball_subset_closedBall (hsourceSupport i hx)
    simpa only [A', dite_eq_left hxD] using hmajor i (F ⟨x, hxD⟩) (hpatchImage i ⟨x, hxD⟩ hx)
  have hcoarse (i : ι) (x : M) (hx : x ∈ Metric.closedBall (a i : M) (4 * r i))
      (y : M) (hy : y ∈ Metric.closedBall (a i : M) (4 * r i)) :
      f x ≤ f y + (ℓ i : ℝ) * dist x y + (L : ℝ) * δ := by
    have hxD := Metric.ball_subset_closedBall (hsourceSupport i hx)
    have hyD := Metric.ball_subset_closedBall (hsourceSupport i hy)
    have hLip := (hlocal i).dist_le_mul _ (hpatchImage i ⟨x, hxD⟩ hx)
      _ (hpatchImage i ⟨y, hyD⟩ hy)
    have hmap : dist (F ⟨x, hxD⟩) (F ⟨y, hyD⟩) ≤ dist x y + δ := by
      linarith only [(abs_le.mp (hdist ⟨x, hxD⟩ ⟨y, hyD⟩)).2]
    have hm := mul_le_mul_of_nonneg_left hmap (ℓ i).coe_nonneg
    have herror := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hℓ i)) hδ
    rw [Real.dist_eq] at hLip
    simp only [f, dite_eq_left hxD, dite_eq_left hyD]
    linarith only [le_abs_self (φ (F ⟨x, hxD⟩) - φ (F ⟨y, hyD⟩)), hLip, hm, herror]
  have hrec := exists_compact_lipschitz_recovery_of_local_additive_error
    g hmetric (fun i => (a i : M)) (fun i => 2 * r i) (fun i => 4 * r i)
    (fun i => mul_nonneg (by norm_num) (hr i).le)
    (fun i => by linarith only [hr i]) hsourceCover
    hfsupp ℓ C hfB (mul_nonneg L.coe_nonneg hδ) hcoarse A' hA' hmaj
  have hgap (i : ι) : 4 * r i - 2 * r i = 2 * r i := by ring
  simp only [hgap] at hrec
  obtain ⟨u, hu, huc, husupp, huB, huerr, hugrad⟩ := hrec
  refine ⟨u, hu, huc, ?_, huB, ?_, ?_⟩
  · exact husupp.trans (iUnion_subset hsourceSupport)
  · intro x
    simpa only [hfD x] using huerr (x : M)
  · filter_upwards [hugrad] with x hx
    intro hxD
    simpa only [A', dite_eq_left hxD] using hx

end RicciFlow.Analysis.Estimates
