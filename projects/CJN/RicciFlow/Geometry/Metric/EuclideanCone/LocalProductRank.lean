/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.OverlappingRadialBalls
import RicciFlow.Geometry.Metric.EuclideanCone.ProductRank
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! A local Euclidean product chart raises the rank of an actual metric cone.
Hausdorff dimension forces the chart's Euclidean ball to leave the old axis.
Product translation gives a second radial chart on overlapping smaller balls;
the global source dilation law then extends it and produces an additional
cone factor. The resulting isometry fixes the original vertex. Only a based
exact ball isometry is assumed, with an arbitrary transverse metric factor.
A quantitative passage from finite GH error is a separate compactness step. -/

noncomputable section
open Set Metric

namespace IsometryEquiv
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

private def restrictClosedBall {s : Set X} {t : Set Y} (e : s ≃ᵢ t)
    (p : s) (r : ℝ) (hs : closedBall p.val r ⊆ s) (ht : closedBall (e p).val r ⊆ t) :
    closedBall p.val r ≃ᵢ closedBall (e p).val r where
  toFun x := ⟨(e ⟨x.val, hs x.property⟩).val, by
    change dist (e ⟨x.val, hs x.property⟩) (e p) ≤ r
    rw [e.dist_eq]
    exact x.property⟩
  invFun y := ⟨(e.symm ⟨y.val, ht y.property⟩).val, by
    change dist (e.symm ⟨y.val, ht y.property⟩) p ≤ r
    rw [← e.dist_eq, e.apply_symm_apply]
    exact y.property⟩
  left_inv x := by
    apply Subtype.ext
    change (e.symm (e ⟨x.val, hs x.property⟩)).val = x.val
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x.val, hs x.property⟩)
  right_inv y := by
    apply Subtype.ext
    change (e (e.symm ⟨y.val, ht y.property⟩)).val = y.val
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y.val, ht y.property⟩)
  isometry_toFun := Isometry.of_dist_eq (fun x y => e.dist_eq _ _)

private theorem restrictClosedBall_center {s : Set X} {t : Set Y} (e : s ≃ᵢ t)
    (p : s) {r : ℝ} (hr : 0 ≤ r) (hs : closedBall p.val r ⊆ s)
    (ht : closedBall (e p).val r ⊆ t) :
    (restrictClosedBall e p r hs ht ⟨p.val, mem_closedBall_self hr⟩).val = (e p).val := rfl

private def onClosedBallTo (e : X ≃ᵢ Y) (p : X) (q : Y) (he : e p = q) (r : ℝ) :
    closedBall p r ≃ᵢ closedBall q r where
  toFun x := ⟨e x.val, by
    rw [mem_closedBall, ← he, e.dist_eq]
    exact x.property⟩
  invFun y := ⟨e.symm y.val, by
    rw [mem_closedBall, ← e.dist_eq, e.apply_symm_apply, he]
    exact y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  isometry_toFun := Isometry.of_dist_eq (fun x y => e.dist_eq _ _)

end IsometryEquiv


open WithLp Set
open scoped ENNReal
namespace Metric.SplitCone

/-- Even a positive-radius Euclidean ball of larger dimension cannot lie
isometrically in the distinguished axis. -/
theorem exists_off_axis_of_ball_isometry {k m : ℕ} {Z : Type*} [MetricSpace Z]
    (hkm : k < m) (a : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r)
    (f : ball a r → SplitCone k Z) (hf : Isometry f) :
    ∃ x, EuclideanCone.vertex ≠ (f x).snd := by
  classical
  by_contra! haxis
  let F := fun x => (f x).fst
  have hF : Isometry F := Isometry.of_dist_eq (fun x y => by
    have hsq := prod_dist_sq_eq_of_L2 (f x) (f y)
    rw [← haxis x, ← haxis y, dist_self, zero_pow (by decide : 2 ≠ 0), add_zero,
      hf.dist_eq] at hsq
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq.symm)
  have hdimBall : dimH (univ : Set (ball a r)) = (m : ℝ≥0∞) := by
    rw [← (isometry_subtype_coe (s := ball a r)).dimH_image, image_univ, Subtype.range_coe]
    simpa using Real.dimH_of_mem_nhds (ball_mem_nhds a hr)
  have hdim := dimH_mono (subset_univ (F '' univ))
  rw [hF.dimH_image, hdimBall, Real.dimH_univ_eq_finrank] at hdim
  have hmk : (m : ℝ≥0∞) ≤ k := by simpa using hdim
  have hm : m ≤ k := by exact_mod_cast hmk
  omega
end Metric.SplitCone

namespace Metric.SplitCone

/-- A based Euclidean-product chart on any positive-radius cone ball already
forces a higher cone rank globally. The product factor is an arbitrary metric
space; the cone structure comes from the source. -/
theorem exists_based_succ_cone_isometry_of_euclidean_product_ball
    {k : ℕ} {Z Y : Type*} [MetricSpace Z] [MetricSpace Y]
    (b : WithLp 2 (EuclideanSpace ℝ (Fin (k + 1)) × Y)) {L : ℝ} (hL : 0 < L)
    (e : closedBall (vertex : SplitCone k Z) L ≃ᵢ closedBall b L)
    (he : (e ⟨vertex, mem_closedBall_self hL.le⟩).val = b) :
    ∃ q : SplitCone k Z, EuclideanCone.vertex ≠ q.snd ∧
      ∃ F : SplitCone (k + 1) (EuclideanCone.equator q.snd) ≃ᵢ SplitCone k Z,
      F vertex = vertex := by
  let p : closedBall (vertex : SplitCone k Z) L := ⟨vertex, mem_closedBall_self hL.le⟩
  have hep : (e p).val = b := he
  have hprod (a c : EuclideanSpace ℝ (Fin (k + 1))) :
      dist (toLp 2 (a, b.snd)) (toLp 2 (c, b.snd)) = dist a c := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp only [prod_dist_sq_eq_of_L2, toLp_fst, toLp_snd, dist_self,
      zero_pow (by decide : 2 ≠ 0), add_zero]
  have hpb (a : EuclideanSpace ℝ (Fin (k + 1))) :
      dist (toLp 2 (a, b.snd)) b = dist a b.fst := by
    have hb : toLp 2 (b.fst, b.snd) = b := by
      apply WithLp.ofLp_injective
      exact Prod.eta b.ofLp
    exact (congrArg (dist (toLp 2 (a, b.snd))) hb.symm).trans (hprod a b.fst)
  let f (a : ball b.fst (L / 4)) : SplitCone k Z :=
    (e.symm ⟨toLp 2 (a.val, b.snd), by
      rw [mem_closedBall, hpb]
      exact a.property.le.trans (by linarith)⟩).val
  have hf : Isometry f := Isometry.of_dist_eq (fun a c => by
    change dist (e.symm _) (e.symm _) = dist a c
    rw [e.symm.dist_eq]
    exact hprod a.val c.val)
  obtain ⟨a, ha⟩ := exists_off_axis_of_ball_isometry (Nat.lt_succ_self k) b.fst
    (by positivity : 0 < L / 4) f hf
  let q : closedBall (vertex : SplitCone k Z) L :=
    e.symm ⟨toLp 2 (a.val, b.snd), by
      rw [mem_closedBall, hpb]
      exact a.property.le.trans (by linarith)⟩
  have heq : (e q).val = toLp 2 (a.val, b.snd) :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have hqp : dist q.val vertex < L / 4 := by
    change dist q p < L / 4
    rw [← e.dist_eq]
    change dist (e q).val (e p).val < L / 4
    rw [heq, hep, hpb]
    exact a.property
  have hps : closedBall p.val (L / 2) ⊆ closedBall (vertex : SplitCone k Z) L := by
    intro x hx
    exact (show dist x vertex ≤ L / 2 from hx).trans (by linarith)
  have hpt : closedBall (e p).val (L / 2) ⊆ closedBall b L := by
    rw [hep]
    intro x hx
    exact (show dist x b ≤ L / 2 from hx).trans (by linarith)
  have hqs : closedBall q.val (L / 2) ⊆ closedBall (vertex : SplitCone k Z) L := by
    intro x hx
    change dist x vertex ≤ L
    have ht := dist_triangle x q.val vertex
    have hx' : dist x q.val ≤ L / 2 := hx
    linarith
  have hqt : closedBall (e q).val (L / 2) ⊆ closedBall b L := by
    intro x hx
    change dist x b ≤ L
    have ht := dist_triangle x (e q).val b
    have hd : dist (e q).val b = dist q.val vertex := by
      calc
        _ = dist (e q).val (e p).val := congrArg (dist (e q).val) hep.symm
        _ = _ := e.dist_eq q p
    have hx' : dist x (e q).val ≤ L / 2 := hx
    rw [hd] at ht
    linarith
  let ep := IsometryEquiv.restrictClosedBall e p (L / 2) hps hpt
  let eq := IsometryEquiv.restrictClosedBall e q (L / 2) hqs hqt
  let t := b.fst - a.val
  let T := IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.vaddConst t) (IsometryEquiv.refl Y)
  have hT : T (e q).val = (e p).val := by
    rw [heq, hep]
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change a.val + t = b.fst
      dsimp [t]
      abel
    · rfl
  let Tb := IsometryEquiv.onClosedBallTo T (e q).val (e p).val hT (L / 2)
  have hTb : (Tb ⟨(e q).val, mem_closedBall_self (by linarith)⟩).val = (e p).val := hT
  let E := (eq.trans Tb).trans ep.symm
  have hE : (E ⟨q.val, mem_closedBall_self (by linarith)⟩).val = vertex := by
    have heqc := IsometryEquiv.restrictClosedBall_center e q
      (by linarith : 0 ≤ L / 2) hqs hqt
    have hepc := IsometryEquiv.restrictClosedBall_center e p
      (by linarith : 0 ≤ L / 2) hps hpt
    have hqeq : eq ⟨q.val, mem_closedBall_self (by linarith)⟩ =
        ⟨(e q).val, mem_closedBall_self (by linarith)⟩ := Subtype.ext heqc
    have hpeq : ep ⟨p.val, mem_closedBall_self (by linarith)⟩ =
        ⟨(e p).val, mem_closedBall_self (by linarith)⟩ := Subtype.ext hepc
    change (ep.symm (Tb (eq _))).val = vertex
    rw [hqeq, show Tb ⟨(e q).val, mem_closedBall_self (by linarith)⟩ =
      ⟨(e p).val, mem_closedBall_self (by linarith)⟩ from Subtype.ext hTb, ← hpeq,
      ep.symm_apply_apply]
  have hpq : dist vertex q.val < L / 2 := by rw [dist_comm]; linarith
  let D : ConeDilations q.val := coneDilations.ofOverlappingRadialBall coneDilations hpq E hE
  exact ⟨q.val, ha, splitOfDilations q.val ha D, splitOfDilations_vertex q.val ha D⟩

end Metric.SplitCone

namespace Metric.SplitCone
open scoped NNReal

/-- A based product chart on one positive-radius cone ball supplies all
higher-rank cone tests, based at the original vertex. -/
theorem quantitativelySymmetric_succ_of_euclidean_product_ball
    {k : ℕ} {Z Y : Type*} [MetricSpace Z] [CompactSpace Z] [MetricSpace Y]
    (b : WithLp 2 (EuclideanSpace ℝ (Fin (k + 1)) × Y)) {L : ℝ} (hL : 0 < L)
    (e : closedBall (vertex : SplitCone k Z) L ≃ᵢ closedBall b L)
    (he : (e ⟨vertex, mem_closedBall_self hL.le⟩).val = b)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ≥0} (hr : 0 < r) :
    IsQuantitativelySymmetric (k + 1) ε r (vertex : SplitCone k Z) := by
  obtain ⟨q, _, F, hF⟩ := exists_based_succ_cone_isometry_of_euclidean_product_ball b hL e he
  have hv : F.symm vertex = vertex := by
    apply F.injective
    rw [F.apply_symm_apply, hF]
  refine ⟨EuclideanCone.equator q.snd, inferInstance, inferInstance, ?_⟩
  rw [← hv, ghDistClosedBalls_isometry]
  exact mul_pos hε hr

end Metric.SplitCone
