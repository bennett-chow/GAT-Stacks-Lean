/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.ConeSplitting
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex

/-! A global Euclidean product decomposition raises the rank of an actual cone.
An isometric Euclidean subspace of larger dimension cannot lie in the old
axis. Translating the given global product decomposition transports the old
cone dilation law to an off-axis point. Exact cone splitting then constructs
a higher-rank cone isometry fixing the original vertex. A compact original
link supplies the quantitative cone tests at every positive radius.
The global product isometry is an explicit input; a passage from local GH
approximations or harmonic splitting maps is not asserted. -/

noncomputable section
open WithLp
namespace Metric.SplitCone

/-- A Euclidean space of larger dimension cannot be contained isometrically
in the distinguished axis of a split cone. -/
theorem exists_off_axis_of_isometry {k m : ℕ} {Z : Type*} [MetricSpace Z]
    (hkm : k < m) (f : EuclideanSpace ℝ (Fin m) → SplitCone k Z) (hf : Isometry f) :
    ∃ a, EuclideanCone.vertex ≠ (f a).snd := by
  classical
  by_contra! haxis
  let F := fun a => (f a).fst
  have hF : Isometry F := Isometry.of_dist_eq (fun a b => by
    have hsq := prod_dist_sq_eq_of_L2 (f a) (f b)
    rw [← haxis a, ← haxis b, dist_self, zero_pow (by decide : 2 ≠ 0), add_zero,
      hf.dist_eq] at hsq
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq.symm)
  let L := hF.affineIsometryOfStrictConvexSpace.linearIsometry
  have hdim := LinearMap.finrank_le_finrank_of_injective L.injective
  simp at hdim
  omega

/-- A genuine Euclidean product decomposition of a split cone with one more
Euclidean direction forces a higher-rank cone decomposition based at the
original vertex. The transverse product factor is arbitrary. -/
theorem exists_based_succ_cone_isometry_of_euclidean_product
    {k : ℕ} {Z Y : Type*} [MetricSpace Z] [MetricSpace Y]
    (e : SplitCone k Z ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin (k + 1)) × Y)) :
    ∃ q : SplitCone k Z, EuclideanCone.vertex ≠ q.snd ∧
      ∃ F : SplitCone (k + 1) (EuclideanCone.equator q.snd) ≃ᵢ SplitCone k Z,
      F vertex = vertex := by
  let p : SplitCone k Z := vertex
  let y := (e p).snd
  let f := fun a : EuclideanSpace ℝ (Fin (k + 1)) => e.symm (toLp 2 (a, y))
  have hf : Isometry f := Isometry.of_dist_eq (fun a b => by
    change dist (e.symm (toLp 2 (a, y))) (e.symm (toLp 2 (b, y))) = dist a b
    rw [e.symm.dist_eq]
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp only [prod_dist_sq_eq_of_L2, toLp_fst, toLp_snd, dist_self,
      zero_pow (by decide : 2 ≠ 0), add_zero])
  obtain ⟨a, ha⟩ := exists_off_axis_of_isometry (Nat.lt_succ_self k) f hf
  let q := f a
  let t : EuclideanSpace ℝ (Fin (k + 1)) := (e p).fst - a
  let T := IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.vaddConst t) (IsometryEquiv.refl Y)
  let E := (e.trans T).trans e.symm
  have hE : E q = p := by
    apply e.injective
    change e (e.symm (T (e (f a)))) = e p
    simp only [f, e.apply_symm_apply]
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change a + t = (e p).fst
      dsimp [t]
      abel
    · rfl
  let D : ConeDilations q := coneDilations.pullback E q hE
  exact ⟨q, ha, splitOfDilations q ha D, splitOfDilations_vertex q ha D⟩
end Metric.SplitCone

namespace Metric.SplitCone
open scoped NNReal

/-- The global product decomposition gives the higher cone-symmetry test at
every positive radius and tolerance, based at the original cone vertex. -/
theorem quantitativelySymmetric_succ_of_euclidean_product
    {k : ℕ} {Z Y : Type*} [MetricSpace Z] [CompactSpace Z] [MetricSpace Y]
    (e : SplitCone k Z ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin (k + 1)) × Y))
    {ε : ℝ} (hε : 0 < ε) {r : ℝ≥0} (hr : 0 < r) :
    IsQuantitativelySymmetric (k + 1) ε r (vertex : SplitCone k Z) := by
  obtain ⟨q, _, F, hF⟩ := exists_based_succ_cone_isometry_of_euclidean_product e
  have hv : F.symm vertex = vertex := by
    apply F.injective
    rw [F.apply_symm_apply, hF]
  refine ⟨EuclideanCone.equator q.snd, inferInstance, inferInstance, ?_⟩
  rw [← hv, ghDistClosedBalls_isometry]
  exact mul_pos hε hr
end Metric.SplitCone
