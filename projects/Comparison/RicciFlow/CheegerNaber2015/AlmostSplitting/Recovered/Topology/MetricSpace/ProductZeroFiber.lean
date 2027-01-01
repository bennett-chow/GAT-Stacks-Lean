/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.L2Product
import Mathlib.Tactic

/-! Actual zero-fiber factors of real metric products. -/
noncomputable section
open Set Metric
namespace IsometryEquiv

/-- A real product can be written with its actual zero-level set as the
transverse factor. Both the first coordinate and the actual zero-level
projection are retained. -/
theorem exists_real_product_zero_fiber
    {Z Y : Type*} [MetricSpace Z] [MetricSpace Y]
    (e : Z ≃ᵢ WithLp 2 (ℝ × Y)) (u : Z → ℝ)
    (he : ∀ z, (e z).fst = u z) :
    ∃ E : Z ≃ᵢ WithLp 2 (ℝ × {z : Z // u z = 0}),
      ∀ z, (E z).fst = u z ∧
        ((E z).snd : Z) = e.symm (WithLp.toLp 2 (0, (e z).snd)) := by
  let F : Y → {z : Z // u z = 0} := fun y =>
    ⟨e.symm (WithLp.toLp 2 (0, y)), by
      have hh := he (e.symm (WithLp.toLp 2 (0, y)))
      simpa using hh.symm⟩
  have hF : Isometry F := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (e.symm (WithLp.toLp 2 (0, x)))
      (e.symm (WithLp.toLp 2 (0, y))) = dist x y
    rw [e.symm.dist_eq]
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [WithLp.prod_dist_sq_eq_of_L2]
    simp
  have hsurj : Function.Surjective F := by
    intro z
    refine ⟨(e z).snd, ?_⟩
    apply Subtype.ext
    change e.symm (WithLp.toLp 2 (0, (e z).snd)) = (z : Z)
    have hf : (e z).fst = 0 := (he z).trans z.property
    have heq : WithLp.toLp 2 (0, (e z).snd) = e z := by
      apply (WithLp.equiv 2 _).injective
      exact Prod.ext hf.symm rfl
    exact (congrArg e.symm heq).trans (e.symm_apply_apply z)
  let f : Y ≃ᵢ {z : Z // u z = 0} :=
    { toEquiv := Equiv.ofBijective F ⟨hF.injective, hsurj⟩
      isometry_toFun := hF }
  refine ⟨e.trans (IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.refl ℝ) f), ?_⟩
  intro z
  exact ⟨he z, rfl⟩

/-- If a function is constant on the real lines of a specified splitting,
its actual zero fiber has the induced real-product splitting. -/
theorem exists_real_product_on_invariant_zero_fiber
    {Z Y : Type*} [MetricSpace Z] [MetricSpace Y]
    (e : Z ≃ᵢ WithLp 2 (ℝ × Y)) (u : Z → ℝ)
    (hconst : ∀ t y, u (e.symm (WithLp.toLp 2 (t, y))) =
      u (e.symm (WithLp.toLp 2 (0, y)))) :
    ∃ E : {z : Z // u z = 0} ≃ᵢ
        WithLp 2 (ℝ × {y : Y // u (e.symm (WithLp.toLp 2 (0, y))) = 0}),
      ∀ z, (E z).fst = (e z).fst := by
  let F : {z : Z // u z = 0} →
      WithLp 2 (ℝ × {y : Y // u (e.symm (WithLp.toLp 2 (0, y))) = 0}) :=
    fun z => WithLp.toLp 2 ((e z).fst, ⟨(e z).snd, by
      rw [← hconst (e z).fst (e z).snd]
      change u (e.symm (e z)) = 0
      rw [e.symm_apply_apply]
      exact z.property⟩)
  let G : WithLp 2 (ℝ × {y : Y // u (e.symm (WithLp.toLp 2 (0, y))) = 0}) →
      {z : Z // u z = 0} := fun q =>
    ⟨e.symm (WithLp.toLp 2 (q.fst, (q.snd : Y))), by
      rw [hconst]
      exact q.snd.property⟩
  have hleft : Function.LeftInverse G F := by
    intro z
    apply Subtype.ext
    change e.symm (e z) = (z : Z)
    exact e.symm_apply_apply z
  have hright : Function.RightInverse G F := by
    intro q
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · change (e (e.symm (WithLp.toLp 2 (q.fst, (q.snd : Y))))).fst = q.fst
      rw [e.apply_symm_apply]
      rfl
    · apply Subtype.ext
      change (e (e.symm (WithLp.toLp 2 (q.fst, (q.snd : Y))))).snd = (q.snd : Y)
      rw [e.apply_symm_apply]
      rfl
  have hF : Isometry F := by
    apply Isometry.of_dist_eq
    intro z w
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [WithLp.prod_dist_sq_eq_of_L2]
    change dist (e z).fst (e w).fst ^ 2 + dist (e z).snd (e w).snd ^ 2 =
      dist (z : Z) (w : Z) ^ 2
    rw [← WithLp.prod_dist_sq_eq_of_L2, e.dist_eq]
  let E : {z : Z // u z = 0} ≃ᵢ
      WithLp 2 (ℝ × {y : Y // u (e.symm (WithLp.toLp 2 (0, y))) = 0}) :=
    { toFun := F
      invFun := G
      left_inv := hleft
      right_inv := hright
      isometry_toFun := hF }
  exact ⟨E, fun _ => rfl⟩
end IsometryEquiv
