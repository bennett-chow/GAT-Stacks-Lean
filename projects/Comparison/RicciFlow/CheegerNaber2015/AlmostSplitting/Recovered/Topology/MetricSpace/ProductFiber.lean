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

/-- A metric product can be written with its actual specified level set as the
transverse factor. Both the first coordinate and the actual level
projection are retained. -/
theorem exists_product_fiber
    {Z Y C : Type*} [MetricSpace Z] [MetricSpace Y] [MetricSpace C]
    (e : Z ≃ᵢ WithLp 2 (C × Y)) (u : Z → C) (a : C)
    (he : ∀ z, (e z).fst = u z) :
    ∃ E : Z ≃ᵢ WithLp 2 (C × {z : Z // u z = a}),
      ∀ z, (E z).fst = u z ∧
        ((E z).snd : Z) = e.symm (WithLp.toLp 2 (a, (e z).snd)) := by
  let F : Y → {z : Z // u z = a} := fun y =>
    ⟨e.symm (WithLp.toLp 2 (a, y)), by
      have hh := he (e.symm (WithLp.toLp 2 (a, y)))
      simpa using hh.symm⟩
  have hF : Isometry F := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (e.symm (WithLp.toLp 2 (a, x)))
      (e.symm (WithLp.toLp 2 (a, y))) = dist x y
    rw [e.symm.dist_eq]
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [WithLp.prod_dist_sq_eq_of_L2]
    simp
  have hsurj : Function.Surjective F := by
    intro z
    refine ⟨(e z).snd, ?_⟩
    apply Subtype.ext
    change e.symm (WithLp.toLp 2 (a, (e z).snd)) = (z : Z)
    have hf : (e z).fst = a := (he z).trans z.property
    have heq : WithLp.toLp 2 (a, (e z).snd) = e z := by
      apply (WithLp.equiv 2 _).injective
      exact Prod.ext hf.symm rfl
    exact (congrArg e.symm heq).trans (e.symm_apply_apply z)
  let f : Y ≃ᵢ {z : Z // u z = a} :=
    { toEquiv := Equiv.ofBijective F ⟨hF.injective, hsurj⟩
      isometry_toFun := hF }
  refine ⟨e.trans (IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.refl C) f), ?_⟩
  intro z
  exact ⟨he z, rfl⟩

end IsometryEquiv
