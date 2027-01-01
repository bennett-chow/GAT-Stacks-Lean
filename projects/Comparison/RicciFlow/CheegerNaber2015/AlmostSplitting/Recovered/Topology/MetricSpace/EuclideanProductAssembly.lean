/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.EuclideanCoordinateSaturation
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.ProductZeroFiber
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.EuclideanConsIsometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Simultaneous scalar splittings assemble the prescribed Euclidean factor. -/
noncomputable section
open Set Metric
open scoped NNReal BigOperators
universe u

/-- A unit-Lipschitz finite Euclidean coordinate map whose individual entries
are actual real-product coordinates induces the full Euclidean factor. The
constructed isometry preserves the entire original map, and its transverse
factor is proper. -/
theorem exists_euclidean_product_of_scalar_products
    (k : ℕ) {Z : Type u} [MetricSpace Z] [ProperSpace Z] (p : Z)
    (V : Z → EuclideanSpace ℝ (Fin k)) (hV : LipschitzWith 1 V) (hp : V p = 0)
    (hsplit : ∀ j, ∃ e : Z ≃ᵢ WithLp 2 (ℝ × {z : Z // V z j = 0}),
      ∀ z, (e z).fst = V z j) :
    ∃ (Y : Type u) (dY : MetricSpace Y),
      letI := dY
      ∃ (_ : ProperSpace Y) (b : Y) (F : Z ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × Y)),
        F p = WithLp.toLp 2 (0, b) ∧ ∀ z, (F z).fst = V z := by
  induction k generalizing Z with
  | zero =>
    let e := (IsometryEquiv.withLpUniqueProd 2 (EuclideanSpace ℝ (Fin 0)) Z).symm
    refine ⟨Z, inferInstance, inferInstance, (e p).snd, e, ?_, ?_⟩
    · apply (WithLp.equiv 2 _).injective
      exact Prod.ext (Subsingleton.elim _ _) rfl
    · intro z
      exact Subsingleton.elim _ _
  | succ k ih =>
    let Z₀ := {z : Z // V z 0 = 0}
    have hcont (j : Fin (k + 1)) : Continuous (fun z => V z j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (k + 1) => ℝ) j).comp hV.continuous
    let : ProperSpace Z₀ := ProperSpace.of_isClosed (isClosed_eq (hcont 0) continuous_const)
    let p₀ : Z₀ := ⟨p, by rw [hp]; rfl⟩
    let W : Z₀ → EuclideanSpace ℝ (Fin k) :=
      fun z => WithLp.toLp 2 (fun j => V z j.succ)
    have hW : LipschitzWith 1 W := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [NNReal.coe_one, one_mul]
      apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
      have hh : dist (V x) (V y) ≤ dist (x : Z) (y : Z) := by
        simpa only [NNReal.coe_one, one_mul] using hV.dist_le_mul x y
      have hs := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hh
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ] at hs
      rw [EuclideanSpace.dist_sq_eq]
      change (∑ j : Fin k, dist (V x j.succ) (V y j.succ) ^ 2) ≤
        dist (x : Z) (y : Z) ^ 2
      nlinarith [sq_nonneg (dist (V x 0) (V y 0))]
    have hpW : W p₀ = 0 := by
      apply (WithLp.equiv 2 _).injective
      funext j
      change V p j.succ = 0
      rw [hp]
      rfl
    have hsplitW (j : Fin k) :
        ∃ e : Z₀ ≃ᵢ WithLp 2 (ℝ × {z : Z₀ // W z j = 0}),
          ∀ z, (e z).fst = W z j := by
      obtain ⟨e, he⟩ := hsplit j.succ
      have hc : ∀ t y, V (e.symm (WithLp.toLp 2 (t, y))) 0 =
          V (e.symm (WithLp.toLp 2 (0, y))) 0 := by
        intro t y
        exact hV.coordinate_constant_on_product_lines e (Fin.succ_ne_zero j) he t 0 y
      obtain ⟨e₁, he₁⟩ := e.exists_real_product_on_invariant_zero_fiber
        (fun z => V z 0) hc
      have he₁W : ∀ z : Z₀, (e₁ z).fst = W z j := by
        intro z
        exact (he₁ z).trans (he z)
      obtain ⟨e₂, he₂⟩ := e₁.exists_real_product_zero_fiber (fun z => W z j) he₁W
      exact ⟨e₂, fun z => (he₂ z).1⟩
    obtain ⟨Y, dY, cY, _, eW, _, heW⟩ := ih p₀ W hW hpW hsplitW
    let : MetricSpace Y := dY
    let : ProperSpace Y := cY
    obtain ⟨e, he⟩ := hsplit 0
    obtain ⟨e₀, he₀⟩ := e.exists_real_product_zero_fiber (fun z => V z 0) he
    have htail (z : Z) (j : Fin k) : V ((e₀ z).snd : Z) j.succ = V z j.succ := by
      rw [(he₀ z).2]
      have hh := hV.coordinate_constant_on_product_lines e
        (Ne.symm (Fin.succ_ne_zero j)) he (e z).fst 0 (e z).snd
      change V (e.symm (e z)) j.succ = _ at hh
      rw [e.symm_apply_apply] at hh
      exact hh.symm
    let F : Z ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin (k + 1)) × Y) :=
      ((e₀.trans (IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.refl ℝ) eW)).trans
        (IsometryEquiv.withLpProdAssoc 2 ℝ (EuclideanSpace ℝ (Fin k)) Y).symm).trans
        (IsometryEquiv.withLpProdCongr 2 (euclideanConsIsometry k) (IsometryEquiv.refl Y))
    have hF (z : Z) : (F z).fst = V z := by
      apply (WithLp.equiv 2 _).injective
      funext j
      refine Fin.cases ?_ (fun l => ?_) j
      · exact (he₀ z).1
      · change (eW (e₀ z).snd).fst l = V z l.succ
        rw [heW]
        exact htail z l
    refine ⟨Y, dY, cY, (F p).snd, F, ?_, hF⟩
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext ((hF p).trans hp) rfl
