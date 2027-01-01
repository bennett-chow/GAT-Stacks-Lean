/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothMapSeminorms
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.Separation.Basic

/-!
# Quantitative finite-order changes of smooth charts

A compact chart derivative seminorm is bounded by finitely many canonical-chart
seminorms of no greater derivative order. Constants and compact restrictions
are chosen independently of the scalar function.
-/

noncomputable section

open Set Topology TopologicalSpace ChartedSpace IsManifold
open scoped Manifold ContDiff BigOperators

namespace SmoothMapTopology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

private theorem exists_chart_transition_bound (a b : Chart E M) (n : ℕ)
    {L : Set E} (hL : IsCompact L)
    (hLU : L ⊆ a.val.target ∩ a.val.symm ⁻¹' b.val.source) :
    ∃ K : Compacts b.val.target, ∃ C : ℝ, 0 < C ∧
      ∀ f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ∀ (x : E) (hx : x ∈ L),
      ‖chartJet a n f ⟨x, (hLU hx).1⟩‖ ≤
        C * ∑ j ∈ Finset.range (n + 1), chartSeminorm b j K f := by
  let U : Set E := a.val.target ∩ a.val.symm ⁻¹' b.val.source
  have hU : IsOpen U := a.val.continuousOn_symm.isOpen_inter_preimage
    a.val.open_target b.val.open_source
  let φ : E → E := b.val ∘ a.val.symm
  have hφ : ContDiffOn ℝ ∞ φ U :=
    ((contMDiffOn_of_mem_maximalAtlas b.property).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas a.property).mono inter_subset_left)
      fun _ hx => hx.2).contDiffOn
  have hφmap : MapsTo φ U b.val.target := fun _ hx => b.val.map_source hx.2
  let φL : L → b.val.target := fun x => ⟨φ x, hφmap (hLU x.prop)⟩
  have hφL : Continuous φL :=
    ((hφ.continuousOn.mono hLU).comp_continuous continuous_subtype_val
      (fun x => x.prop)).subtype_mk _
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let K : Compacts b.val.target := ⟨Set.range φL, isCompact_range hφL⟩
  have hbound (j : ℕ) : ∃ B : ℝ, ∀ x ∈ L,
      ‖iteratedFDerivWithin ℝ j φ U x‖ ≤ B :=
    hL.exists_bound_of_continuousOn
      ((hφ.continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn).mono hLU)
  choose B hB using hbound
  let D : ℝ := 1 + ∑ j ∈ Finset.range (n + 1), max (B j) 0
  have hD : 1 ≤ D := le_add_of_nonneg_right
    (Finset.sum_nonneg (fun _ _ => le_max_right _ _))
  have hjD (j : ℕ) (hj : j ≤ n) : B j ≤ D := by
    calc
      B j ≤ max (B j) 0 := le_max_left _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), max (B k) 0 :=
        Finset.single_le_sum (fun k _ => le_max_right _ _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      _ ≤ D := by dsimp [D]; linarith
  refine ⟨K, (n.factorial : ℝ) * D ^ n, mul_pos (by positivity) (pow_pos (by linarith) _),
    fun f x hx => ?_⟩
  have houter (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDerivWithin ℝ j (f ∘ b.val.symm) b.val.target (φ x)‖ ≤
        ∑ k ∈ Finset.range (n + 1), chartSeminorm b k K f := by
    have hpoint := ((chartJet b j f).restrict (K : Set b.val.target)).norm_coe_le_norm
      ⟨φL ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩
    exact hpoint.trans (Finset.single_le_sum
      (fun k _ => apply_nonneg (chartSeminorm b k K) f)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  have hinner (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
      ‖iteratedFDerivWithin ℝ j φ U x‖ ≤ D ^ j :=
    (hB j x hx).trans ((hjD j hjn).trans (le_self_pow₀ hD (by omega)))
  have hnorm := norm_iteratedFDerivWithin_comp_le (contDiffOn_chart b f) hφ
    (by simp : (n : ℕ∞ω) ≤ ∞) b.val.open_target.uniqueDiffOn hU.uniqueDiffOn
    hφmap (hLU hx) houter hinner
  have hgerm : (f ∘ b.val.symm) ∘ φ =ᶠ[𝓝 x] f ∘ a.val.symm := by
    filter_upwards [hU.mem_nhds (hLU hx)] with y hy
    exact congrArg f (b.val.left_inv hy.2)
  have heq : iteratedFDerivWithin ℝ n ((f ∘ b.val.symm) ∘ φ) U x =
      chartJet a n f ⟨x, (hLU hx).1⟩ := by
    rw [iteratedFDerivWithin_of_isOpen n hU (hLU hx), chartJet_apply,
      iteratedFDerivWithin_of_isOpen n a.val.open_target (hLU hx).1]
    exact (hgerm.iteratedFDeriv ℝ n).eq_of_nhds
  rw [heq] at hnorm
  exact hnorm.trans_eq (by ring)

/-- Every compact chart seminorm is bounded by finitely many canonical-chart seminorms
of no greater order. Compact restrictions and the positive constant are uniform in the function. -/
theorem exists_chartSeminorm_le_sum_canonical [IsManifold 𝓘(ℝ, E) ∞ M]
    (a : Chart E M) (n : ℕ) (K : Compacts a.val.target) :
    ∃ t : Finset M, ∃ K' : (p : M) → Compacts (chartAt E p).target,
      ∃ C : ℝ, 0 < C ∧ ∀ f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
        chartSeminorm a n K f ≤ C *
          ∑ p ∈ t, ∑ j ∈ Finset.range (n + 1),
            chartSeminorm ⟨chartAt E p, chart_mem_maximalAtlas p⟩ j (K' p) f := by
  classical
  let b : M → Chart E M := fun p => ⟨chartAt E p, chart_mem_maximalAtlas p⟩
  let U : M → Set E := fun p => a.val.target ∩ a.val.symm ⁻¹' (b p).val.source
  have hU (p : M) : IsOpen (U p) :=
    a.val.continuousOn_symm.isOpen_inter_preimage a.val.open_target (b p).val.open_source
  let A : Set E := Subtype.val '' (K : Set a.val.target)
  have hA : IsCompact A := K.isCompact.image continuous_subtype_val
  have hAU : A ⊆ ⋃ p : M, U p := by
    rintro y ⟨z, hz, rfl⟩
    exact mem_iUnion.mpr ⟨a.val.symm z,
      z.prop, mem_chart_source E (a.val.symm z)⟩
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover U hU hAU
  obtain ⟨L, hL, hLU, hcover⟩ := hA.finite_compact_cover t U (fun p _ => hU p) ht
  have hlocal (p : M) := exists_chart_transition_bound a (b p) n (hL p) (hLU p)
  choose K' C hC hbound using hlocal
  let D : ℝ := 1 + ∑ p ∈ t, C p
  have hD : 0 < D := by
    dsimp [D]
    have : 0 ≤ ∑ p ∈ t, C p := Finset.sum_nonneg fun p _ => (hC p).le
    linarith
  have hCp (p : M) (hp : p ∈ t) : C p ≤ D := by
    have h := Finset.single_le_sum (fun p _ => (hC p).le) hp
    dsimp [D]
    linarith
  refine ⟨t, K', D, hD, fun f => ?_⟩
  have hnonneg (p : M) : 0 ≤ ∑ j ∈ Finset.range (n + 1),
      chartSeminorm (b p) j (K' p) f :=
    Finset.sum_nonneg fun j _ => apply_nonneg _ _
  rw [chartSeminorm_apply]
  apply (ContinuousMap.norm_le _ (mul_nonneg hD.le
    (Finset.sum_nonneg (fun p _ => hnonneg p)))).mpr
  intro x
  have hxA : (x.val : E) ∈ A := ⟨x.val, x.prop, rfl⟩
  rw [hcover] at hxA
  obtain ⟨p, hp, hxL⟩ := mem_iUnion₂.mp hxA
  exact (hbound p f x.val hxL).trans
    (mul_le_mul (hCp p hp) (Finset.single_le_sum (fun p _ => hnonneg p) hp)
      (hnonneg p) hD.le)

end SmoothMapTopology
