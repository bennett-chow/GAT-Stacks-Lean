/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothTensorSeminorms
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.Separation.Basic

/-!
# Quantitative changes of tensor charts and frames

On compact restrictions, an arbitrary component derivative seminorm is bounded
by finitely many seminorms from any covering family of smooth charts and frames.
The compact pieces and positive constant are chosen before the varying tensor;
the derivative order does not increase.
-/

noncomputable section
open Bundle Set Topology TopologicalSpace ChartedSpace IsManifold
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

namespace SmoothTensorTopology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem exists_frame_transition_bound (a b : ChartFrame E M)
    (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) (n : ℕ)
    {L : Set E} (hL : IsCompact L)
    (hLU : L ⊆ a.chart.val.target ∩ a.chart.val.symm ⁻¹' b.chart.val.source) :
    ∃ K : Compacts b.chart.val.target, ∃ C : ℝ, 0 < C ∧
      ∀ A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M), ∀ (x : E) (hx : x ∈ L),
        ‖componentJet a i n A ⟨x, (hLU hx).1⟩‖ ≤
          C * ∑ j ∈ Finset.range (n + 1), ∑ k, chartSeminorm b k j K A := by
  classical
  let J := Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))
  let U : Set E := a.chart.val.target ∩ a.chart.val.symm ⁻¹' b.chart.val.source
  have hU : IsOpen U := a.chart.val.continuousOn_symm.isOpen_inter_preimage
    a.chart.val.open_target b.chart.val.open_source
  let φ : E → E := b.chart.val ∘ a.chart.val.symm
  have hφ : ContDiffOn ℝ ∞ φ U :=
    ((contMDiffOn_of_mem_maximalAtlas b.chart.property).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas a.chart.property).mono inter_subset_left)
      fun _ hx => hx.2).contDiffOn
  have hφmap : MapsTo φ U b.chart.val.target := fun _ hx => b.chart.val.map_source hx.2
  let φL : L → b.chart.val.target := fun x => ⟨φ x, hφmap (hLU x.prop)⟩
  have hφL : Continuous φL :=
    ((hφ.continuousOn.mono hLU).comp_continuous continuous_subtype_val
      (fun x => x.prop)).subtype_mk _
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let K : Compacts b.chart.val.target := ⟨range φL, isCompact_range hφL⟩
  let S := fun A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M) =>
    ∑ j ∈ Finset.range (n + 1), ∑ k : J, chartSeminorm b k j K A
  have hS (A) : 0 ≤ S A :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  have hinnerBound (j : ℕ) : ∃ B : ℝ, ∀ x ∈ L,
      ‖iteratedFDerivWithin ℝ j φ U x‖ ≤ B :=
    hL.exists_bound_of_continuousOn
      ((hφ.continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn).mono hLU)
  choose B hB using hinnerBound
  let D : ℝ := 1 + ∑ j ∈ Finset.range (n + 1), max (B j) 0
  have hD : 1 ≤ D := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  have hjD (j : ℕ) (hj : j ≤ n) : B j ≤ D := by
    have h := Finset.single_le_sum (fun k _ => le_max_right (B k) 0)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    dsimp [D]
    exact (le_max_left _ _).trans (h.trans (by linarith))
  let f := fun k A => (component b k A ∘ b.chart.val.symm) ∘ φ
  let g := fun k x => a.isFrame.coeff i (a.chart.val.symm x)
    (b.frame k (a.chart.val.symm x))
  have hf (k : J) (A) : ContDiffOn ℝ ∞ (f k A) U :=
    (contDiffOn_component b k A).comp hφ hφmap
  have hg (k : J) : ContDiffOn ℝ ∞ (g k) U := by
    have hc := a.isFrame.contMDiffOn_coeff_of_subset
      (a.chart.val.open_source.inter b.chart.val.open_source) inter_subset_left
      (b.frame k) ((b.isFrame.contMDiffOn k).mono inter_subset_right) i
    exact (hc.comp
      ((contMDiffOn_symm_of_mem_maximalAtlas a.chart.prop).mono inter_subset_left)
      (fun x hx => ⟨a.chart.val.map_target hx.1, hx.2⟩)).contDiffOn
  have hcoeffBound (k : J) (j : ℕ) : ∃ B : ℝ, ∀ x ∈ L,
      ‖iteratedFDerivWithin ℝ j (g k) U x‖ ≤ B :=
    hL.exists_bound_of_continuousOn
      (((hg k).continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn).mono hLU)
  choose B' hB' using hcoeffBound
  let G : ℝ := 1 + ∑ k : J, ∑ j ∈ Finset.range (n + 1), max (B' k j) 0
  have hG : 0 < G := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _)
  have hgBound (k : J) (j : ℕ) (hj : j ≤ n) (x : E) (hx : x ∈ L) :
      ‖iteratedFDerivWithin ℝ j (g k) U x‖ ≤ G := by
    have hj' := Finset.single_le_sum (fun j _ => le_max_right (B' k j) 0)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have hk := Finset.single_le_sum
      (fun k _ => Finset.sum_nonneg (s := Finset.range (n + 1))
        fun j _ => le_max_right (B' k j) 0)
      (Finset.mem_univ k)
    exact (hB' k j x hx).trans ((le_max_left _ _).trans
      (hj'.trans (hk.trans (by dsimp [G]; linarith))))
  let F : ℝ := 1 + ∑ j ∈ Finset.range (n + 1), (j.factorial : ℝ) * D ^ j
  have hF : 0 < F := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
  have hfBound (k : J) (A) (j : ℕ) (hj : j ≤ n) (x : E) (hx : x ∈ L) :
      ‖iteratedFDerivWithin ℝ j (f k A) U x‖ ≤ F * S A := by
    have houter (l : ℕ) (hl : l ≤ j) :
        ‖iteratedFDerivWithin ℝ l (component b k A ∘ b.chart.val.symm)
          b.chart.val.target (φ x)‖ ≤ S A := by
      have hpoint := norm_componentJet_le_chartSeminorm b k l K A
        (φL ⟨x, hx⟩) (show φL ⟨x, hx⟩ ∈ K from ⟨⟨x, hx⟩, rfl⟩)
      have hk := Finset.single_le_sum (fun k _ => apply_nonneg (chartSeminorm b k l K) A)
        (Finset.mem_univ k)
      have hl' := Finset.single_le_sum
        (fun l _ => Finset.sum_nonneg (s := Finset.univ)
          fun k _ => apply_nonneg (chartSeminorm b k l K) A)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hl.trans hj)))
      exact hpoint.trans (hk.trans hl')
    have hinner (l : ℕ) (hl1 : 1 ≤ l) (hlj : l ≤ j) :
        ‖iteratedFDerivWithin ℝ l φ U x‖ ≤ D ^ l :=
      (hB l x hx).trans ((hjD l (hlj.trans hj)).trans (le_self_pow₀ hD (by omega)))
    have hc := norm_iteratedFDerivWithin_comp_le (contDiffOn_component b k A) hφ
      (by simp : (j : ℕ∞ω) ≤ ∞) b.chart.val.open_target.uniqueDiffOn hU.uniqueDiffOn
      hφmap (hLU hx) houter hinner
    have hjF : (j.factorial : ℝ) * D ^ j ≤ F := by
      have h := Finset.single_le_sum
        (fun l _ => mul_nonneg (by positivity : 0 ≤ (l.factorial : ℝ))
          (pow_nonneg (by linarith : 0 ≤ D) l))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      dsimp [F]
      linarith
    exact hc.trans ((by ring : (j.factorial : ℝ) * S A * D ^ j =
      ((j.factorial : ℝ) * D ^ j) * S A).le.trans
        (mul_le_mul_of_nonneg_right hjF (hS A)))
  let H : ℝ := (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ)) * F * G
  have hH : 0 ≤ H := mul_nonneg
    (mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hF.le) hG.le
  have hprod (k : J) (A) (x : E) (hx : x ∈ L) :
      ‖iteratedFDerivWithin ℝ n (fun y => f k A y * g k y) U x‖ ≤ H * S A := by
    calc
      _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          ‖iteratedFDerivWithin ℝ j (f k A) U x‖ *
            ‖iteratedFDerivWithin ℝ (n - j) (g k) U x‖ :=
        norm_iteratedFDerivWithin_mul_le (hf k A) (hg k) hU.uniqueDiffOn
          (hLU hx) (by simp)
      _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (F * S A) * G := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hfBound k A j (by simpa using hj) x hx) (by positivity))
          (hgBound k (n - j) (Nat.sub_le _ _) x hx) (norm_nonneg _) (by positivity)
      _ = H * S A := by simp only [H, ← Finset.sum_mul]; ring
  refine ⟨K, 1 + (Fintype.card J : ℝ) * H,
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity) hH), fun A x hx => ?_⟩
  have hgerm : (fun y => ∑ k : J, f k A y * g k y) =ᶠ[𝓝 x]
      (component a i A ∘ a.chart.val.symm) := by
    filter_upwards [hU.mem_nhds (hLU hx)] with y hy
    have h := congrArg (a.isFrame.coeff i (a.chart.val.symm y))
      (b.isFrame.coeff_sum_eq (fun x => A x) hy.2)
    simp only [f, g, φ, Function.comp_apply, component, map_sum, map_smul, smul_eq_mul] at h ⊢
    rw [b.chart.val.left_inv hy.2]
    exact h.symm
  have heq : iteratedFDerivWithin ℝ n (fun y => ∑ k : J, f k A y * g k y) U x =
      componentJet a i n A ⟨x, (hLU hx).1⟩ := by
    rw [iteratedFDerivWithin_of_isOpen n hU (hLU hx), componentJet_apply,
      iteratedFDerivWithin_of_isOpen n a.chart.val.open_target (hLU hx).1]
    exact (hgerm.iteratedFDeriv ℝ n).eq_of_nhds
  rw [← heq]
  have hsum : iteratedFDerivWithin ℝ n (fun y => ∑ k : J, f k A y * g k y) U x =
      ∑ k : J, iteratedFDerivWithin ℝ n (fun y => f k A y * g k y) U x := by
    have hfun : (fun y => ∑ k : J, f k A y * g k y) =
        ∑ k : J, fun y => f k A y * g k y := by
      ext y
      simp only [Finset.sum_apply]
    rw [hfun]
    exact iteratedFDerivWithin_sum_apply (i := n) hU.uniqueDiffOn
      (hLU hx) (fun k (_ : k ∈ (Finset.univ : Finset J)) =>
        (((hf k A).mul (hg k)).of_le (by simp) x (hLU hx)))
  rw [hsum]
  calc
    _ ≤ ∑ k : J, ‖iteratedFDerivWithin ℝ n (fun y => f k A y * g k y) U x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : J, H * S A := Finset.sum_le_sum fun k _ => hprod k A x hx
    _ = ((Fintype.card J : ℝ) * H) * S A := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ (1 + (Fintype.card J : ℝ) * H) * S A :=
      mul_le_mul_of_nonneg_right (by linarith) (hS A)

/-- A compact seminorm in any chart and frame is controlled at the same derivative
order by finitely many seminorms from any covering family of actual smooth frames. -/
theorem exists_chartSeminorm_le_sum_cover (b : M → ChartFrame E M)
    (hb : ∀ x : M, x ∈ (b x).chart.val.source) (a : ChartFrame E M)
    (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) (n : ℕ)
    (K : Compacts a.chart.val.target) :
    ∃ t : Finset M, ∃ K' : (p : M) → Compacts (b p).chart.val.target,
      ∃ C : ℝ, 0 < C ∧ ∀ A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M),
        chartSeminorm a i n K A ≤ C * ∑ p ∈ t, ∑ j ∈ Finset.range (n + 1),
          ∑ k, chartSeminorm (b p) k j (K' p) A := by
  classical
  let U : M → Set E := fun p =>
    a.chart.val.target ∩ a.chart.val.symm ⁻¹' (b p).chart.val.source
  have hU (p : M) : IsOpen (U p) := a.chart.val.continuousOn_symm.isOpen_inter_preimage
    a.chart.val.open_target (b p).chart.val.open_source
  let L : Set E := Subtype.val '' (K : Set a.chart.val.target)
  have hL : IsCompact L := K.isCompact.image continuous_subtype_val
  have hLU : L ⊆ ⋃ p : M, U p := by
    rintro y ⟨z, hz, rfl⟩
    exact mem_iUnion.mpr ⟨a.chart.val.symm z, z.prop, hb (a.chart.val.symm z)⟩
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover U hU hLU
  obtain ⟨L', hL', hL'U, hcover⟩ := hL.finite_compact_cover t U (fun p _ => hU p) ht
  have hlocal (p : M) := exists_frame_transition_bound a (b p) i n (hL' p) (hL'U p)
  choose K' C hC hbound using hlocal
  let D : ℝ := 1 + ∑ p ∈ t, C p
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun p _ => (hC p).le)
  have hCp (p : M) (hp : p ∈ t) : C p ≤ D := by
    have h := Finset.single_le_sum (fun p _ => (hC p).le) hp
    dsimp [D]
    linarith
  refine ⟨t, K', D, hD, fun A => ?_⟩
  have hnonneg (p : M) : 0 ≤ ∑ j ∈ Finset.range (n + 1),
      ∑ k, chartSeminorm (b p) k j (K' p) A :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => apply_nonneg _ _
  rw [chartSeminorm_apply]
  apply (ContinuousMap.norm_le _ (mul_nonneg hD.le
    (Finset.sum_nonneg fun p _ => hnonneg p))).mpr
  intro x
  have hxL : (x.val : E) ∈ L := ⟨x.val, x.prop, rfl⟩
  rw [hcover] at hxL
  obtain ⟨p, hp, hxL'⟩ := mem_iUnion₂.mp hxL
  exact (hbound p A x.val hxL').trans
    (mul_le_mul (hCp p hp) (Finset.single_le_sum (fun p _ => hnonneg p) hp)
      (hnonneg p) hD.le)

end SmoothTensorTopology
