/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.WeightedEntropyBoundary

/-!
# The scalar terminal argument for weighted Perelman entropy

An entropy limit, a vanishing scaled mixed error and the exact weighted identity
control an antitone pairing. No derivative limit, Fisher asymptotic or division
by the conserved test mass is used, including when that mass is zero.
-/

set_option autoImplicit false
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Calculus

/-- The exact identity and a vanishing scaled mixed error give the
full pairing limit and its sign, including the oldest closed time face. -/
theorem weighted_entropy_boundary_of_scaled_error {F V E : ℝ → ℝ} {T m : ℝ}
    (hT : 0 < T) (hFc : ContinuousOn F (Ioc 0 T))
    (hFd : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ F t)
    (hF : Tendsto F (𝓝[>] 0) (𝓝 m)) (hE : Tendsto E (𝓝[>] 0) (𝓝 0))
    (hV : AntitoneOn V (Ioc 0 T))
    (he : ∀ t ∈ Ioo 0 T, V t = t * deriv F t + F t - m - E t) :
    (∀ t ∈ Ioc 0 T, V t ≤ 0) ∧ Tendsto V (𝓝[>] 0) (𝓝 0) := by
  let H := fun t => t * (F t - m)
  have hset : Icc (0 : ℝ) T = insert 0 (Ioc 0 T) := by
    ext t
    simp only [mem_Icc, mem_insert_iff, mem_Ioc]
    constructor
    · rintro ⟨ht, htT⟩
      rcases eq_or_lt_of_le ht with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h, htT⟩
    · rintro (rfl | ⟨ht, htT⟩)
      · exact ⟨le_rfl, hT.le⟩
      · exact ⟨ht.le, htT⟩
  have hHlim : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have hh := (tendsto_id.mono_left nhdsWithin_le_nhds).mul (hF.sub (tendsto_const_nhds (x := m)))
    simpa only [id_eq, mul_zero, sub_self, H] using hh
  have hH0 : H 0 = 0 := by simp only [H, zero_mul]
  have hHc : ContinuousOn H (Icc 0 T) := by
    rw [hset]
    intro t ht
    rcases ht with rfl | ht
    · apply ContinuousWithinAt.insert
      change Tendsto H (𝓝[Ioc 0 T] 0) (𝓝 (H 0))
      rw [nhdsWithin_Ioc_eq_nhdsGT hT, hH0]
      exact hHlim
    · have hc : ContinuousOn H (Ioc 0 T) :=
        continuousOn_id.mul (hFc.sub (continuousOn_const (c := m)))
      exact (hc t ht).insert'
  have hHd (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt H (V t + E t) t := by
    have hh := (hasDerivAt_id t).mul ((hFd t ht).hasDerivAt.sub_const m)
    apply hh.congr_deriv
    rw [he t ht]
    dsimp only [id_eq]
    ring
  have hquot : Tendsto (fun t => H t / t) (𝓝[>] 0) (𝓝 0) := by
    apply (show Tendsto (fun t => F t - m) (𝓝[>] 0) (𝓝 0) from
      by simpa only [sub_self] using hF.sub (tendsto_const_nhds (x := m))).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [H]
    field_simp [show t ≠ 0 from ne_of_gt ht]
  have hVi := hV.mono Ioo_subset_Ioc_self
  refine ⟨?_, RicciFlow.Analysis.tendsto_antitone_of_derivative_add_error
    hT hHc hH0 hHd hVi hquot hE⟩
  intro t ht
  have hhalf : t / 2 ∈ Ioo 0 T := ⟨half_pos ht.1, (half_lt_self ht.1).trans_le ht.2⟩
  exact (hV ⟨hhalf.1, hhalf.2.le⟩ ht (half_le_self ht.1.le)).trans
    (RicciFlow.Analysis.antitone_le_of_derivative_add_error hHc hH0 hHd hVi hquot hE hhalf)

/-- The same scalar terminal conclusion on an open positive time interval.
Only the scaled mixed error needs to vanish; the unscaled mixed term may diverge. -/
theorem weighted_entropy_open_boundary_of_scaled_error
    {F V E : ℝ → ℝ} {T m : ℝ}
    (hT : 0 < T) (hFc : ContinuousOn F (Ioo 0 T))
    (hFd : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ F t)
    (hF : Tendsto F (𝓝[>] 0) (𝓝 m)) (hE : Tendsto E (𝓝[>] 0) (𝓝 0))
    (hV : AntitoneOn V (Ioo 0 T))
    (he : ∀ t ∈ Ioo 0 T, V t = t * deriv F t + F t - m - E t) :
    (∀ t ∈ Ioo 0 T, V t ≤ 0) ∧ Tendsto V (𝓝[>] 0) (𝓝 0) := by
  have hlocal (R : ℝ) (hR : R ∈ Ioo 0 T) :=
    weighted_entropy_boundary_of_scaled_error hR.1
      (hFc.mono (show Ioc 0 R ⊆ Ioo 0 T from fun t ht => ⟨ht.1, ht.2.trans_lt hR.2⟩))
      (fun t ht => hFd t ⟨ht.1, ht.2.trans hR.2⟩) hF hE
      (hV.mono (show Ioc 0 R ⊆ Ioo 0 T from fun t ht => ⟨ht.1, ht.2.trans_lt hR.2⟩))
      (fun t ht => he t ⟨ht.1, ht.2.trans hR.2⟩)
  refine ⟨?_, (hlocal (T / 2) ⟨half_pos hT, half_lt_self hT⟩).2⟩
  intro t ht
  have hR : (t + T) / 2 ∈ Ioo 0 T := by constructor <;> linarith [ht.1, ht.2]
  exact (hlocal ((t + T) / 2) hR).1 t ⟨ht.1, by linarith [ht.2]⟩

end RicciFlow.Analysis.Calculus
