/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ConnectedDerivativeLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.ParallelPuncture

/-! # A parallel direction excludes a nontrivial isolated flat cone group
The estimates use only compact subsets of the punctured flat cone cover. The smoothness of
the original metric at the missing point is unnecessary for this implication. -/
noncomputable section
open Set Filter NormedSpace
open scoped Topology
namespace BryantOrbifold
universe u
variable {ι : Type u} {l : Filter ι} [l.NeBot]

/-- Equivariance and a nonzero field with vanishing relative derivative on compact
subsets of the punctured cover exclude any nontrivial free cone group. -/
theorem subsingleton_cone_group_of_small_relative_derivatives (G : Subgroup Orthogonal)
    (hfree : ∀ γ ∈ G, ∀ x : V, x ≠ 0 → γ x = x → γ = 1)
    (W : ι → V → V)
    (hpar : ∀ K : Set V, IsCompact K → K ⊆ {0}ᶜ → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ z ∈ K, W i z ≠ 0 ∧ DifferentiableAt ℝ (W i) z ∧
        ‖fderiv ℝ (W i) z‖ ≤ ε * ‖W i z‖)
    (heq : ∀ γ : G, ∀ z : V, z ≠ 0 → ∀ᶠ i in l, W i (γ.val z) = γ.val (W i z)) :
    Subsingleton G := by
  by_contra hsing
  have := not_subsingleton_iff_nontrivial.mp hsing
  obtain ⟨γ, hγ⟩ := exists_ne (1 : G)
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hγx : γ.val x ≠ 0 := by simpa using hx
  let L : V →ₗ[ℝ] V := γ.val.toLinearEquiv.toLinearMap - LinearMap.id
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    by_contra hn
    exact hγ (Subtype.ext (hfree _ γ.2 v hn (sub_eq_zero.mp hv)))
  let T := (LinearEquiv.ofInjectiveEndo L hinj).toContinuousLinearEquiv
  let U := ({0}ᶜ : Set V)
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hdim : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank]
    simp [V, BryantBlueprint.Euc]
  let N := fun i z => normalize (W i z)
  have hn : Tendsto (fun i => N i (γ.val x) - N i x) l (𝓝 0) := by
    apply RicciFlow.Analysis.tendsto_sub_of_vanishing_fderiv_on_compacts hU
      (isConnected_compl_singleton_of_one_lt_rank hdim 0).isPreconnected N _ hx hγx
    intro K hK hKU ε hε
    filter_upwards [hpar K hK hKU ε hε] with i hi
    intro z hz
    obtain ⟨hw, hd, hnorm⟩ := hi z hz
    refine ⟨((hd.norm ℝ hw).inv (norm_ne_zero_iff.mpr hw)).smul hd, ?_⟩
    exact (RicciFlow.Analysis.norm_fderiv_normalize_le hd hw).trans
      ((div_le_iff₀ (norm_pos_iff.mpr hw)).mpr hnorm)
  have hT : Tendsto (fun i => T (N i x)) l (𝓝 0) := by
    apply hn.congr'
    filter_upwards [heq γ x hx] with i hi
    change normalize (W i (γ.val x)) - normalize (W i x) =
      γ.val (normalize (W i x)) - normalize (W i x)
    simp [hi, NormedSpace.normalize]
  have hn₀ : Tendsto (fun i => N i x) l (𝓝 0) := by
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply, map_zero] using
      (T.symm.continuous.tendsto 0).comp hT
  have hpx := hpar {x} isCompact_singleton (singleton_subset_iff.mpr hx) 1 zero_lt_one
  obtain ⟨i, hi, hp⟩ := (hn₀.eventually (Metric.ball_mem_nhds 0 zero_lt_one) |>.and hpx).exists
  have hb : ‖N i x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hi
  exact (ne_of_lt hb) (norm_normalize (hp x (mem_singleton x)).1)

/-- A nonvanishing parallel direction on flat-converging punctured comparison domains
forces a group acting freely off the cone vertex to be trivial. At each stage, the
parallel equation and nonvanishing are needed only eventually on each fixed compact set. -/
theorem subsingleton_cone_group_of_parallel_connections (G : Subgroup Orthogonal)
    (hfree : ∀ γ ∈ G, ∀ x : V, x ≠ 0 → γ x = x → γ = 1)
    (W : ι → V → V) (Γ : ι → V → V →L[ℝ] V →L[ℝ] V)
    (hΓ : TendstoLocallyUniformlyOn Γ (fun _ => 0) l ({0}ᶜ : Set V))
    (hpar : ∀ K : Set V, IsCompact K → K ⊆ {0}ᶜ → ∀ᶠ i in l, ∀ z ∈ K,
      W i z ≠ 0 ∧ HasFDerivAt (W i) (-(Γ i z).flip (W i z)) z)
    (heq : ∀ γ : G, ∀ z : V, z ≠ 0 → ∀ᶠ i in l, W i (γ.val z) = γ.val (W i z)) :
    Subsingleton G := by
  apply subsingleton_cone_group_of_small_relative_derivatives G hfree W _ heq
  intro K hK hKU ε hε
  have hU : IsOpen ({0}ᶜ : Set V) := isClosed_singleton.isOpen_compl
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hΓ K hKU hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε, hpar K hK hKU] with i hi hp
  intro z hz
  obtain ⟨hw, hd⟩ := hp z hz
  have hnorm : ‖Γ i z‖ ≤ ε := by simpa only [dist_zero_left, dist_zero_right] using (hi z hz).le
  refine ⟨hw, hd.differentiableAt, ?_⟩
  rw [hd.fderiv, norm_neg]
  exact ((Γ i z).flip.le_opNorm _).trans (by
    rw [ContinuousLinearMap.opNorm_flip]
    exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

end BryantOrbifold
