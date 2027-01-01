/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedCurvatureEigenline
import RicciFlow.VolumeDichotomy.RankOneProjection
import Mathlib.Topology.MetricSpace.Thickening

/-! # A common simple-top neighborhood for a band of positive rank-one values -/

noncomputable section
open Set Filter Matrix
open scoped Matrix.Norms.Frobenius Topology
namespace RicciFlow.VolumeDichotomy
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

private def signedDiagonalMap (v : ℝ × ℝ × ℝ) : Mat :=
  v.1 • coordinateLineProjection 0 + v.2.1 • coordinateLineProjection 1 +
    v.2.2 • coordinateLineProjection 2

private theorem signedDiagonalMap_eq (w u z : ℝ) :
    signedDiagonalMap (w,u,z) = Matrix.diagonal ![w,u,z] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signedDiagonalMap, coordinateLineProjection]

private theorem signedDiagonalMap_continuous : Continuous signedDiagonalMap :=
  ((continuous_fst.smul continuous_const).add
    ((continuous_fst.comp continuous_snd).smul continuous_const)).add
    ((continuous_snd.comp continuous_snd).smul continuous_const)

/-- One open neighborhood works for all rank-one limits with positive top
value in [m,W], even for matrices outside the diagonal subspace. -/
theorem exists_uniform_simpleTop_radius {m W : ℝ} (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Icc m W, ∀ A : Mat, dist A (rankOneDiagonal w) < δ →
      A ∈ simpleTopProjectionDomain := by
  have hc : Continuous rankOneDiagonal := by
    have h : rankOneDiagonal = fun s => signedDiagonalMap (s,0,0) := by
      funext s; exact (signedDiagonalMap_eq s 0 0).symm
    rw [h]
    exact signedDiagonalMap_continuous.comp (continuous_id.prodMk continuous_const)
  have hk := (isCompact_Icc (a := m) (b := W)).image hc
  obtain ⟨δ, hδ, hsub⟩ := hk.exists_thickening_subset_open isOpen_interior
    (fun _ ⟨w, hw, h⟩ => h ▸ rankOneDiagonal_mem_simpleTopProjectionDomain (hm.trans_le hw.1))
  exact ⟨δ, hδ, fun w hw A ha => hsub (Metric.mem_thickening_iff.mpr ⟨_, ⟨w, hw, rfl⟩, ha⟩)⟩

/-- In an ordered principal basis sufficiently small lower eigenvalues
put the genuine diagonal matrix in the analytic domain and leave a fixed
gap m/2 to both lower values. All constants precede the point and frame. -/
theorem exists_uniform_principal_top_patch {m W : ℝ} (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Icc m W, ∀ u z : ℝ, |u| < δ → |z| < δ →
      Matrix.diagonal ![w,u,z] ∈ simpleTopProjectionDomain ∧ m/2 < w-u ∧ m/2 < w-z := by
  let K : Set (ℝ × ℝ × ℝ) := Icc m W ×ˢ {(0,0)}
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hsub : K ⊆ signedDiagonalMap ⁻¹' simpleTopProjectionDomain := by
    rintro ⟨w,u,z⟩ ⟨hw, ht⟩
    obtain ⟨rfl,rfl⟩ : u = 0 ∧ z = 0 := Prod.mk.inj (show (u,z) = (0,0) from ht)
    change signedDiagonalMap (w,0,0) ∈ simpleTopProjectionDomain
    rw [signedDiagonalMap_eq]
    exact rankOneDiagonal_mem_simpleTopProjectionDomain (hm.trans_le hw.1)
  obtain ⟨d, hd, hN⟩ := hK.exists_thickening_subset_open
    (isOpen_interior.preimage signedDiagonalMap_continuous) hsub
  refine ⟨min d (m/2), lt_min hd (half_pos hm), ?_⟩
  intro w hw u z hu hz
  have hdist : dist (w,u,z) (w,0,0) < d := by
    simpa only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_lt_iff] using
      And.intro hd (And.intro (hu.trans_le (min_le_left _ _)) (hz.trans_le (min_le_left _ _)))
  have hmem := hN (Metric.mem_thickening_iff.mpr ⟨(w,0,0), ⟨hw,rfl⟩, hdist⟩)
  change signedDiagonalMap (w,u,z) ∈ simpleTopProjectionDomain at hmem
  rw [signedDiagonalMap_eq] at hmem
  have hu' := (le_abs_self u).trans_lt (hu.trans_le (min_le_right _ _))
  have hz' := (le_abs_self z).trans_lt (hz.trans_le (min_le_right _ _))
  exact ⟨hmem, by linarith [hw.1], by linarith [hw.1]⟩

end RicciFlow.VolumeDichotomy
