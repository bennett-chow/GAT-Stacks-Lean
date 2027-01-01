/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRoundBasis
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Extending the angular part of a local cylinder marking -/
noncomputable section
open Set Filter Topology
open DifferentialGeometry
open scoped Topology RealInnerProductSpace
namespace BryantBlueprint.SphericalEnd

/-- A patch with a spanning set of angular samples determines a unique ambient
linear isometry from equality of all its pairwise inner products. -/
theorem existsUnique_linearIsometry_of_patch_gram {P E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Finite ι]
    (X Y : P → E) (U : Set P) (b : Module.Basis ι ℝ E)
    (w : ι → P) (hw : ∀ i, w i ∈ U) (hX : ∀ i, X (w i) = b i)
    (hG : ∀ p ∈ U, ∀ q ∈ U, ⟪Y p, Y q⟫ = ⟪X p, X q⟫) :
    ∃! A : E →ₗᵢ[ℝ] E, ∀ p ∈ U, A (X p) = Y p := by
  classical
  let := Fintype.ofFinite ι
  let L := b.constr ℝ fun i => Y (w i)
  have hL (i) : L (b i) = Y (w i) := b.constr_basis ℝ _ _
  have hcross (v : E) (p : P) (hp : p ∈ U) : ⟪L v, Y p⟫ = ⟪v, X p⟫ := by
    rw [← b.sum_repr v]
    simp only [map_sum, map_smul, sum_inner, real_inner_smul_left, hL]
    exact Finset.sum_congr rfl fun i _ => congrArg _ ((hG _ (hw i) _ hp).trans (by rw [hX]))
  have hinner (v z : E) : ⟪L v, L z⟫ = ⟪v, z⟫ := by
    rw [← b.sum_repr z]
    simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, hL]
    exact Finset.sum_congr rfl fun i _ => congrArg _ ((hcross v _ (hw i)).trans (by rw [hX]))
  let A := L.isometryOfInner hinner
  have hA (p : P) (hp : p ∈ U) : A (X p) = Y p := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply (sq_eq_zero_iff).mp
    rw [norm_sub_sq_real, A.norm_map]
    have he := hcross (X p) p hp
    have hself := hG p hp p hp
    simp only [real_inner_self_eq_norm_sq] at hself he
    change ‖X p‖ ^ 2 - 2 * ⟪L (X p), Y p⟫ + ‖Y p‖ ^ 2 = 0
    linarith
  refine ⟨A,hA,?_⟩
  intro B hB
  have hlin : B.toLinearMap = A.toLinearMap := by
    apply b.ext
    intro i
    rw [← hX]
    exact (hB _ (hw i)).trans (hA _ (hw i)).symm
  ext v
  exact DFunLike.congr_fun hlin v

/-- Pairwise agreement of the spherical angles on an open angular patch
already forces one linear isometry on the entire patch. No parametrization
by a global target sphere is needed. -/
theorem existsUnique_roundLink_angular_extension {P : Type*} (X Y : P → RoundLink) (U : Set P)
    (hopen : IsOpen (X '' U)) (hne : U.Nonempty)
    (hd : ∀ p ∈ U, ∀ q ∈ U, sphereAngle (Y p) (Y q) = sphereAngle (X p) (X q)) :
    ∃! A : Euc 4 →ₗᵢ[ℝ] Euc 4, ∀ p ∈ U, A (X p) = (Y p : Euc 4) := by
  classical
  obtain ⟨b, x, hx, hm⟩ := exists_roundLink_basis_in_patch (X '' U) hopen (hne.image X)
  choose w hw he using hm
  apply existsUnique_linearIsometry_of_patch_gram (fun p => (X p : Euc 4)) (fun p => (Y p : Euc 4))
    U b w hw (fun i => by rw [he, hx])
  intro p hp q hq
  have hcos (v z : RoundLink) : Real.cos (sphereAngle v z) = ⟪(v : Euc 4), (z : Euc 4)⟫ := by
    have h := abs_real_inner_le_norm (v : Euc 4) (z : Euc 4)
    rw [norm_eq_of_mem_sphere v, norm_eq_of_mem_sphere z, mul_one, abs_le] at h
    exact Real.cos_arccos h.1 h.2
  exact (hcos _ _).symm.trans ((congrArg Real.cos (hd p hp q hq)).trans (hcos _ _))

end BryantBlueprint.SphericalEnd
