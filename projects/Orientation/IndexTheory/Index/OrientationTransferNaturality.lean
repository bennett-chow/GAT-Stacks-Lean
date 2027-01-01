import IndexTheory.Index.StableOrientationChoice
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.OrientationTransferNaturality
open Module
variable {K K' U U' L W : Type*}
  [AddCommGroup K] [Module ℝ K] [AddCommGroup K'] [Module ℝ K']
  [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U']
  [AddCommGroup L] [Module ℝ L] [AddCommGroup W] [Module ℝ W]
  {ι κ ν ω : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] [Fintype ω] [DecidableEq ω]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem prod_basis_map (b : Basis ι ℝ K) (u : Basis κ ℝ U)
    (k : K ≃ₗ[ℝ] K') (f : U ≃ₗ[ℝ] U') :
    (b.map k).prod (u.map f) = (b.prod u).map (k.prodCongr f) := by
  ext (i | j) <;> simp

/-- Naturality on the actual determinant-form orientation rays, including
rank zero. Both finite factors and their actual maps are retained. -/
theorem cancel_natural (b : Basis ι ℝ K) (u : Basis κ ℝ U)
    (k : K ≃ₗ[ℝ] K') (f : U ≃ₗ[ℝ] U')
    (o : Orientation ℝ (K × U) (ι ⊕ κ)) :
    OrientationFactorCancellation.cancelOrientation (b.map k) (u.map f)
      (Orientation.map (ι ⊕ κ) (k.prodCongr f) o) =
        Orientation.map ι k (OrientationFactorCancellation.cancelOrientation b u o) := by
  have hb : OrientationFactorCancellation.cancelOrientation (b.map k) (u.map f)
      (Orientation.map (ι ⊕ κ) (k.prodCongr f) (b.prod u).orientation) =
        Orientation.map ι k (OrientationFactorCancellation.cancelOrientation b u (b.prod u).orientation) := by
    rw [← Basis.orientation_map,← prod_basis_map,
      OrientationFactorCancellation.cancelOrientation_basis,
      OrientationFactorCancellation.cancelOrientation_basis,Basis.orientation_map]
  rcases (b.prod u).orientation_eq_or_eq_neg o with rfl | rfl
  · exact hb
  · rw [Orientation.map_neg,OrientationFactorCancellation.cancelOrientation_neg,
      OrientationFactorCancellation.cancelOrientation_neg,Orientation.map_neg,hb]

theorem expand_natural (b : Basis ι ℝ K) (u : Basis κ ℝ U)
    (k : K ≃ₗ[ℝ] K') (o : Orientation ℝ K ι) :
    (OrientationFactorCancellation.cancelOrientation (b.map k) u).symm (Orientation.map ι k o) =
      Orientation.map (ι ⊕ κ) (k.prodCongr (LinearEquiv.refl ℝ U))
        ((OrientationFactorCancellation.cancelOrientation b u).symm o) := by
  apply (OrientationFactorCancellation.cancelOrientation (b.map k) u).injective
  rw [Equiv.apply_symm_apply]
  have h := cancel_natural b u k (LinearEquiv.refl ℝ U)
    ((OrientationFactorCancellation.cancelOrientation b u).symm o)
  have hu : u.map (LinearEquiv.refl ℝ U) = u := by ext i; rfl
  rw [hu] at h
  simpa using h.symm

/-- An actual orientation-level commutative stable square induces the
corresponding relative-orientation identity. This does not cancel factors
from dimensions and keeps the explicit index reindexing j. -/
theorem transfer_natural (b : Basis ι ℝ K) (u : Basis κ ℝ U)
    (l : Basis ν ℝ L) (w : Basis ω ℝ W)
    (k : K ≃ₗ[ℝ] K')
    (e : (K × U) ≃ₗ[ℝ] (L × W)) (e' : (K' × U) ≃ₗ[ℝ] (L × W))
    (j : (ι ⊕ κ) ≃ (ν ⊕ ω))
    (h : ∀ o, Orientation.map (ι ⊕ κ) e'
      (Orientation.map (ι ⊕ κ) (k.prodCongr (LinearEquiv.refl ℝ U)) o) =
        Orientation.map (ι ⊕ κ) e o)
    (o : Orientation ℝ K ι) :
    OrientationFactorCancellation.stableOrientationTransfer (b.map k) u l w e' j
      (Orientation.map ι k o) =
        OrientationFactorCancellation.stableOrientationTransfer b u l w e j o := by
  unfold OrientationFactorCancellation.stableOrientationTransfer
  simp only [Equiv.trans_apply]
  rw [expand_natural,h]

omit [DecidableEq ι] [DecidableEq κ] in
/-- A positive determinant automorphism of either original factor preserves
orientations of the entire finite product. -/
theorem map_prod_positive (b : Basis ι ℝ K) (u : Basis κ ℝ U)
    (k : K ≃ₗ[ℝ] K) (f : U ≃ₗ[ℝ] U)
    (hk : 0 < k.toLinearMap.det) (hf : 0 < f.toLinearMap.det)
    (o : Orientation ℝ (K × U) (ι ⊕ κ)) :
    Orientation.map (ι ⊕ κ) (k.prodCongr f) o = o := by
  let : FiniteDimensional ℝ K := b.finiteDimensional_of_finite
  let : FiniteDimensional ℝ U := u.finiteDimensional_of_finite
  apply (Orientation.map_eq_iff_det_pos o (k.prodCongr f)
    (Module.finrank_eq_card_basis (b.prod u)).symm).mpr
  change 0 < (k.toLinearMap.prodMap f.toLinearMap).det
  rw [LinearMap.det_prodMap]
  exact mul_pos hk hf

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] [DecidableEq ω] in
/-- A true stable square with positive automorphisms on the two retained
oriented factors gives the needed orientation-level square. -/
theorem square_orientation (b : Basis ι ℝ K) (u : Basis κ ℝ U)
    (l : Basis ν ℝ L) (w : Basis ω ℝ W)
    (k : K ≃ₗ[ℝ] K') (f : U ≃ₗ[ℝ] U) (g : L ≃ₗ[ℝ] L)
    (e : (K × U) ≃ₗ[ℝ] (L × W)) (e' : (K' × U) ≃ₗ[ℝ] (L × W))
    (hf : 0 < f.toLinearMap.det) (hg : 0 < g.toLinearMap.det)
    (he : (k.prodCongr f).trans e' = e.trans (g.prodCongr (LinearEquiv.refl ℝ W)))
    (o : Orientation ℝ (K × U) (ι ⊕ κ)) :
    Orientation.map (ι ⊕ κ) e'
      (Orientation.map (ι ⊕ κ) (k.prodCongr (LinearEquiv.refl ℝ U)) o) =
        Orientation.map (ι ⊕ κ) e o := by
  have hinput := map_prod_positive b u (LinearEquiv.refl ℝ K) f (by simp) hf o
  have hi : ((LinearEquiv.refl ℝ K).prodCongr f).trans
      (k.prodCongr (LinearEquiv.refl ℝ U)) = k.prodCongr f := by ext x <;> rfl
  have hp : Orientation.map (ι ⊕ κ) (k.prodCongr (LinearEquiv.refl ℝ U)) o =
      Orientation.map (ι ⊕ κ) (k.prodCongr f) o := by
    conv_lhs => rw [← hinput]
    change ((Orientation.map (ι ⊕ κ) ((LinearEquiv.refl ℝ K).prodCongr f)).trans
      (Orientation.map (ι ⊕ κ) (k.prodCongr (LinearEquiv.refl ℝ U)))) o = _
    rw [StableOrientationChoice.orientation_map_trans,hi]
  rw [hp]
  change ((Orientation.map (ι ⊕ κ) (k.prodCongr f)).trans
    (Orientation.map (ι ⊕ κ) e')) o = _
  rw [StableOrientationChoice.orientation_map_trans,he,← StableOrientationChoice.orientation_map_trans]
  change Orientation.map (ι ⊕ κ) (g.prodCongr (LinearEquiv.refl ℝ W))
    (Orientation.map (ι ⊕ κ) e o) = Orientation.map (ι ⊕ κ) e o
  let : FiniteDimensional ℝ L := l.finiteDimensional_of_finite
  let : FiniteDimensional ℝ W := w.finiteDimensional_of_finite
  apply (Orientation.map_eq_iff_det_pos _ _
    ((Module.finrank_eq_card_basis (b.prod u)).symm.trans e.finrank_eq)).mpr
  change 0 < (g.toLinearMap.prodMap (LinearMap.id : W →ₗ[ℝ] W)).det
  rw [LinearMap.det_prodMap,LinearMap.det_id,mul_one]
  exact hg
end IndexTheory.Index.OrientationTransferNaturality
#lint- only unusedArguments simpNF synTaut
