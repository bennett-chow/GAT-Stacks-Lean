/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Volume-preserving coordinates for affine codimension-two planes

Orthogonal decomposition and orthonormal bases construct the two normal
coordinates from the actual affine plane and its dimension.
-/

noncomputable section

open Set MeasureTheory Module
open scoped InnerProductSpace

private def twoNormalEuclideanCoordinates :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

private theorem twoNormalEuclideanCoordinates_preserving :
    MeasurePreserving twoNormalEuclideanCoordinates
      volume (volume.prod volume) := by
  exact (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

/-- A codimension-two linear subspace has an actual volume-preserving linear
chart in which membership is exactly the vanishing of two normal coordinates. -/
theorem Submodule.exists_measurePreserving_twoNormalCoordinates {d : ℕ}
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 2))))
    (hP : finrank ℝ P = d) :
    ∃ e : EuclideanSpace ℝ (Fin (d + 2)) ≃L[ℝ]
        ℝ × (ℝ × EuclideanSpace ℝ (Fin d)),
      MeasurePreserving e volume (volume.prod (volume.prod volume)) ∧
      ∀ x, x ∈ P ↔ (e x).1 = 0 ∧ (e x).2.1 = 0 := by
  let N := Pᗮ
  have hN : finrank ℝ N = 2 := by
    have hs := P.finrank_add_finrank_orthogonal
    rw [hP, finrank_euclideanSpace_fin] at hs
    change finrank ℝ Pᗮ = 2
    omega
  have horth : Nᗮ = P := P.orthogonal_orthogonal
  have hT : finrank ℝ Nᗮ = d := by
    rw [horth]
    exact hP
  let bN : OrthonormalBasis (Fin 2) ℝ N :=
    (stdOrthonormalBasis ℝ N).reindex (finCongr hN)
  let bT : OrthonormalBasis (Fin d) ℝ Nᗮ :=
    (stdOrthonormalBasis ℝ Nᗮ).reindex (finCongr hT)
  let q : EuclideanSpace ℝ (Fin (d + 2)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin d)) :=
    N.orthogonalDecomposition.trans
      (LinearIsometryEquiv.withLpProdCongr 2 bN.repr bT.repr)
  let out := WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin d))
  let normals := twoNormalEuclideanCoordinates.prodCongr
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)))
  let assoc := ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ (EuclideanSpace ℝ (Fin d))
  let e := q.toContinuousLinearEquiv.trans (out.trans (normals.trans assoc))
  have hq : MeasurePreserving q := q.measurePreserving
  have ho : MeasurePreserving out := WithLp.volume_preserving_ofLp
    (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin d))
  have hn : MeasurePreserving normals := twoNormalEuclideanCoordinates_preserving.prod
    (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ (Fin d))))
  have ha : MeasurePreserving assoc := volume_preserving_prodAssoc
  have he : MeasurePreserving e volume (volume.prod (volume.prod volume)) :=
    ha.comp (hn.comp (ho.comp hq))
  have happly (x : EuclideanSpace ℝ (Fin (d + 2))) :
      e x = ((bN.repr (N.orthogonalProjectionOnto x)) 0,
        ((bN.repr (N.orthogonalProjectionOnto x)) 1,
          bT.repr (Nᗮ.orthogonalProjectionOnto x))) := by
    change assoc (normals (out
      ((LinearIsometryEquiv.withLpProdCongr 2 bN.repr bT.repr)
        (N.orthogonalDecomposition x)))) = _
    rw [Submodule.orthogonalDecomposition_apply]
    rfl
  refine ⟨e, he, fun x => ?_⟩
  rw [happly]
  have hz : (bN.repr (N.orthogonalProjectionOnto x)) 0 = 0 ∧
      (bN.repr (N.orthogonalProjectionOnto x)) 1 = 0 ↔
      bN.repr (N.orthogonalProjectionOnto x) = 0 := by
    constructor
    · intro hx
      ext i
      fin_cases i
      · exact hx.1
      · exact hx.2
    · intro hx
      constructor
      · exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hx
      · exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hx
  change x ∈ P ↔ _
  rw [hz, LinearIsometryEquiv.map_eq_zero_iff,
    Submodule.orthogonalProjectionOnto_eq_zero_iff]
  simp only [N, Submodule.orthogonal_orthogonal]

/-- Every nonempty affine codimension-two plane has the literal coordinate
presentation used by same-gradient Sobolev removal. The two levels are the
normal coordinates of any chosen point of the plane. -/
theorem AffineSubspace.exists_measurePreserving_twoNormalCoordinates {d : ℕ}
    (P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 2))))
    (hPne : (P : Set (EuclideanSpace ℝ (Fin (d + 2)))).Nonempty)
    (hP : finrank ℝ P.direction = d) :
    ∃ (e : EuclideanSpace ℝ (Fin (d + 2)) ≃L[ℝ]
          ℝ × (ℝ × EuclideanSpace ℝ (Fin d))) (a b : ℝ),
      MeasurePreserving e volume (volume.prod (volume.prod volume)) ∧
      (P : Set (EuclideanSpace ℝ (Fin (d + 2)))) =
        e ⁻¹' ({a} ×ˢ ({b} ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))))) := by
  obtain ⟨p, hp⟩ := hPne
  obtain ⟨e, he, hdir⟩ := P.direction.exists_measurePreserving_twoNormalCoordinates hP
  refine ⟨e, (e p).1, (e p).2.1, he, ?_⟩
  ext x
  change x ∈ P ↔ _
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp x]
  change x - p ∈ P.direction ↔ _
  rw [hdir, map_sub]
  simp only [Prod.fst_sub, Prod.snd_sub, sub_eq_zero, Set.mem_preimage, Set.mem_prod,
    Set.mem_singleton_iff, Set.mem_univ, and_true]

end
