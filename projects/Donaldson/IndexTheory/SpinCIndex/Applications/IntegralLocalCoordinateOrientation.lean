import IndexTheory.SpinCIndex.Applications.IntegralParamOrientation

/-!
# The actual local-coordinate sign of the original integral orientation class

For an actual local coordinate map with an invertible differential at the
point, its normalized local-homology map takes the constructed integral
class to the coefficient-one model simplex with exactly the tangent
orientation sign. This is not an assertion that the model simplex is
primitive over the integers.
-/

noncomputable section
open CategoryTheory TopologicalSpace Set
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.IntegralLocalCoordinateOrientation
open OrientedBallLocalHomology IntegralParamOrientation LocalHomologyTransition IntegralModelSimplex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [T1Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {m : ℕ}

open Classical in
theorem normalizedLocalMap_orientedModelClass
    (o : ManifoldOrientation I M (m + 1))
    (e : OpenPartialHomeomorph M (Fin (m + 1) → ℝ)) (x : M) (hx : x ∈ e.source)
    (B : TangentSpace I x ≃L[ℝ] (Fin (m + 1) → ℝ))
    (hB : HasMFDerivAt I 𝓘(ℝ, Fin (m + 1) → ℝ) e x B.toContinuousLinearMap) :
    (normalizedLocalHomologyIso (m + 1) e x hx).hom.hom (orientedModelLocalClass o x) =
      if Orientation.map _ B.toLinearEquiv (o.orientation x) =
          (Pi.basisFun ℝ (Fin (m + 1))).orientation then integralModelSimplex m
      else -integralModelSimplex m := by
  obtain ⟨ψ, hψ⟩ := exists_orientedBallParam o x
  have h0 : (0 : Fin (m + 1) → ℝ) ∈ ψ.domain :=
    ψ.closedBall_subset (Metric.mem_closedBall_self (by norm_num))
  have hxp : x ∈ ψ.imageOpens := ⟨0, h0, hψ⟩
  obtain ⟨A, hAv, hAo⟩ := ψ.orientation_eq 0 h0
  have hA : mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) I ψ.toFun 0 = A.toContinuousLinearMap := by
    ext v
    exact (hAv v).symm
  have hd := (ψ.contMDiffOn.contMDiffAt (ψ.isOpen_domain.mem_nhds h0)).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  subst x
  let C := A.trans B
  let f := (partialHomeomorph ψ).trans e
  have hf : (0 : Fin (m + 1) → ℝ) ∈ f.source := ⟨h0, hx⟩
  have hdC : HasFDerivAt f C.toContinuousLinearMap 0 := by
    have h := hB.comp 0 hd.hasMFDerivAt
    rw [hA] at h
    exact h.hasFDerivAt
  have hinv : HasFDerivAt f.symm C.symm.toContinuousLinearMap (f 0) := by
    apply f.hasFDerivAt_symm (f.map_source hf)
    rwa [f.left_inv hf]
  have hy : (partialHomeomorph ψ).symm (ψ.toFun 0) = 0 :=
    (partialHomeomorph ψ).left_inv h0
  have hsign := normalizedLocalMaps_transition_sign (partialHomeomorph ψ).symm e
    (ψ.toFun 0) hxp hx
  simp only [OpenPartialHomeomorph.symm_symm] at hsign
  have hdC' : HasFDerivAt f C.toContinuousLinearMap
      ((partialHomeomorph ψ).symm (ψ.toFun 0)) := by simpa only [hy] using hdC
  have hinv' : DifferentiableAt ℝ f.symm
      (f ((partialHomeomorph ψ).symm (ψ.toFun 0))) := by
    simpa only [hy] using hinv.differentiableAt
  have h := hsign hdC'.differentiableAt hinv'
  erw [hdC'.fderiv] at h
  have hn : Module.finrank ℝ (Fin (m + 1) → ℝ) = m + 1 := by simp
  erw [hn] at h
  have hv := LinearMap.congr_fun h (orientedModelLocalClass o (ψ.toFun 0))
  change (SignType.sign (LinearMap.det C.toLinearEquiv.toLinearMap) : ℤ) •
    (normalizedLocalHomologyIso (m + 1) (partialHomeomorph ψ).symm (ψ.toFun 0) hxp).hom.hom
      (orientedModelLocalClass o (ψ.toFun 0)) = _ at hv
  rw [orientedModelLocalClass_normalized] at hv
  have hmap : Orientation.map _ C.toLinearEquiv (Pi.basisFun ℝ (Fin (m + 1))).orientation =
      Orientation.map _ B.toLinearEquiv (o.orientation (ψ.toFun 0)) := by
    change Orientation.map _ (A.toLinearEquiv.trans B.toLinearEquiv) _ = _
    rw [DifferentialGeometry.orientation_map_trans, hAo]
  change (SignType.sign (LinearMap.det C.toLinearEquiv.toLinearMap) : ℤ) •
    integralModelSimplex m = (normalizedLocalHomologyIso (m + 1) e (ψ.toFun 0) hx).hom.hom
      (orientedModelLocalClass o (ψ.toFun 0)) at hv
  rw [← hv]
  split_ifs with ho
  · have hpos : 0 < LinearMap.det C.toLinearEquiv.toLinearMap :=
      (Orientation.map_eq_iff_det_pos (Pi.basisFun ℝ (Fin (m + 1))).orientation
        C.toLinearEquiv (by simp)).mp (hmap.trans ho)
    rw [sign_pos hpos]
    simp
  · have hneg : LinearMap.det C.toLinearEquiv.toLinearMap < 0 :=
      (Orientation.map_eq_neg_iff_det_neg (Pi.basisFun ℝ (Fin (m + 1))).orientation
        C.toLinearEquiv (by simp)).mp
        (hmap.trans ((Orientation.ne_iff_eq_neg _ _ (by simp)).mp ho))
    rw [sign_neg hneg]
    simp

end IndexTheory.SpinCIndex.IntegralLocalCoordinateOrientation
