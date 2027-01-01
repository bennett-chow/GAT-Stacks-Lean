import IndexTheory.SpinCIndex.Applications.OrientedBallLocalHomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalDerivativeComparison
import DifferentialGeometry.External.CanonicalTopology.LinearAlgebra.Orientation

/-!
# Actual positive transitions between oriented parametrizations

The actual inverse is smooth on the original open image. Its differential
is the inverse of the same parametrization differential. Transitions carry
the standard model orientation to itself, so their actual derivative has
positive determinant. The induced original integral local-homology map,
normalized by translation to zero, is therefore the identity transport.
-/

noncomputable section
open CategoryTheory TopologicalSpace Set
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.OrientedParamDifferential
open OrientedBallLocalHomology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {m : ℕ} {o : ManifoldOrientation I M (m + 1)}

theorem partialHomeomorph_symm_apply (ψ : OrientedBallParam m o) (x : ψ.imageOpens) :
    (partialHomeomorph ψ).symm x = (ψ.diffeomorph.symm x : Fin (m + 1) → ℝ) := by
  apply ψ.injOn
  · exact (partialHomeomorph ψ).map_target x.property
  · exact (ψ.diffeomorph.symm x).property
  · change (partialHomeomorph ψ) ((partialHomeomorph ψ).symm x) = _
    rw [(partialHomeomorph ψ).right_inv x.property, ψ.toFun_diffeomorph_symm]

theorem contMDiffOn_partialHomeomorph_symm (ψ : OrientedBallParam m o) :
    ContMDiffOn I 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ (partialHomeomorph ψ).symm ψ.imageOpens := by
  intro x hx
  have hs : ContMDiff I 𝓘(ℝ, Fin (m + 1) → ℝ) ∞
      (fun z : ψ.imageOpens => (ψ.diffeomorph.symm z : Fin (m + 1) → ℝ)) :=
    contMDiff_subtype_val.comp ψ.diffeomorph.symm.contMDiff
  have heq : (fun z : ψ.imageOpens => (partialHomeomorph ψ).symm z) =
      (fun z : ψ.imageOpens => (ψ.diffeomorph.symm z : Fin (m + 1) → ℝ)) :=
    funext (partialHomeomorph_symm_apply ψ)
  have hs' : ContMDiffAt I 𝓘(ℝ, Fin (m + 1) → ℝ) ∞
      (fun z : ψ.imageOpens => (partialHomeomorph ψ).symm z) ⟨x, hx⟩ := by
    rw [heq]
    exact hs.contMDiffAt
  exact (contMDiffAt_subtype_iff.mp hs').contMDiffWithinAt


private theorem mfderiv_partialHomeomorph_symm (ψ : OrientedBallParam m o)
    (y : Fin (m + 1) → ℝ) (hy : y ∈ ψ.domain)
    (A : (Fin (m + 1) → ℝ) ≃L[ℝ] TangentSpace I (ψ.toFun y))
    (hA : mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) I ψ.toFun y = A.toContinuousLinearMap) :
    mfderiv I 𝓘(ℝ, Fin (m + 1) → ℝ) (partialHomeomorph ψ).symm (ψ.toFun y) =
      A.symm.toContinuousLinearMap := by
  have hd := (ψ.contMDiffOn.contMDiffAt (ψ.isOpen_domain.mem_nhds hy)).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hd' := ((contMDiffOn_partialHomeomorph_symm ψ).contMDiffAt
    (ψ.imageOpens.isOpen.mem_nhds (show ψ.toFun y ∈ ψ.imageOpens from ⟨y, hy, rfl⟩))).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hleft :
      (mfderiv I 𝓘(ℝ, Fin (m + 1) → ℝ) (partialHomeomorph ψ).symm (ψ.toFun y)).comp
        A.toContinuousLinearMap = ContinuousLinearMap.id ℝ (Fin (m + 1) → ℝ) := by
    rw [← hA]
    erw [← mfderiv_comp y hd' hd]
    have heq : (partialHomeomorph ψ).symm ∘ ψ.toFun =ᶠ[𝓝 y] id :=
      (partialHomeomorph ψ).eventually_left_inverse hy
    rw [heq.mfderiv_eq, mfderiv_id]
    rfl
  ext v
  have h := congrArg (fun f => f (A.symm v)) hleft
  change (mfderiv I 𝓘(ℝ, Fin (m + 1) → ℝ) (partialHomeomorph ψ).symm (ψ.toFun y)) (A (A.symm v)) = A.symm v at h
  rw [A.apply_symm_apply] at h
  exact h

theorem exists_positive_transition_derivative (ψ φ : OrientedBallParam m o)
    (y : Fin (m + 1) → ℝ) (hy : y ∈ ψ.domain) (hxy : ψ.toFun y ∈ φ.imageOpens) :
    ∃ A : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ),
      HasFDerivAt ((partialHomeomorph ψ).trans (partialHomeomorph φ).symm)
        A.toContinuousLinearMap y ∧ 0 < LinearMap.det A.toLinearEquiv.toLinearMap := by
  let z := (partialHomeomorph φ).symm (ψ.toFun y)
  have hz : z ∈ φ.domain := (partialHomeomorph φ).map_target hxy
  have heq : φ.toFun z = ψ.toFun y := (partialHomeomorph φ).right_inv hxy
  obtain ⟨A, hAv, hAo⟩ := ψ.orientation_eq y hy
  obtain ⟨B, hBv, hBo⟩ := φ.orientation_eq z hz
  have hA : mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) I ψ.toFun y = A.toContinuousLinearMap := by
    ext v
    exact (hAv v).symm
  have hB : mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) I φ.toFun z = B.toContinuousLinearMap := by
    ext v
    exact (hBv v).symm
  let C := A.trans B.symm
  have hd := (ψ.contMDiffOn.contMDiffAt (ψ.isOpen_domain.mem_nhds hy)).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hd' := ((contMDiffOn_partialHomeomorph_symm φ).contMDiffAt
    (φ.imageOpens.isOpen.mem_nhds hxy)).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hB' : mfderiv I 𝓘(ℝ, Fin (m + 1) → ℝ) (partialHomeomorph φ).symm (ψ.toFun y) =
      B.symm.toContinuousLinearMap := by
    rw [← heq]
    exact mfderiv_partialHomeomorph_symm φ z hz B hB
  have hdC : HasFDerivAt ((partialHomeomorph ψ).trans (partialHomeomorph φ).symm)
      C.toContinuousLinearMap y := by
    have h := hd'.hasMFDerivAt.comp y hd.hasMFDerivAt
    rw [hA, hB'] at h
    exact h.hasFDerivAt
  refine ⟨C, hdC, ?_⟩
  apply (Orientation.map_eq_iff_det_pos (Pi.basisFun ℝ (Fin (m + 1))).orientation
    C.toLinearEquiv (by simp)).mp
  change Orientation.map _ (A.toLinearEquiv.trans B.toLinearEquiv.symm)
    (Pi.basisFun ℝ (Fin (m + 1))).orientation = _
  erw [DifferentialGeometry.orientation_map_trans]
  rw [hAo, ← heq, ← hBo]
  exact (Orientation.map _ B.toLinearEquiv).symm_apply_apply _



theorem normalized_transition_map (ψ φ : OrientedBallParam m o)
    (y : Fin (m + 1) → ℝ) (hy : y ∈ ψ.domain) (hxy : ψ.toFun y ∈ φ.imageOpens) :
    let e := (partialHomeomorph ψ).trans (partialHomeomorph φ).symm
    (integralRelativeHomologyMap (m + 1) (toContinuousMap (Homeomorph.subRight (e y)))
      (show MapsTo (Homeomorph.subRight (e y)) ({e y}ᶜ : Set _) ({0}ᶜ : Set _)
        from fun _ hx => sub_ne_zero.mpr hx)).comp
      (integralLocalHomologyOpenPartialHomeomorphIso (m + 1) e y ⟨hy, hxy⟩).hom.hom =
    integralRelativeHomologyMap (m + 1) (toContinuousMap (Homeomorph.subRight y))
      (show MapsTo (Homeomorph.subRight y) ({y}ᶜ : Set _) ({0}ᶜ : Set _)
        from fun _ hx => sub_ne_zero.mpr hx) := by
  let e := (partialHomeomorph ψ).trans (partialHomeomorph φ).symm
  have he : y ∈ e.source := ⟨hy, hxy⟩
  obtain ⟨A, hA, hdet⟩ := exists_positive_transition_derivative ψ φ y hy hxy
  have hA' : HasFDerivAt e A.toContinuousLinearMap y := hA
  have hinv : HasFDerivAt e.symm A.symm.toContinuousLinearMap (e y) := by
    apply e.hasFDerivAt_symm (e.map_source he)
    rwa [e.left_inv he]
  have h := integralLocalHomologyOpenPartialHomeomorphIso_translation_eq_det_sign
    e y he hA'.differentiableAt hinv.differentiableAt
  rw [hA'.fderiv] at h
  erw [sign_pos hdet, SignType.coe_one, one_smul] at h
  have hn : Module.finrank ℝ (Fin (m + 1) → ℝ) = m + 1 := by simp
  erw [hn] at h
  exact h

end IndexTheory.SpinCIndex.OrientedParamDifferential
