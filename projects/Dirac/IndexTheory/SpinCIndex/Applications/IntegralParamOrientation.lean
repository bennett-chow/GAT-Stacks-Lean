import IndexTheory.SpinCIndex.Applications.OrientedParamDifferential
import IndexTheory.SpinCIndex.Applications.LocalHomologyTransition
import IndexTheory.SpinCIndex.Applications.IntegralModelSimplex
import IndexTheory.DeRham.OrientedBallExistence
import IndexTheory.DeRham.SmoothLocalHomologyBall

/-!
# A coherent original integral local class from positive parametrizations

The normalized inverse local-homology maps of ANY two positive
parametrizations agree. The fixed coefficient-one model simplex therefore
selects one local class independent of the centered parametrization used
to define it. Every sufficiently small positive chart-ball simplex represents
that same class, and these classes are locally realized on compact chart
balls. No integral primitivity or tangent-chart generator comparison is
asserted here, and no integration or index theorem is used.
-/

noncomputable section
open CategoryTheory TopologicalSpace Set
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.IntegralParamOrientation
open OrientedBallLocalHomology OrientedParamDifferential LocalHomologyTransition
open IntegralRelativeSimplexMap IntegralSmoothRelativeSimplex IntegralModelSimplex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {m : ℕ} {o : ManifoldOrientation I M (m + 1)}

theorem normalizedInverseMaps_eq [T1Space M] (ψ φ : OrientedBallParam m o)
    (x : M) (hx : x ∈ ψ.imageOpens) (hx' : x ∈ φ.imageOpens) :
    (normalizedLocalHomologyIso (m + 1) (partialHomeomorph ψ).symm x hx).hom.hom =
      (normalizedLocalHomologyIso (m + 1) (partialHomeomorph φ).symm x hx').hom.hom := by
  let y := (partialHomeomorph ψ).symm x
  have hy : y ∈ ψ.domain := (partialHomeomorph ψ).map_target hx
  have heq : ψ.toFun y = x := (partialHomeomorph ψ).right_inv hx
  have hxy : ψ.toFun y ∈ φ.imageOpens := heq.symm ▸ hx'
  let e := (partialHomeomorph ψ).trans (partialHomeomorph φ).symm
  have he : y ∈ e.source := ⟨hy, hxy⟩
  obtain ⟨A, hA, hdet⟩ := exists_positive_transition_derivative ψ φ y hy hxy
  have hA' : HasFDerivAt e A.toContinuousLinearMap y := hA
  have hinv : HasFDerivAt e.symm A.symm.toContinuousLinearMap (e y) := by
    apply e.hasFDerivAt_symm (e.map_source he)
    rwa [e.left_inv he]
  have h := normalizedLocalMaps_transition_sign (partialHomeomorph ψ).symm
    (partialHomeomorph φ).symm x hx hx' hA'.differentiableAt hinv.differentiableAt
  simp only [OpenPartialHomeomorph.symm_symm] at h
  erw [hA'.fderiv] at h
  erw [sign_pos hdet, SignType.coe_one, one_smul] at h
  have hn : Module.finrank ℝ (Fin (m + 1) → ℝ) = m + 1 := by simp
  erw [hn] at h
  exact h

private theorem inverse_simplex_faces_avoid (ψ : OrientedBallParam m o)
    (x : M) (hx : x ∈ ψ.imageOpens)
    (hσ : ∀ (i : Fin (m + 2)) t, (ψ.simplex.face i).1 t ∈ ({x}ᶜ : Set M)) :
    ∀ (i : Fin (m + 2)) t, ((tauSimplex (m + 1)).face i).1 t ∈
      ({(partialHomeomorph ψ).symm x}ᶜ : Set _) := by
  intro i t h
  apply hσ i t
  change ψ.toFun (tauMap (m + 1) (faceMap i t)) = x
  change tauMap (m + 1) (faceMap i t) = (partialHomeomorph ψ).symm x at h
  rw [h]
  exact (partialHomeomorph ψ).right_inv hx

theorem localHomologyInverseMap_simplexClass [T1Space M] (ψ : OrientedBallParam m o)
    (x : M) (hx : x ∈ ψ.imageOpens)
    (hσ : ∀ (i : Fin (m + 2)) t, (ψ.simplex.face i).1 t ∈ ({x}ᶜ : Set M)) :
    (integralLocalHomologyOpenPartialHomeomorphIso (m + 1) (partialHomeomorph ψ).symm x hx).hom.hom
      (integralSmoothRelativeClass (I := I) m ({x}ᶜ : Set M) ψ.simplex hσ) =
      integralSmoothRelativeClass (I := 𝓘(ℝ, Fin (m + 1) → ℝ)) m
        ({(partialHomeomorph ψ).symm x}ᶜ : Set _) (tauSimplex (m + 1))
        (inverse_simplex_faces_avoid ψ x hx hσ) := by
  apply integralSmoothRelativeClass_localMap m (partialHomeomorph ψ).symm
    (contMDiffOn_partialHomeomorph_symm ψ)
  · intro t
    exact ⟨tauMap (m + 1) t, ψ.tauMap_mem t t.2, rfl⟩
  · intro t
    exact ((partialHomeomorph ψ).left_inv (ψ.tauMap_mem t t.2)).symm



theorem normalizedInverseMap_simplexClass [T1Space M] (ψ : OrientedBallParam m o)
    (x : M) (hx : x ∈ ψ.imageOpens)
    (hnorm : ‖(partialHomeomorph ψ).symm x‖ < 1 / ((m : ℝ) + 1))
    (hσ : ∀ (i : Fin (m + 2)) t, (ψ.simplex.face i).1 t ∈ ({x}ᶜ : Set M)) :
    (normalizedLocalHomologyIso (m + 1) (partialHomeomorph ψ).symm x hx).hom.hom
      (integralSmoothRelativeClass (I := I) m ({x}ᶜ : Set M) ψ.simplex hσ) =
      integralModelSimplex m := by
  change integralRelativeHomologyMap (m + 1)
    (toContinuousMap (Homeomorph.subRight ((partialHomeomorph ψ).symm x)))
    (fun _ hz => sub_ne_zero.mpr hz)
      ((integralLocalHomologyOpenPartialHomeomorphIso (m + 1) (partialHomeomorph ψ).symm x hx).hom.hom
        (integralSmoothRelativeClass (I := I) m ({x}ᶜ : Set M) ψ.simplex hσ)) = _
  rw [localHomologyInverseMap_simplexClass]
  exact integralModelPointSimplex_translation m ((partialHomeomorph ψ).symm x) hnorm



private def centeredParam (o : ManifoldOrientation I M (m + 1)) (x : M) : OrientedBallParam m o :=
  Classical.choose (exists_orientedBallParam o x)

private theorem centeredParam_center (o : ManifoldOrientation I M (m + 1)) (x : M) :
    (centeredParam o x).toFun 0 = x := Classical.choose_spec (exists_orientedBallParam o x)

private theorem centeredParam_image (o : ManifoldOrientation I M (m + 1)) (x : M) :
    x ∈ (centeredParam o x).imageOpens :=
  ⟨0, (centeredParam o x).closedBall_subset (Metric.mem_closedBall_self (by norm_num)),
    centeredParam_center o x⟩

def orientedModelLocalClass [T1Space M] (o : ManifoldOrientation I M (m + 1)) (x : M) :
    integralLocalHomology (m + 1) x :=
  (normalizedLocalHomologyIso (m + 1) (partialHomeomorph (centeredParam o x)).symm x
    (centeredParam_image o x)).inv.hom (integralModelSimplex m)

theorem orientedModelLocalClass_normalized [T1Space M]
    (o : ManifoldOrientation I M (m + 1)) (ψ : OrientedBallParam m o)
    (x : M) (hx : x ∈ ψ.imageOpens) :
    (normalizedLocalHomologyIso (m + 1) (partialHomeomorph ψ).symm x hx).hom.hom
      (orientedModelLocalClass o x) = integralModelSimplex m := by
  let J := normalizedLocalHomologyIso (m + 1) (partialHomeomorph (centeredParam o x)).symm x
    (centeredParam_image o x)
  change (normalizedLocalHomologyIso (m + 1) (partialHomeomorph ψ).symm x hx).hom.hom
    (J.inv.hom (integralModelSimplex m)) = _
  rw [← normalizedInverseMaps_eq (centeredParam o x) ψ x (centeredParam_image o x) hx]
  exact congrArg (fun f => f.hom (integralModelSimplex m)) J.inv_hom_id

theorem orientedModelLocalClass_eq_simplex [T1Space M]
    (o : ManifoldOrientation I M (m + 1)) (ψ : OrientedBallParam m o)
    (x : M) (hx : x ∈ ψ.imageOpens)
    (hnorm : ‖(partialHomeomorph ψ).symm x‖ < 1 / ((m : ℝ) + 1))
    (hσ : ∀ (i : Fin (m + 2)) t, (ψ.simplex.face i).1 t ∈ ({x}ᶜ : Set M)) :
    orientedModelLocalClass o x =
      integralSmoothRelativeClass (I := I) m ({x}ᶜ : Set M) ψ.simplex hσ := by
  apply (normalizedLocalHomologyIso (m + 1) (partialHomeomorph ψ).symm x hx).toLinearEquiv.injective
  exact (orientedModelLocalClass_normalized o ψ x hx).trans
    (normalizedInverseMap_simplexClass ψ x hx hnorm hσ).symm



omit [I.Boundaryless] in
private theorem ball_simplex_faces_avoid_point (ψ : OrientedBallParam m o)
    {r : ℝ} (hr : r < 1 / ((m : ℝ) + 1)) {x : M} (hx : x ∈ ψ.ballImage r) :
    ∀ (i : Fin (m + 2)) t, (ψ.simplex.face i).1 t ∈ ({x}ᶜ : Set M) := by
  intro i t h
  exact ψ.simplex_face_not_mem hr i t (h.symm ▸ hx)

theorem orientedModelLocalClass_eq_of_mem_ball [T1Space M]
    (o : ManifoldOrientation I M (m + 1)) (ψ : OrientedBallParam m o)
    {r : ℝ} (hr : r < 1 / ((m : ℝ) + 1)) {x : M} (hx : x ∈ ψ.ballImage r) :
    orientedModelLocalClass o x =
      integralSmoothRelativeClass (I := I) m ({x}ᶜ : Set M) ψ.simplex
        (ball_simplex_faces_avoid_point ψ hr hx) := by
  have hr1 : r ≤ 1 := by
    have hbound : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    exact hr.le.trans hbound
  obtain ⟨y, hy, hyx⟩ := hx
  have hyd : y ∈ ψ.domain := ψ.closedBall_subset (Metric.closedBall_subset_closedBall hr1 hy)
  have hxi : x ∈ ψ.imageOpens := ⟨y, hyd, hyx⟩
  have hnorm : ‖(partialHomeomorph ψ).symm x‖ < 1 / ((m : ℝ) + 1) := by
    rw [← hyx]
    erw [(partialHomeomorph ψ).left_inv hyd]
    exact (mem_closedBall_zero_iff.mp hy).trans_lt hr
  exact orientedModelLocalClass_eq_simplex o ψ x hxi hnorm _

theorem orientedModelLocalClass_locally_realized [T1Space M]
    (o : ManifoldOrientation I M (m + 1)) (p : M) :
    ∃ L : Set M, IsCompact L ∧ p ∈ interior L ∧
      ∃ a : integralRelativeHomology (m + 1) Lᶜ, ∀ x (hx : x ∈ L),
        integralRelativeHomologyMap (m + 1) (ContinuousMap.id M)
          (show Lᶜ ⊆ ({x}ᶜ : Set M) from compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) a =
            orientedModelLocalClass o x := by
  obtain ⟨ψ, hψ⟩ := exists_orientedBallParam o p
  let r : ℝ := (1 / ((m : ℝ) + 1)) / 2
  have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
  have hr0 : 0 < r := half_pos hpos
  have hr : r < 1 / ((m : ℝ) + 1) := half_lt_self hpos
  have hr1 : r ≤ 1 := by
    have hbound : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    exact hr.le.trans hbound
  have hsub : Metric.ball (0 : Fin (m + 1) → ℝ) r ⊆ ψ.domain := fun z hz =>
    ψ.closedBall_subset (Metric.closedBall_subset_closedBall hr1 (Metric.ball_subset_closedBall hz))
  have hp : p ∈ interior (ψ.ballImage r) := by
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset
      ((ψ.isOpen_image _ hsub Metric.isOpen_ball).mem_nhds
        (show p ∈ ψ.toFun '' Metric.ball 0 r from ⟨0, Metric.mem_ball_self hr0, hψ⟩))
      (Set.image_mono Metric.ball_subset_closedBall)
  refine ⟨ψ.ballImage r, ψ.isCompact_ballImage hr1, hp,
    integralSmoothRelativeClass (I := I) m (ψ.ballImage r)ᶜ ψ.simplex
      (ψ.simplex_face_not_mem hr), ?_⟩
  intro x hx
  rw [IntegralRelativeRestriction.integralSmoothRelativeClass_mono]
  exact (orientedModelLocalClass_eq_of_mem_ball o ψ hr hx).symm

end IndexTheory.SpinCIndex.IntegralParamOrientation
