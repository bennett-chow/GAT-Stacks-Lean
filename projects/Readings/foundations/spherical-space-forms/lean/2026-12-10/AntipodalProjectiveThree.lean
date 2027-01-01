/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Topology.FundamentalGroup.Sphere
import DifferentialGeometry.Topology.ProjectiveSpace.Projectivization
import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.PositiveSpaceForm
import DifferentialGeometry.Topology.ThreeManifold.Closed
import DifferentialGeometry.Geometry.Metric.ProjectiveSpace
import DifferentialGeometry.Geometry.Metric.PullbackScaling
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Curvature.Sphere.ConstCurvature
import DifferentialGeometry.Topology.Covering.DeckGroup
import DifferentialGeometry.Topology.ProjectiveSpace.Real
import Mathlib.Data.ZMod.QuotientGroup
import DifferentialGeometry.Geometry.Metric.Sphere.Round.GreatCircle
import Mathlib.Topology.Homotopy.Lifting
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition
import DifferentialGeometry.Topology.Covering.DeckDiffeomorph
import DifferentialGeometry.Topology.Covering.FiniteDeckGroup
import DifferentialGeometry.Topology.Covering.QuotientDiffeomorph

/-! # The antipodal quotient of the round three-sphere

The projection sends a vector to the line it spans. Its two lifts are antipodes.
The round metric of radius √6 descends to real projective three-space with
sectional curvature 1/6. A great semicircle projects to a noncontractible loop.

With Lean 4.35.0-rc3 and the public DifferentialGeometry library at commit
`10ddf1ae376ca4679fbeca5631e37de9f1a32342`, build the imports and run
`lake env lean -DwarningAsError=true AntipodalProjectiveThree.lean`.
-/

/-! # The two lifts of a real projective point

The canonical projection sends a unit vector to the real line it spans.
That line meets every sphere of positive radius in exactly two antipodal points.
-/

namespace DifferentialGeometry.Geometry

open Set

/-- The projective point represented by a unit vector is its one-dimensional
linear span in real four-space. -/
theorem projectiveThree_projection_line (z : Topology.SphereThree) :
    (realProjectiveSpaceEquivProjectivization (realProjectiveSpaceQuotientMap z)).submodule =
      ℝ ∙ (z : EuclideanSpace ℝ (Fin 4)) := by
  exact Projectivization.submodule_mk (K := ℝ) _ (ne_zero_of_mem_unit_sphere z)
-- End of projectiveThree_projection_line

/-- On the angular model of the three-sphere the fiber of the canonical
projection is exactly the pair consisting of a vector and its distinct antipode. -/
theorem projectiveThree_fiber (z : Topology.SphereThree) :
    realProjectiveSpaceQuotientMap ⁻¹' {realProjectiveSpaceQuotientMap z} = {z, -z} ∧
      z ≠ -z := by
  refine ⟨?_, ne_neg_of_mem_unit_sphere ℝ z⟩
  ext w
  simp only [mem_preimage, mem_singleton_iff, mem_insert_iff,
    realProjectiveSpaceQuotientMap_eq_iff]
  apply or_congr_right
  constructor
  · exact fun h => Subtype.ext h
  · exact fun h => congrArg Subtype.val h
-- End of projectiveThree_fiber

/-- Every projective point has two distinct lifts. -/
theorem projectiveThree_eachFiber (p : RealProjectiveThreeSpace) :
    ∃ z : Topology.SphereThree, realProjectiveSpaceQuotientMap z = p ∧
      realProjectiveSpaceQuotientMap ⁻¹' {p} = {z, -z} ∧ z ≠ -z := by
  obtain ⟨z, rfl⟩ := realProjectiveSpaceQuotientMap_surjective p
  exact ⟨z, rfl, projectiveThree_fiber z⟩
-- End of projectiveThree_eachFiber

/-- In Euclidean four-space the same projective line intersects the sphere
of radius `r` in `r • z` and its antipode. -/
theorem projectiveThree_sphere_inter_line (r : ℝ) (hr : 0 < r) (z : Topology.SphereThree) :
    _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) r ∩
      ↑(realProjectiveSpaceEquivProjectivization (realProjectiveSpaceQuotientMap z)).submodule =
      {r • (z : EuclideanSpace ℝ (Fin 4)), -(r • (z : EuclideanSpace ℝ (Fin 4)))} := by
  rw [projectiveThree_projection_line]
  ext w
  simp only [mem_inter_iff, mem_sphere_zero_iff_norm, SetLike.mem_coe,
    Submodule.mem_span_singleton, mem_insert_iff, mem_singleton_iff]
  have hz : ‖(z : EuclideanSpace ℝ (Fin 4))‖ = 1 := norm_eq_of_mem_sphere z
  constructor
  · rintro ⟨hn, a, rfl⟩
    rw [norm_smul, hz, mul_one, Real.norm_eq_abs] at hn
    rcases (abs_eq hr.le).mp hn with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (neg_smul _ _)
  · rintro (rfl | rfl)
    · exact ⟨by rw [norm_smul, hz, mul_one, Real.norm_eq_abs, abs_of_pos hr], r, rfl⟩
    · exact ⟨by rw [norm_neg, norm_smul, hz, mul_one, Real.norm_eq_abs, abs_of_pos hr],
        -r, neg_smul _ _⟩
-- End of projectiveThree_sphere_inter_line

end DifferentialGeometry.Geometry

/-! # From sectional curvature to the curvature identity for a spherical cover -/

namespace DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- If every tangent two-plane has curvature `c`, its curvature numerator is
`c` times the Gram determinant. For a dependent pair both sides vanish. -/
theorem metricRm04StandardAt_eq_const_mul_gram_of_sectionalCurvature
    (g : SmoothRiemannianMetric I M) {c : ℝ}
    (hsec : ∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      sectionalCurvature g x v w = c)
    (x : M) (v w : TangentSpace I x) :
    metricRm04StandardAt g x v w w v = c * (g.inner x v v * g.inner x w w -
      g.inner x v w * g.inner x v w) := by
  by_cases hpair : LinearIndependent ℝ ![v, w]
  · have hpos := sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hpair
    have hcurv := hsec x v w hpair
    rw [sectionalCurvature_eq_metricRm04StandardAt_div] at hcurv
    rw [sectionalCurvatureDenominator_def] at hpos
    simpa only [pow_two] using (div_eq_iff hpos.ne').mp hcurv
  · have hzero : sectionalCurvatureDenominator g x v w = 0 := by
      apply le_antisymm _ (sectionalCurvatureDenominator_nonneg g x v w)
      exact le_of_not_gt (fun hpos => hpair
        (linearIndependent_pair_of_sectionalCurvatureDenominator_pos g x v w hpos))
    rw [sectionalCurvatureDenominator_def, pow_two] at hzero
    rw [metricRm04StandardAt_eq_zero_of_not_linearIndependent g x v w hpair, hzero, mul_zero]
-- End of metricRm04StandardAt_eq_const_mul_gram_of_sectionalCurvature

end DifferentialGeometry.Geometry.Riemannian

/-! # The normalized spherical universal cover

The angular model of the round sphere of radius `r` is the unit sphere with
its round metric multiplied by `r^2`. With sectional curvature `1/6` the
universal covering projection pulls the given metric back to that model for
`r = √6`.
-/

namespace DifferentialGeometry.Geometry

open Bundle
open scoped _root_.Manifold ContDiff

private instance roundCoverThreeFinrank :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

/-- The round three-sphere of radius `r` in angular coordinates. -/
noncomputable def roundThreeMetricOfRadius (r : ℝ) (hr : 0 < r) :
    SmoothRiemannianMetric (𝓡 3) Topology.SphereThree :=
  scaleMetric (r ^ 2) (sq_pos_of_pos hr) (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3))
-- End of roundThreeMetricOfRadius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The universal spherical cover of a closed three-manifold of sectional curvature
one sixth, with the lifted metric equal to the round metric of radius `√6`. -/
theorem exists_roundCover_sqrtSix
    (hM : Topology.ThreeManifold.isClosedThreeManifold (I := I) (M := M))
    (g : SmoothRiemannianMetric I M)
    (hsec : ∀ (x : M) (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g x v w = 1 / 6) :
    ∃ (q : Topology.SphereThree → M) (hlocal : IsLocalDiffeomorph (𝓡 3) I ∞ q),
      IsQuotientCoveringMap q (coveringDeckGroup q) ∧ SimplyConnectedSpace Topology.SphereThree ∧
      localPullMetric g q hlocal = roundThreeMetricOfRadius (Real.sqrt 6) (by positivity) := by
  let : I.Boundaryless := hM.2.2.1
  obtain ⟨q, hlocal, hquot, hmetric⟩ :=
    exists_round_sphere_quotient_cover_of_constant_positive_sectional_curvature
      (n := 3) (by decide) hM.1 hM.2.1 hM.2.2.1 hM.2.2.2 g (1 / 6) (by norm_num)
      (Riemannian.metricRm04StandardAt_eq_const_mul_gram_of_sectionalCurvature g hsec)
  refine ⟨q, hlocal, hquot, Topology.sphereThreeSimplyConnectedSpace, ?_⟩
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [localPullMetric_inner, roundThreeMetricOfRadius, scaleMetric_inner,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  have h := hmetric x v w
  rw [scaleMetric_inner] at h
  linarith
-- End of exists_roundCover_sqrtSix

end DifferentialGeometry.Geometry

/-! # The round metric on real projective three-space at the scale of Figure 1.12 -/

namespace DifferentialGeometry.Geometry

open scoped _root_.Manifold ContDiff

private instance projectiveThreeFinrank :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

/-- The round projective metric for a covering sphere of radius √6. -/
noncomputable def roundProjectiveThreeMetric :
    SmoothRiemannianMetric (𝓡 3) RealProjectiveThreeSpace :=
  scaleMetric 6 (by norm_num) (roundProjectiveMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3))
-- End of roundProjectiveThreeMetric

/-- The metric on real projective three-space lifts to the round metric of radius √6
by the canonical antipodal covering projection. -/
theorem projectiveThree_pullback_roundMetric :
    localPullMetric roundProjectiveThreeMetric realProjectiveSpaceQuotientMap
      realProjectiveSpaceQuotientMap_isLocalDiffeomorph =
        roundThreeMetricOfRadius (Real.sqrt 6) (by positivity) := by
  simp only [roundProjectiveThreeMetric, roundThreeMetricOfRadius, localPullMetric_scaleMetric,
    localPullMetric_roundProjectiveMetric, Real.sq_sqrt (by norm_num : 0 ≤ (6 : ℝ))]
-- End of projectiveThree_pullback_roundMetric

/-- Every two-plane of round real projective three-space has sectional curvature one sixth. -/
theorem projectiveThree_sectional_one_sixth (x : RealProjectiveThreeSpace)
    (v w : TangentSpace (𝓡 3) x) (hvw : LinearIndependent ℝ ![v, w]) :
    Riemannian.sectionalCurvature roundProjectiveThreeMetric x v w = 1 / 6 := by
  let g := roundProjectiveMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)
  let p := realProjectiveSpaceQuotientMap (E := EuclideanSpace ℝ (Fin 4))
  have hp : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p := realProjectiveSpaceQuotientMap_isLocalDiffeomorph
  obtain ⟨z, rfl⟩ := realProjectiveSpaceQuotientMap_surjective x
  have hden := Riemannian.sectionalCurvatureDenominator_pos_of_linearIndependent g _ v w hvw
  rw [Riemannian.sectionalCurvatureDenominator_def] at hden
  let D := hp.mfderivToContinuousLinearEquiv (by decide) z
  have hD : Function.Surjective (mfderiv (𝓡 3) (𝓡 3) p z) := by
    rw [← hp.mfderivToContinuousLinearEquiv_coe (by decide) z]
    exact D.surjective
  obtain ⟨V, hV⟩ := hD v
  obtain ⟨W, hW⟩ := hD w
  have hRm := roundMetric_sec_value (n := 3) z V W
  rw [← localPullMetric_roundProjectiveMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)] at hRm
  simp only [Curvature.metricRm04StandardAt_localPullMetric, localPullMetric_inner] at hRm
  change Curvature.metricRm04StandardAt g (p z) _ _ _ _ = _ at hRm
  simp only [p] at hV hW
  rw [hV, hW] at hRm
  change Riemannian.sectionalCurvature (scaleMetric 6 (by norm_num) g) (p z) v w = 1 / 6
  rw [Riemannian.sectionalCurvature_scaleMetric,
    Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div,
    hRm, pow_two, div_self (by simpa only [pow_two] using hden.ne')]
  norm_num
-- End of projectiveThree_sectional_one_sixth

end DifferentialGeometry.Geometry

/-! # The two deck transformations of the projective three-space covering -/

namespace DifferentialGeometry.Geometry

/-- The deck group of the canonical map to real projective three-space is precisely
the antipodal group, as a subgroup of permutations of the sphere. Knowing where a
deck transformation sends the north pole determines it on the connected sphere. -/
theorem projectiveThree_deckGroup :
    coveringDeckGroup (realProjectiveSpaceQuotientMap (E := EuclideanSpace ℝ (Fin 4))) =
      realProjectiveSpaceAntipodalGroup (EuclideanSpace ℝ (Fin 4)) := by
  let p := realProjectiveSpaceQuotientMap (E := EuclideanSpace ℝ (Fin 4))
  let hp := realProjectiveSpaceQuotientMap_isQuotientCoveringMap (E := EuclideanSpace ℝ (Fin 4))
  ext φ
  constructor
  · intro hφ
    let γ : coveringDeckGroup p := ⟨φ, hφ⟩
    let z := Topology.sphereThreeNorth
    obtain ⟨ε, hε⟩ := hp.apply_eq_iff_mem_orbit.mp (coveringDeckGroup_map γ z)
    have heq : (φ : Topology.SphereThree → Topology.SphereThree) = (ε • ·) :=
      hp.isCoveringMap.eq_of_comp_eq γ.property.1 (continuous_const_smul ε)
        (funext fun w => (coveringDeckGroup_map γ w).trans (hp.map_smul ε).symm) z hε.symm
    have hperm : φ = ε.1 := Equiv.ext (congrFun heq)
    exact hperm ▸ ε.property
  · intro hφ
    let ε : realProjectiveSpaceAntipodalGroup (EuclideanSpace ℝ (Fin 4)) := ⟨φ, hφ⟩
    exact ⟨continuous_const_smul ε, continuous_const_smul ε⁻¹, fun _ => hp.map_smul ε⟩
-- End of projectiveThree_deckGroup

/-- A permutation commutes with this covering as a deck transformation precisely
when it is the identity or the antipodal permutation. -/
theorem projectiveThree_deck_mem_iff (φ : Equiv.Perm Topology.SphereThree) :
    φ ∈ coveringDeckGroup (realProjectiveSpaceQuotientMap (E := EuclideanSpace ℝ (Fin 4))) ↔
      φ = 1 ∨ φ = (realProjectiveSpaceAntipodalHomeomorph (EuclideanSpace ℝ (Fin 4))).toEquiv := by
  rw [projectiveThree_deckGroup]
  constructor
  · intro h
    exact realProjectiveSpaceAntipodalGroup_eq_one_or_generator ⟨φ, h⟩
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _
-- End of projectiveThree_deck_mem_iff

/-- This actual deck group has two elements. -/
theorem projectiveThree_deck_card :
    Nat.card (coveringDeckGroup (realProjectiveSpaceQuotientMap (E := EuclideanSpace ℝ (Fin 4)))) =
      2 := by
  rw [projectiveThree_deckGroup, realProjectiveSpaceAntipodalGroup, Nat.card_zpowers,
    realProjectiveSpaceAntipodalHomeomorph_orderOf]
-- End of projectiveThree_deck_card

end DifferentialGeometry.Geometry

/-! # The projected great semicircle in round real projective three-space -/

namespace DifferentialGeometry.Geometry

open scoped _root_.Manifold ContDiff RealInnerProductSpace unitInterval

private instance semicircleFinrank :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

/-- Trace the great circle from z to its antipode through the unit direction u. -/
noncomputable def greatSemicircleToAntipode (z : Topology.SphereThree)
    (u : EuclideanSpace ℝ (Fin 4)) (hu : ‖u‖ = 1) (hzu : ⟪(z : EuclideanSpace ℝ (Fin 4)), u⟫ = 0) :
    Path z (-z) where
  toFun t := greatCircle z u hu hzu (Real.pi * (t : ℝ))
  continuous_toFun := (greatCircle_smooth (n := 3) z u hu hzu).continuous.comp
    (continuous_const.mul continuous_subtype_val)
  source' := by simp
  target' := by
    apply Subtype.ext
    simp [greatCircle_val]
-- End of greatSemicircleToAntipode

/-- A path with antipodal endpoints projects to a loop at their common line. -/
noncomputable def projectiveThreeLoop {z : Topology.SphereThree} (c : Path z (-z)) :
    Path (realProjectiveSpaceQuotientMap z) (realProjectiveSpaceQuotientMap z) :=
  (c.map realProjectiveSpaceQuotientMap_isCoveringMap.continuous).cast rfl
    (realProjectiveSpaceQuotientMap_eq_iff.mpr (Or.inr (by simp)))
-- End of projectiveThreeLoop

/-- An endpoint-preserving contraction would identify the lift ending at -z with
the constant lift ending at z. -/
theorem projectiveThreeLoop_not_nullhomotopic {z : Topology.SphereThree} (c : Path z (-z)) :
    ¬ (projectiveThreeLoop c).Homotopic (Path.refl (realProjectiveSpaceQuotientMap z)) := by
  intro h
  let hp := realProjectiveSpaceQuotientMap_isCoveringMap (E := EuclideanSpace ℝ (Fin 4))
  let b := projectiveThreeLoop c
  have hc : c.toContinuousMap = hp.liftPath b.toContinuousMap z b.source :=
    (hp.eq_liftPath_iff' b.source).mpr ⟨rfl, c.source⟩
  have he := hp.liftPath_apply_one_eq_of_homotopicRel
    (γ₀ := b.toContinuousMap) (γ₁ := .const _ (realProjectiveSpaceQuotientMap z)) h z b.source rfl
  rw [← hc, hp.liftPath_const (e := z) (x := realProjectiveSpaceQuotientMap z) rfl] at he
  have hend : -z = z := c.target.symm.trans he
  exact (ne_neg_of_mem_unit_sphere ℝ z) hend.symm
-- End of projectiveThreeLoop_not_nullhomotopic

/-- The great semicircle in the illustration projects to a noncontractible based loop. -/
theorem projectiveThree_semicircle_not_nullhomotopic (z : Topology.SphereThree)
    (u : EuclideanSpace ℝ (Fin 4)) (hu : ‖u‖ = 1) (hzu : ⟪(z : EuclideanSpace ℝ (Fin 4)), u⟫ = 0) :
    ¬ (projectiveThreeLoop (greatSemicircleToAntipode z u hu hzu)).Homotopic
      (Path.refl (realProjectiveSpaceQuotientMap z)) := by
  exact projectiveThreeLoop_not_nullhomotopic _
-- End of projectiveThree_semicircle_not_nullhomotopic

end DifferentialGeometry.Geometry

/-! # Recovering the base of a Riemannian covering as the deck quotient -/

namespace DifferentialGeometry.Geometry

open scoped _root_.Manifold ContDiff

variable {E F H H' N M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E H} {I : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [T2Space N] [LocallyCompactSpace N]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M] [T2Space M]

/-- The covering projection presents its target, with its given metric, as the
quotient of its source by the actual finite group of deck isometries. -/
structure IsRiemannianDeckQuotient (h : SmoothRiemannianMetric J N)
    (g : SmoothRiemannianMetric I M) (p : N → M) : Prop where
  localDiffeomorph : IsLocalDiffeomorph J I ∞ p
  covering : IsQuotientCoveringMap p (coveringDeckGroup p)
  finite : Finite (coveringDeckGroup p)
  fiber : ∀ z w : N, p z = p w ↔ ∃! γ : coveringDeckGroup p, γ • z = w
  deckIsometry : ∀ γ : coveringDeckGroup p,
    Diffeomorph.pullbackMetricCross h (coveringDeckGroupDiffeomorph localDiffeomorph γ) = h
  orbitIsometry :
    letI := finite
    letI := covering.isCancelSMul
    letI : ContMDiffConstSMul J ∞ (coveringDeckGroup p) N :=
      ⟨coveringDeckGroup_contMDiff localDiffeomorph⟩
    let q : N → MulAction.orbitRel.Quotient (coveringDeckGroup p) N := Quotient.mk''
    ∃ e : MulAction.orbitRel.Quotient (coveringDeckGroup p) N ≃ₘ⟮J, I⟯ M,
      (∀ z, e (q z) = p z) ∧
        localPullMetric (Diffeomorph.pullbackMetricCross g e) q
          (MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
            (n := ∞) (G := coveringDeckGroup p) (M := N) J) = h
-- End of IsRiemannianDeckQuotient

/-- Compactness makes the discrete fibers finite. The unique deck transformation
between two lifts preserves the lifted metric, and the map sending an orbit to
its projection is a diffeomorphism for which the quotient metric pulls back to
the given metric upstairs. -/
theorem isRiemannianDeckQuotient_of_compact_cover [CompactSpace N] [PreconnectedSpace N]
    (h : SmoothRiemannianMetric J N) (g : SmoothRiemannianMetric I M)
    (p : N → M) (hlocal : IsLocalDiffeomorph J I ∞ p)
    (hp : IsQuotientCoveringMap p (coveringDeckGroup p))
    (hmetric : localPullMetric g p hlocal = h) : IsRiemannianDeckQuotient h g p := by
  let _ := finite_coveringDeckGroup_of_compactSpace hp.isCoveringMap
  let _ := hp.isCancelSMul
  let _ : ContMDiffConstSMul J ∞ (coveringDeckGroup p) N := ⟨coveringDeckGroup_contMDiff hlocal⟩
  refine ⟨hlocal, hp, inferInstance, ?_, ?_, ?_⟩
  · intro z w
    constructor
    · intro heq
      obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.mp heq.symm
      exact ⟨γ, hγ, fun δ hδ => IsCancelSMul.right_cancel δ γ z (hδ.trans hγ.symm)⟩
    · rintro ⟨γ, hγ, _⟩
      exact (coveringDeckGroup_map γ z).symm.trans (congrArg p hγ)
  · intro γ
    let d := coveringDeckGroupDiffeomorph hlocal γ
    have hcomp : p ∘ (d : N → N) = p := funext (coveringDeckGroup_map γ)
    rw [← hmetric, Diffeomorph.pullbackMetricCross_eq_localPullMetric]
    rw [localPullMetric_comp g p d hlocal d.isLocalDiffeomorph
      (isLocalDiffeomorph_comp hlocal d.isLocalDiffeomorph)]
    congr 1
  · let e := hp.orbitRelQuotientDiffeomorph hlocal
    let q : N → MulAction.orbitRel.Quotient (coveringDeckGroup p) N := Quotient.mk''
    have hq := MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
      (n := ∞) (G := coveringDeckGroup p) (M := N) J
    have hcomp : (e : _ → M) ∘ q = p := funext (hp.orbitRelQuotientDiffeomorph_apply hlocal)
    refine ⟨e, hp.orbitRelQuotientDiffeomorph_apply hlocal, ?_⟩
    rw [Diffeomorph.pullbackMetricCross_eq_localPullMetric, localPullMetric_comp g e q
      e.isLocalDiffeomorph hq (isLocalDiffeomorph_comp e.isLocalDiffeomorph hq)]
    convert hmetric using 1
    congr 1
-- End of isRiemannianDeckQuotient_of_compact_cover

end DifferentialGeometry.Geometry

/-! # The antipodal example of the spherical space form theorem -/

namespace DifferentialGeometry.Geometry

open scoped _root_.Manifold ContDiff

private instance projectiveExampleFinrank :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

/-- The canonical projection to real projective three-space realizes the round antipodal
quotient. Every fiber is one distinct antipodal pair, and every plane downstairs has
sectional curvature one sixth. -/
theorem projectiveThree_antipodal_quotient :
    let π := realProjectiveSpaceQuotientMap (E := EuclideanSpace ℝ (Fin 4))
    (∀ z : Topology.SphereThree, π ⁻¹' {π z} = {z, -z} ∧ z ≠ -z) ∧
      coveringDeckGroup π = realProjectiveSpaceAntipodalGroup (EuclideanSpace ℝ (Fin 4)) ∧
      IsRiemannianDeckQuotient (roundThreeMetricOfRadius (Real.sqrt 6) (by positivity))
        roundProjectiveThreeMetric π ∧
      ∀ (x : RealProjectiveThreeSpace) (v w : TangentSpace (𝓡 3) x),
        LinearIndependent ℝ ![v, w] →
          Riemannian.sectionalCurvature roundProjectiveThreeMetric x v w = 1 / 6 := by
  let π := realProjectiveSpaceQuotientMap (E := EuclideanSpace ℝ (Fin 4))
  have hquot : IsQuotientCoveringMap π (coveringDeckGroup π) := by
    dsimp only [π]
    rw [projectiveThree_deckGroup]
    exact realProjectiveSpaceQuotientMap_isQuotientCoveringMap
  exact ⟨projectiveThree_fiber, projectiveThree_deckGroup,
    isRiemannianDeckQuotient_of_compact_cover _ _ π
      realProjectiveSpaceQuotientMap_isLocalDiffeomorph hquot projectiveThree_pullback_roundMetric,
    projectiveThree_sectional_one_sixth⟩
-- End of projectiveThree_antipodal_quotient

end DifferentialGeometry.Geometry
