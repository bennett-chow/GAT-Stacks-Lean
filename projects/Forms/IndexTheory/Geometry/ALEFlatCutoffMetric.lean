import IndexTheory.Geometry.ALEFlatCutoff
import IndexTheory.Integration.OrthogonalEndCurvatureEnergy
import IndexTheory.Geometry.MetricRescale
import DifferentialGeometry.Geometry.Metric.Quotient
import DifferentialGeometry.Geometry.Metric.Construction.BumpExtension

/-!
# The flat cutoff metric on an ALE manifold

Under the finite-end ALE hypotheses of the Chern–Gauss–Bonnet theorem: the lifted end metric and
its flat cutoff are invariant under the deck group, so the cutoff descends to each end; the
descended cutoffs are glued with `g` into a smooth Riemannian metric `g_R` on `M` that equals
`g` off the far parts `{r ≥ R}` (in particular on the core) and is exactly the quotient Euclidean
metric on `{r ≥ 2R}`. The signature density is local in the metric, and
`∫_M L₁(g_R) dV_{g_R} → ∫_M L₁(g) dV_g` as `R → ∞`.
-/
noncomputable section
open Set Filter Manifold DifferentialGeometry Metric
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)

private local instance : NormedAddCommGroup (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-! ### Linear isometries of the Euclidean exterior -/

section ExtIsometry

variable (R₀ : ℝ)

local notation "Ext" => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi R₀))
  (isOpen_Ioi.preimage continuous_norm))

/-- A linear isometry of `ℝ⁴` restricts to a diffeomorphism of the exterior `‖x‖ > R₀`. -/
def extIsometry (A : E4 ≃ₗᵢ[ℝ] E4) : Ext ≃ₘ⟮𝓡 4, 𝓡 4⟯ Ext where
  toFun x := ⟨A x, by change R₀ < ‖A (x : E4)‖; rw [A.norm_map]; exact x.property⟩
  invFun x := ⟨A.symm x, by
    change R₀ < ‖A.symm (x : E4)‖; rw [A.symm.norm_map]; exact x.property⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp
  contMDiff_toFun := (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff Ext _).mp
    (A.contDiff.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff Ext _).mp
    (A.symm.contDiff.contMDiff.comp contMDiff_subtype_val)

@[simp] theorem extIsometry_apply (A : E4 ≃ₗᵢ[ℝ] E4) (x : Ext) :
    ((extIsometry R₀ A x : Ext) : E4) = A x := rfl

theorem mfderiv_extIsometry (A : E4 ≃ₗᵢ[ℝ] E4) (x : Ext) (v : E4) :
    mfderiv (𝓡 4) (𝓡 4) (extIsometry R₀ A) x v = A v := by
  have h : mfderiv (𝓡 4) (𝓡 4) (extIsometry R₀ A) x =
      ((A.toContinuousLinearEquiv : E4 ≃L[ℝ] E4) : E4 →L[ℝ] E4) := by
    erw [← DifferentialGeometry.mfderiv_subtypeVal_comp]
    change mfderiv (𝓡 4) (𝓡 4) (fun y : Ext => A (y : E4)) x = _
    erw [DifferentialGeometry.mfderiv_restrict_open, mfderiv_eq_fderiv]
    exact (A.toContinuousLinearEquiv : E4 ≃L[ℝ] E4).toContinuousLinearMap.fderiv
  rw [h]
  rfl

end ExtIsometry

/-! ### Invariance of the lifted end metric and of its flat cutoff -/

section EndDescent

variable {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : sphere (0 : E4) 1, ρ a (x : E4) = x → a = 1)
  (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
  {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]

local notation "Ext" => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi R₀))
  (isOpen_Ioi.preimage continuous_norm))

private theorem dir_isometry (A : E4 ≃ₗᵢ[ℝ] E4) (x : E4) :
    A (‖x‖⁻¹ • x) = ‖A x‖⁻¹ • A x := by
  rw [A.norm_map, map_smul]

/-- The quotient end coordinates are invariant under the group action. -/
theorem orthogonalExteriorCoordinates_isometry (a : Γ) (x : Ext) :
    orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ (extIsometry R₀ (ρ a) x) =
      orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ x := by
  apply Prod.ext
  · change orthogonalSphereProjection ρ hdet hfree _ = orthogonalSphereProjection ρ hdet hfree _
    rw [orthogonalSphereProjection_eq_iff]
    refine ⟨a, ?_⟩
    simp only [one_smul, extIsometry_apply]
    exact dir_isometry (ρ a) (x : E4)
  · simp only [orthogonalExteriorCoordinates_radius]
    change ‖(ρ a) (x : E4)‖ - R₀ = ‖(x : E4)‖ - R₀
    rw [LinearIsometryEquiv.norm_map]

variable (p : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4)
    ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × ℝ) M ∞)
  (hsource : p.source = univ ×ˢ Ioi (0 : ℝ))

local notation "End" => (TopologicalSpace.Opens.mk p.target p.open_target)

theorem orthogonalExteriorEndCover_comp_isometry (a : Γ) :
    orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource ∘ (extIsometry R₀ (ρ a)) =
      orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource := by
  funext x
  apply Subtype.ext
  change p (orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ (extIsometry R₀ (ρ a) x)) =
    p (orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ x)
  rw [orthogonalExteriorCoordinates_isometry]

include hR₀ hsource in
private theorem coords_mem_source (x : Ext) :
    orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ x ∈ p.source := by
  rw [hsource]
  exact ⟨mem_univ _, by change 0 < ‖x.val‖ - R₀; exact sub_pos.mpr x.property⟩

/-- **Fibres are orbits.** Two lifts of the same end point differ by a group element. -/
theorem exists_isometry_of_endCover_eq {x y : Ext}
    (h : orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource x =
      orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource y) :
    ∃ a : Γ, extIsometry R₀ (ρ a) y = x := by
  have hc : orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ x =
      orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ y := by
    have hm := congrArg Subtype.val h
    change p (orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ x) =
      p (orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ y) at hm
    exact p.injOn (coords_mem_source ρ hdet hfree R₀ hR₀ p hsource x)
      (coords_mem_source ρ hdet hfree R₀ hR₀ p hsource y) hm
  have hn : ‖(x : E4)‖ = ‖(y : E4)‖ := by
    have := congrArg Prod.snd hc
    simp only [orthogonalExteriorCoordinates_radius] at this
    linarith
  have hd := congrArg Prod.fst hc
  change orthogonalSphereProjection ρ hdet hfree _ = orthogonalSphereProjection ρ hdet hfree _
    at hd
  obtain ⟨a, ha⟩ := (orthogonalSphereProjection_eq_iff ρ hdet hfree _ _).mp hd
  simp only [one_smul] at ha
  refine ⟨a, Subtype.ext ?_⟩
  simp only [extIsometry_apply]
  have hx0 : 0 < ‖(x : E4)‖ := hR₀.trans_lt x.property
  rw [dir_isometry, LinearIsometryEquiv.norm_map, ← hn] at ha
  have := congrArg (fun z : E4 => ‖(x : E4)‖ • z) ha
  simp only [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul] at this
  exact this

theorem orthogonalExteriorEndCover_surjective :
    Function.Surjective (orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource) := by
  intro y
  have h := orthogonalExteriorEndCover_encard_fiber ρ hdet hfree R₀ hR₀ p hsource y
  have hn : {x : Ext | orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource x = y}.Nonempty :=
    Set.encard_pos.mp (by rw [h]; exact_mod_cast (Nat.card_pos (α := Γ)))
  exact hn

variable [IsManifold (𝓡 4) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 4) M)

/-- The lifted end metric is invariant under the deck group. -/
theorem pullbackMetric_orthogonalExteriorMetric_isometry (a : Γ) :
    Diffeomorph.pullbackMetric (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p
      (by rw [hsource])) (extIsometry R₀ (ρ a)) =
      orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p (by rw [hsource]) := by
  rw [orthogonalExteriorMetric_eq_localPullMetric_end ρ hdet hfree R₀ hR₀ g p hsource]
  exact pullbackMetric_localPullMetric_of_comp_eq _ _ _ _
    (orthogonalExteriorEndCover_comp_isometry ρ hdet hfree R₀ hR₀ p hsource a)

/-- The flat cutoff of the lifted end metric is invariant under the deck group. -/
theorem pullbackMetric_flatCutoff_isometry (R : ℝ) (a : Γ) :
    Diffeomorph.pullbackMetric (flatCutoffMetric Ext (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀
      g p (by rw [hsource])) R) (extIsometry R₀ (ρ a)) =
      flatCutoffMetric Ext (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p
        (by rw [hsource])) R := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hinv := pullbackMetric_orthogonalExteriorMetric_isometry ρ hdet hfree R₀ hR₀ p hsource g a
  rw [Diffeomorph.pullbackMetric_inner]
  erw [mfderiv_extIsometry, mfderiv_extIsometry]
  refine flatCutoffMetric_inner_isometry Ext _ R (ρ a) x (extIsometry R₀ (ρ a) x) rfl
    (fun v w => ?_) v w
  have h := Diffeomorph.pullbackMetric_inner (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p
    (by rw [hsource])) (extIsometry R₀ (ρ a)) x v w
  rw [hinv] at h
  erw [mfderiv_extIsometry, mfderiv_extIsometry] at h
  exact h.symm

end EndDescent


/-! ### Descent of the flat cutoff to the actual end -/

section EndCutoffDescent

variable {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : sphere (0 : E4) 1, ρ a (x : E4) = x → a = 1)
  (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
  {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  (p : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4)
    ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × ℝ) M ∞)
  (hsource : p.source = univ ×ˢ Ioi (0 : ℝ))
  (g : SmoothRiemannianMetric (𝓡 4) M)

local notation "Ext" => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi R₀))
  (isOpen_Ioi.preimage continuous_norm))
local notation "End" => (TopologicalSpace.Opens.mk p.target p.open_target)

/-- The flat cutoff of the lifted end metric is compatible along the fibres of the quotient
end covering (the fibres are orbits and the cutoff is deck-invariant). -/
theorem flatCutoff_metricFiberCompatible (R : ℝ) :
    metricFiberCompatible (flatCutoffMetric Ext (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p
      (by rw [hsource])) R) (orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource)
      (orthogonalExteriorEndCover_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ p hsource) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := exists_isometry_of_endCover_eq ρ hdet hfree R₀ hR₀ p hsource hxy
  exact localPushInner_eq_of_fiber_preserving_isometry _ _ _ (extIsometry R₀ (ρ a))
    (orthogonalExteriorEndCover_comp_isometry ρ hdet hfree R₀ hR₀ p hsource a)
    (pullbackMetric_flatCutoff_isometry ρ hdet hfree R₀ hR₀ p hsource g R a) y

/-- **The flat cutoff metric on the actual end** `p.target ⊆ M`: the unique metric whose
pullback by the quotient covering is the flat cutoff of the lifted end metric. -/
def endFlatCutoffMetric (R : ℝ) : SmoothRiemannianMetric (𝓡 4) End :=
  descendedMetric (flatCutoffMetric Ext (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p
      (by rw [hsource])) R) (orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource)
    (orthogonalExteriorEndCover_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ p hsource)
    (orthogonalExteriorEndCover_surjective ρ hdet hfree R₀ hR₀ p hsource)
    (flatCutoff_metricFiberCompatible ρ hdet hfree R₀ hR₀ p hsource g R)

theorem localPullMetric_endFlatCutoffMetric (R : ℝ) :
    localPullMetric (endFlatCutoffMetric ρ hdet hfree R₀ hR₀ p hsource g R)
        (orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource)
        (orthogonalExteriorEndCover_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ p hsource) =
      flatCutoffMetric Ext (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p
        (by rw [hsource])) R :=
  localPullMetric_descendedMetric _ _ _ _ _

omit [T2Space M] in
private theorem inner_eq_of_pull_eq {h₁ h₂ : SmoothRiemannianMetric (𝓡 4) End} (x : Ext)
    (hx : ∀ v w : E4,
      (localPullMetric h₁ (orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource)
        (orthogonalExteriorEndCover_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ p hsource)).inner x v w =
      (localPullMetric h₂ (orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource)
        (orthogonalExteriorEndCover_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ p hsource)).inner x v w)
    (v w : E4) :
    h₁.inner (orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource x) v w =
      h₂.inner (orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource x) v w := by
  have hq := orthogonalExteriorEndCover_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ p hsource
  set D := hq.mfderivToContinuousLinearEquiv infty_ne_zero x
  have hD : ∀ u : E4, mfderiv (𝓡 4) (𝓡 4) (orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource)
      x (D.symm u) = u := fun u => by
    rw [← hq.mfderivToContinuousLinearEquiv_coe infty_ne_zero x]
    exact D.apply_symm_apply u
  have h := hx (D.symm v) (D.symm w)
  rw [localPullMetric_inner, localPullMetric_inner, hD, hD] at h
  exact h

/-- The end cutoff equals `g` where the end radius is at most `R`. -/
theorem endFlatCutoffMetric_inner_of_radius_le {R : ℝ} (hR : 0 < R) (y : End)
    (hy : (p.symm y.val).2 + R₀ ≤ R) (v w : E4) :
    (endFlatCutoffMetric ρ hdet hfree R₀ hR₀ p hsource g R).inner y v w = g.inner y.val v w := by
  obtain ⟨x, rfl⟩ := orthogonalExteriorEndCover_surjective ρ hdet hfree R₀ hR₀ p hsource y
  rw [orthogonalExteriorEndCover_radius] at hy
  have h := inner_eq_of_pull_eq ρ hdet hfree R₀ hR₀ p hsource
    (h₁ := endFlatCutoffMetric ρ hdet hfree R₀ hR₀ p hsource g R)
    (h₂ := g.restrictOpen End) x (fun v w => by
      rw [localPullMetric_endFlatCutoffMetric,
        ← orthogonalExteriorMetric_eq_localPullMetric_end ρ hdet hfree R₀ hR₀ g p hsource]
      exact flatCutoffMetric_inner_of_le Ext _ hR x hy v w) v w
  exact h

/-- **Exactly flat beyond `2R`.** Where the lift has radius `≥ 2R`, the end cutoff pulls back to
the Euclidean metric: it is the quotient Euclidean metric there. -/
theorem endFlatCutoffMetric_pull_of_radius_ge {R : ℝ} (hR : 0 < R) (x : Ext)
    (hx : 2 * R ≤ ‖(x : E4)‖) (v w : E4) :
    (endFlatCutoffMetric ρ hdet hfree R₀ hR₀ p hsource g R).inner
        (orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource x)
        (mfderiv (𝓡 4) (𝓡 4) (orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource) x v)
        (mfderiv (𝓡 4) (𝓡 4) (orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource) x w) =
      inner ℝ v w := by
  have h := localPullMetric_inner (endFlatCutoffMetric ρ hdet hfree R₀ hR₀ p hsource g R)
    (orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource)
    (orthogonalExteriorEndCover_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ p hsource) x v w
  rw [localPullMetric_endFlatCutoffMetric] at h
  rw [← h]
  exact flatCutoffMetric_inner_of_ge Ext _ hR x hx v w

end EndCutoffDescent


/-! ### Gluing finitely many disjoint local metrics into a global one -/

section FiniteGlue

open Bundle Classical

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {J : Type*} [Finite J]

/-- The glued bilinear form: `h j` on `W j`, `g` elsewhere. -/
private def finiteGlueInner (g : SmoothRiemannianMetric I N) (W : J → TopologicalSpace.Opens N)
    (h : ∀ j, SmoothRiemannianMetric I (W j)) (x : N) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  if hx : ∃ j, x ∈ W j then (h hx.choose).inner ⟨x, hx.choose_spec⟩ else g.inner x

omit [FiniteDimensional ℝ E'] [T2Space N] [Finite J] in
private theorem finiteGlueInner_of_mem (g : SmoothRiemannianMetric I N)
    (W : J → TopologicalSpace.Opens N) (hW : Pairwise fun i j => Disjoint (W i : Set N) (W j))
    (h : ∀ j, SmoothRiemannianMetric I (W j)) (j : J) (x : N) (hx : x ∈ W j) :
    finiteGlueInner g W h x = (h j).inner ⟨x, hx⟩ := by
  have hex : ∃ k, x ∈ W k := ⟨j, hx⟩
  have hj : hex.choose = j := by
    by_contra hne
    exact Set.disjoint_left.mp (hW hne) hex.choose_spec hx
  have key : ∀ (c : J) (hc : x ∈ W c), c = j → (h c).inner ⟨x, hc⟩ = (h j).inner ⟨x, hx⟩ := by
    rintro c hc rfl; rfl
  unfold finiteGlueInner
  simp only [hex, ↓reduceDIte]
  exact key _ _ hj

omit [FiniteDimensional ℝ E'] [T2Space N] [Finite J] in
private theorem finiteGlueInner_of_not_mem (g : SmoothRiemannianMetric I N)
    (W : J → TopologicalSpace.Opens N) (h : ∀ j, SmoothRiemannianMetric I (W j)) (x : N)
    (hx : ∀ j, x ∉ W j) : finiteGlueInner g W h x = g.inner x := by
  have hex : ¬∃ j, x ∈ W j := fun ⟨j, hj⟩ => hx j hj
  unfold finiteGlueInner
  simp only [hex, ↓reduceDIte]

omit [FiniteDimensional ℝ E'] [T2Space N] [Finite J] in
private theorem finiteGlueInner_eq_of_not_mem_closed (g : SmoothRiemannianMetric I N)
    (W : J → TopologicalSpace.Opens N) (hW : Pairwise fun i j => Disjoint (W i : Set N) (W j))
    (h : ∀ j, SmoothRiemannianMetric I (W j)) (C : J → Set N)
    (hagree : ∀ j (x : W j), (x : N) ∉ C j → ∀ v w, (h j).inner x v w = g.inner x v w) (x : N)
    (hx : ∀ j, x ∉ C j) : finiteGlueInner g W h x = g.inner x := by
  by_cases hex : ∃ j, x ∈ W j
  · obtain ⟨j, hj⟩ := hex
    rw [finiteGlueInner_of_mem g W hW h j x hj]
    ext v w
    exact hagree j ⟨x, hj⟩ (hx j) v w
  · simp only [not_exists] at hex
    exact finiteGlueInner_of_not_mem g W h x hex

private theorem finiteGlueInner_coeff (g : SmoothRiemannianMetric I N)
    (W : J → TopologicalSpace.Opens N) (hW : Pairwise fun i j => Disjoint (W i : Set N) (W j))
    (h : ∀ j, SmoothRiemannianMetric I (W j)) (C : J → Set N) (hC : ∀ j, IsClosed (C j))
    (hCW : ∀ j, C j ⊆ W j)
    (hagree : ∀ j (x : W j), (x : N) ∉ C j → ∀ v w, (h j).inner x v w = g.inner x v w)
    (x₀ : N) (i k : Fin (Module.finrank ℝ E')) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x => finiteGlueInner g W h x (Geometry.frameVec (I := I) x₀ i x)
        (Geometry.frameVec (I := I) x₀ k x))
      (trivializationAt E' (TangentSpace I) x₀).baseSet := by
  intro y hy
  apply ContMDiffAt.contMDiffWithinAt
  by_cases hex : ∃ j, y ∈ W j
  · obtain ⟨j, hj⟩ := hex
    refine (contMDiffAt_subtype_iff (U := W j) (x := ⟨y, hj⟩)).mp ?_
    have hfun : (fun z : W j => finiteGlueInner g W h (z : N)
        (Geometry.frameVec (I := I) x₀ i (z : N)) (Geometry.frameVec (I := I) x₀ k (z : N))) =
        fun z : W j => (h j).inner z (Geometry.frameVec (I := I) x₀ i (z : N))
          (Geometry.frameVec (I := I) x₀ k (z : N)) := by
      funext z
      rw [finiteGlueInner_of_mem g W hW h j z z.property]
      rfl
    rw [hfun]
    exact CovariantDerivative.metric_inner_contMDiffAt (h j)
      (Geometry.frameVec_sub_cmdiffAt (I := I) (W j) x₀ i hy hj)
      (Geometry.frameVec_sub_cmdiffAt (I := I) (W j) x₀ k hy hj) (le_refl _)
  · simp only [not_exists] at hex
    let O : TopologicalSpace.Opens N := ⟨(⋃ j, C j)ᶜ, (isClosed_iUnion_of_finite hC).isOpen_compl⟩
    have hyO : y ∈ O := by
      simp only [O, TopologicalSpace.Opens.mem_mk, mem_compl_iff, mem_iUnion, not_exists]
      exact fun j hyC => hex j (hCW j hyC)
    refine (contMDiffAt_subtype_iff (U := O) (x := ⟨y, hyO⟩)).mp ?_
    have hfun : (fun z : O => finiteGlueInner g W h (z : N)
        (Geometry.frameVec (I := I) x₀ i (z : N)) (Geometry.frameVec (I := I) x₀ k (z : N))) =
        fun z : O => (g.restrictOpen O).inner z (Geometry.frameVec (I := I) x₀ i (z : N))
          (Geometry.frameVec (I := I) x₀ k (z : N)) := by
      funext z
      have hz : ∀ j, (z : N) ∉ C j := by
        have := z.property
        simp only [O, TopologicalSpace.Opens.mem_mk, mem_compl_iff, mem_iUnion,
          not_exists] at this
        exact this
      rw [finiteGlueInner_eq_of_not_mem_closed g W hW h C hagree z hz]
      rfl
    rw [hfun]
    exact CovariantDerivative.metric_inner_contMDiffAt (g.restrictOpen O)
      (Geometry.frameVec_sub_cmdiffAt (I := I) O x₀ i hy hyO)
      (Geometry.frameVec_sub_cmdiffAt (I := I) O x₀ k hy hyO) (le_refl _)

omit [FiniteDimensional ℝ E'] [T2Space N] [Finite J] in
private theorem finiteGlueInner_symm (g : SmoothRiemannianMetric I N)
    (W : J → TopologicalSpace.Opens N) (h : ∀ j, SmoothRiemannianMetric I (W j))
    (x : N) (v w : TangentSpace I x) :
    finiteGlueInner g W h x v w = finiteGlueInner g W h x w v := by
  unfold finiteGlueInner
  by_cases hx : ∃ j, x ∈ W j
  · simp only [hx, ↓reduceDIte]; exact (h _).symm _ v w
  · simp only [hx, ↓reduceDIte]; exact g.symm x v w

omit [FiniteDimensional ℝ E'] [T2Space N] [Finite J] in
private theorem finiteGlueInner_pos (g : SmoothRiemannianMetric I N)
    (W : J → TopologicalSpace.Opens N) (h : ∀ j, SmoothRiemannianMetric I (W j))
    (x : N) (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < finiteGlueInner g W h x v v := by
  unfold finiteGlueInner
  by_cases hx : ∃ j, x ∈ W j
  · simp only [hx, ↓reduceDIte]; exact (h _).pos _ v hv
  · simp only [hx, ↓reduceDIte]; exact g.pos x v hv

/-- **Gluing finitely many pairwise disjoint local metrics.** Given a global metric `g`, pairwise
disjoint opens `W j` with metrics `h j`, and closed sets `C j ⊆ W j` outside of which `h j = g`,
there is a global smooth metric equal to `h j` on each `W j` and to `g` off `⋃ C j`. -/
theorem exists_finiteGlueMetric (g : SmoothRiemannianMetric I N)
    (W : J → TopologicalSpace.Opens N) (hW : Pairwise fun i j => Disjoint (W i : Set N) (W j))
    (h : ∀ j, SmoothRiemannianMetric I (W j)) (C : J → Set N) (hC : ∀ j, IsClosed (C j))
    (hCW : ∀ j, C j ⊆ W j)
    (hagree : ∀ j (x : W j), (x : N) ∉ C j → ∀ v w, (h j).inner x v w = g.inner x v w) :
    ∃ G : SmoothRiemannianMetric I N,
      (∀ j (x : W j), G.inner x = (h j).inner x) ∧ (∀ x : N, (∀ j, x ∉ C j) → G.inner x = g.inner x) := by
  obtain ⟨G, hG⟩ := Geometry.smoothMetric_of_localCoeff (I := I) (finiteGlueInner g W h)
    (finiteGlueInner_symm g W h) (finiteGlueInner_pos g W h)
    (finiteGlueInner_coeff g W hW h C hC hCW hagree)
  have hG' : ∀ x, G.inner x = finiteGlueInner g W h x := fun x => by
    ext v w; exact hG x v w
  refine ⟨G, fun j x => ?_, fun x hx => ?_⟩
  · rw [hG', finiteGlueInner_of_mem g W hW h j x x.property]
  · rw [hG', finiteGlueInner_eq_of_not_mem_closed g W hW h C hagree x hx]

end FiniteGlue


/-! ### The glued flat cutoff on an ALE manifold with finitely many ends -/

section ALEGlue

variable {J : Type} {Γ : J → Type} [∀ j, Group (Γ j)] [∀ j, Finite (Γ j)]
  (ρ : ∀ j, Γ j →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ j a, LinearMap.det (ρ j a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ j (a : Γ j) (x : sphere (0 : E4) 1), ρ j a (x : E4) = x → a = 1)
  (R₀ : J → ℝ) (hR₀ : ∀ j, 0 ≤ R₀ j)
  {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
  {K : Set M}
  (e : ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) × Ici (0 : ℝ))
    ≃ₜ ↥((interior K)ᶜ))
  (p : ∀ j, PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4)
    ((orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ) M ∞)
  (hsource : ∀ j, (p j).source = univ ×ˢ Ioi (0 : ℝ))
  (hp : ∀ j z t (ht : 0 < t), p j (z, t) = (e (⟨j, z⟩, ⟨t, ht.le⟩) : M))

/-- The actual open end `p j (S³/Γ_j × (0, ∞)) ⊆ M`. -/
def aleEnd (j : J) : TopologicalSpace.Opens M := ⟨(p j).target, (p j).open_target⟩

/-- The far part `{r ≥ R}` of the end `j`, closed in `M`. -/
def aleEndFar (R : ℝ) (j : J) : Set M :=
  Subtype.val '' (e '' {w | w.1 ∈ range (Sigma.mk j) ∧ R - R₀ j ≤ (w.2 : ℝ)})

omit [ChartedSpace E4 M] in
theorem isClosed_aleEndFar (R : ℝ) (j : J) : IsClosed (aleEndFar ρ hdet hfree R₀ e R j) := by
  have hcl : IsClosed {w : ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j)
      (hfree j)).Carrier) × Ici (0 : ℝ)) | w.1 ∈ range (Sigma.mk j) ∧ R - R₀ j ≤ (w.2 : ℝ)} := by
    refine IsClosed.inter ?_ (isClosed_le continuous_const
      (continuous_subtype_val.comp continuous_snd))
    exact isClopen_range_sigmaMk.isClosed.preimage continuous_fst
  exact (isOpen_interior.isClosed_compl.isClosedMap_subtype_val _
    (e.isClosedMap _ hcl))

include hp hsource in
private theorem mem_aleEnd_of_e (j : J) (z) (t : ℝ) (ht : 0 < t) :
    (e (⟨j, z⟩, ⟨t, ht.le⟩) : M) ∈ aleEnd ρ hdet hfree p j := by
  rw [← hp j z t ht]
  exact (p j).map_source (by rw [hsource]; exact ⟨mem_univ _, ht⟩)

include hp hsource in
theorem aleEndFar_subset (R : ℝ) (hR : ∀ j, R₀ j < R) (j : J) :
    aleEndFar ρ hdet hfree R₀ e R j ⊆ aleEnd ρ hdet hfree p j := by
  rintro _ ⟨_, ⟨⟨w1, t⟩, ⟨⟨z, rfl⟩, ht⟩, rfl⟩, rfl⟩
  have ht0 : 0 < (t : ℝ) := lt_of_lt_of_le (sub_pos.mpr (hR j)) ht
  exact mem_aleEnd_of_e ρ hdet hfree e p hsource hp j z t ht0

include hp hsource in
theorem aleEnd_pairwise_disjoint :
    Pairwise fun i j => Disjoint (aleEnd ρ hdet hfree p i : Set M) (aleEnd ρ hdet hfree p j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro y hyi hyj
  have hsi : (p i).symm y ∈ univ ×ˢ Ioi (0 : ℝ) := hsource i ▸ (p i).map_target hyi
  have hsj : (p j).symm y ∈ univ ×ˢ Ioi (0 : ℝ) := hsource j ▸ (p j).map_target hyj
  have hi := hp i ((p i).symm y).1 ((p i).symm y).2 hsi.2
  have hj := hp j ((p j).symm y).1 ((p j).symm y).2 hsj.2
  have hi' := hi.symm.trans ((p i).right_inv hyi)
  have hj' := hj.symm.trans ((p j).right_inv hyj)
  have := e.injective (Subtype.ext (hi'.trans hj'.symm))
  exact hij (congrArg (fun w => w.1.1) this)

include hp hsource in
private theorem radius_lt_of_not_mem_far (R : ℝ) (j : J) (y : aleEnd ρ hdet hfree p j)
    (hy : (y : M) ∉ aleEndFar ρ hdet hfree R₀ e R j) :
    ((p j).symm (y : M)).2 + R₀ j < R := by
  have hs : (p j).symm y ∈ univ ×ˢ Ioi (0 : ℝ) := hsource j ▸ (p j).map_target y.property
  by_contra hge
  apply hy
  have hy' := (hp j ((p j).symm y).1 ((p j).symm y).2 hs.2).symm.trans
    ((p j).right_inv y.property)
  exact ⟨_, ⟨_, ⟨⟨_, rfl⟩, by simp only; linarith⟩, rfl⟩, hy'⟩

variable [Fintype J] [IsManifold (𝓡 4) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 4) M)

omit [Fintype J] in
include hp in
/-- The glued metric's defining data: agreement of each end cutoff with `g` near the core. -/
private theorem endCutoff_agree (R : ℝ) (hR : ∀ j, R₀ j < R) (j : J)
    (y : aleEnd ρ hdet hfree p j) (hy : (y : M) ∉ aleEndFar ρ hdet hfree R₀ e R j) (v w : E4) :
    (endFlatCutoffMetric (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) (hsource j) g R).inner y v w =
      g.inner (y : M) v w := by
  exact endFlatCutoffMetric_inner_of_radius_le (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j)
    (hsource j) g (lt_of_le_of_lt (hR₀ j) (hR j)) y
    (radius_lt_of_not_mem_far ρ hdet hfree R₀ e p hsource hp R j y hy).le v w

include hp in
/-- **The flat-cutoff metric on the ALE manifold.** For `R > R₀ j` (all ends), `g_R` is an actual
smooth metric on `M`: on each end it is the descended flat cutoff of the lifted end metric, and
it equals `g` away from the far parts `{r ≥ R}` of the ends. -/
theorem exists_aleFlatCutoffMetric (R : ℝ) (hR : ∀ j, R₀ j < R) :
    ∃ G : SmoothRiemannianMetric (𝓡 4) M,
      (∀ j (y : aleEnd ρ hdet hfree p j), G.inner y =
        (endFlatCutoffMetric (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) (hsource j) g R).inner y) ∧
      (∀ x : M, (∀ j, x ∉ aleEndFar ρ hdet hfree R₀ e R j) → G.inner x = g.inner x) :=
  exists_finiteGlueMetric g (aleEnd ρ hdet hfree p)
    (aleEnd_pairwise_disjoint ρ hdet hfree e p hsource hp)
    (fun j => endFlatCutoffMetric (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) (hsource j) g R)
    (aleEndFar ρ hdet hfree R₀ e R) (isClosed_aleEndFar ρ hdet hfree R₀ e R)
    (aleEndFar_subset ρ hdet hfree R₀ e p hsource hp R hR)
    (endCutoff_agree ρ hdet hfree R₀ hR₀ e p hsource hp g R hR)

end ALEGlue


/-! ### Locality of curvature and of the signature density (local copy of DG `MetricLocality`) -/

section Locality

open TopologicalSpace

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem rm04StdLocal
    (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      g₁.inner y v w = g₂.inner y v w)
    (X Y Z W : TangentSpace I x) :
    metricRm04StandardAt g₁ x X Y Z W = metricRm04StandardAt g₂ x X Y Z W := by
  obtain ⟨s, hsg, hs, hxs⟩ := mem_nhds_iff.mp hmetric
  let U : Opens M :=
    ⟨s ∩ (chartAt H x).source, hs.inter (chartAt H x).open_source⟩
  let xu : U := ⟨x, hxs, mem_chart_source H x⟩
  let _ : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : SecondCountableTopology H := I.secondCountableTopology
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let e : U ≃ₜ ((chartAt H x) '' (U : Set M)) :=
    (chartAt H x).homeomorphOfImageSubsetSource (fun _ hy => hy.2) rfl
  let _ : SecondCountableTopology U := e.secondCountableTopology
  let _ : SigmaCompactSpace U := inferInstance
  let toU (v : TangentSpace I x) : TangentSpace I xu :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) xu).symm
      (tangentSpaceModelContinuousLinearEquiv (I := I) x v)
  have htoU (v : TangentSpace I x) :
      mfderiv I I (Subtype.val : U → M) xu (toU v) = v := by
    rw [mfderiv_subtype_val_apply]
    apply (tangentSpaceModelContinuousLinearEquiv (I := I) x).injective
    change (tangentSpaceModelContinuousLinearEquiv (I := I) x)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) xu).symm
          (tangentSpaceModelContinuousLinearEquiv (I := I) x v)) =
      tangentSpaceModelContinuousLinearEquiv (I := I) x v
    rw [tangentSpaceModelContinuousLinearEquiv_symm_apply]
    exact tangentSpaceModelContinuousLinearEquiv_apply (I := I) x v
  have hrestrict : g₁.restrictOpen U = g₂.restrictOpen U := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    exact hsg y.property.1 v w
  have h₁ := metricRm04StandardAt_restrictOpen g₁ U xu (toU X) (toU Y) (toU Z) (toU W)
  have h₂ := metricRm04StandardAt_restrictOpen g₂ U xu (toU X) (toU Y) (toU Z) (toU W)
  rw [htoU, htoU, htoU, htoU] at h₁ h₂
  exact h₁.symm.trans ((congrArg
    (fun g => metricRm04StandardAt g xu (toU X) (toU Y) (toU Z) (toU W))
      hrestrict).trans h₂)

private theorem rm04AtLocal
    (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      g₁.inner y v w = g₂.inner y v w) :
    metricRm04At g₁ x = metricRm04At g₂ x := by
  ext v
  have hv : vec4 (v 0) (v 1) (v 2) (v 3) = v := by
    ext i
    fin_cases i <;> rfl
  simpa only [metricRm04StandardAt_apply, hv] using
    rm04StdLocal g₁ g₂ x hmetric
      (v 0) (v 1) (v 2) (v 3)


end Locality

section SignatureLocality

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M]

/-- **Locality of the signature density.** Two metrics agreeing near `x` have the same `L₁` at `x`. -/
theorem metricSignatureDensity4_eq_of_eventuallyEq (g₁ g₂ : SmoothRiemannianMetric (𝓡 4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (h : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace (𝓡 4) y, g₁.inner y v w = g₂.inner y v w) :
    metricSignatureDensity4 g₁ o x = metricSignatureDensity4 g₂ o x := by
  obtain ⟨b, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g₂ o x (by decide)
  have hON₁ : ∀ i j, g₁.inner x (b i) (b j) = if i = j then 1 else 0 := fun i j => by
    rw [h.self_of_nhds]; exact hON i j
  rw [metricSignatureDensity4_eq_weyl_norm g₁ o x b hON₁ hpos,
    metricSignatureDensity4_eq_weyl_norm g₂ o x b hON hpos]
  have hc : MetricCurvature4.coefficients g₁ x b = MetricCurvature4.coefficients g₂ x b := by
    have hf : MetricCurvature4.frameTensor g₁ x b = MetricCurvature4.frameTensor g₂ x b := by
      funext i j k l
      unfold MetricCurvature4.frameTensor
      rw [rm04AtLocal g₁ g₂ x h]
    unfold MetricCurvature4.coefficients
    rw [hf]
  rw [hc]

end SignatureLocality


/-! ### The named ALE flat-cutoff metric -/

section ALEMetric

variable {J : Type} [Fintype J] {Γ : J → Type} [∀ j, Group (Γ j)] [∀ j, Finite (Γ j)]
  (ρ : ∀ j, Γ j →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ j a, LinearMap.det (ρ j a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ j (a : Γ j) (x : sphere (0 : E4) 1), ρ j a (x : E4) = x → a = 1)
  (R₀ : J → ℝ) (hR₀ : ∀ j, 0 ≤ R₀ j)
  {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {K : Set M}
  (e : ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) × Ici (0 : ℝ))
    ≃ₜ ↥((interior K)ᶜ))
  (p : ∀ j, PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4)
    ((orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ) M ∞)
  (hsource : ∀ j, (p j).source = univ ×ˢ Ioi (0 : ℝ))
  (hp : ∀ j z t (ht : 0 < t), p j (z, t) = (e (⟨j, z⟩, ⟨t, ht.le⟩) : M))
  (g : SmoothRiemannianMetric (𝓡 4) M)

open Classical in
/-- **The flat-cutoff metric `g_R` on the ALE manifold** (`g` itself when `R ≤ R₀ j` for some
end, where the construction is not used). -/
def aleFlatCutoffMetric (R : ℝ) : SmoothRiemannianMetric (𝓡 4) M :=
  if hR : ∀ j, R₀ j < R then
    (exists_aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R hR).choose
  else g

theorem aleFlatCutoffMetric_inner_end {R : ℝ} (hR : ∀ j, R₀ j < R) (j : J)
    (y : aleEnd ρ hdet hfree p j) :
    (aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R).inner y =
      (endFlatCutoffMetric (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) (hsource j) g R).inner y := by
  unfold aleFlatCutoffMetric
  simp only [hR, implies_true, ↓reduceDIte]
  exact (exists_aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R hR).choose_spec.1 j y

theorem aleFlatCutoffMetric_inner_of_not_mem {R : ℝ} (hR : ∀ j, R₀ j < R) (x : M)
    (hx : ∀ j, x ∉ aleEndFar ρ hdet hfree R₀ e R j) :
    (aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R).inner x = g.inner x := by
  unfold aleFlatCutoffMetric
  simp only [hR, implies_true, ↓reduceDIte]
  exact (exists_aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R hR).choose_spec.2 x hx

/-- `g_R = g` on the core `K`. -/
theorem aleFlatCutoffMetric_inner_of_mem_core {R : ℝ} (hR : ∀ j, R₀ j < R)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0) (x : M) (hx : x ∈ K) :
    (aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R).inner x = g.inner x := by
  refine aleFlatCutoffMetric_inner_of_not_mem ρ hdet hfree R₀ hR₀ e p hsource hp g hR x
    (fun j hxj => ?_)
  obtain ⟨_, ⟨w, ⟨_, hw⟩, rfl⟩, rfl⟩ := hxj
  have h0 := hzero (e w) hx
  rw [e.symm_apply_apply] at h0
  have := lt_of_lt_of_le (sub_pos.mpr (hR j)) hw
  linarith

/-- **The lift of `g_R` over each end is the flat cutoff of the lifted end metric**; in
particular it is the Euclidean metric on `‖x‖ ≥ 2R` (exactly flat end). -/
theorem localPullMetric_aleFlatCutoffMetric {R : ℝ} (hR : ∀ j, R₀ j < R) (j : J) :
    localPullMetric ((aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R).restrictOpen
        (aleEnd ρ hdet hfree p j))
      (orthogonalExteriorEndCover (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) (hsource j))
      (orthogonalExteriorEndCover_isLocalDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j)
        (p j) (hsource j)) =
      flatCutoffMetric _ (orthogonalExteriorMetric (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) g (p j)
        (by rw [hsource j])) R := by
  rw [← localPullMetric_endFlatCutoffMetric (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j)
    (hsource j) g R]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have h1 := localPullMetric_inner ((aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g
    R).restrictOpen (aleEnd ρ hdet hfree p j))
    (orthogonalExteriorEndCover (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) (hsource j))
    (orthogonalExteriorEndCover_isLocalDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j)
      (p j) (hsource j)) x v w
  have h2 := localPullMetric_inner (endFlatCutoffMetric (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j)
    (p j) (hsource j) g R)
    (orthogonalExteriorEndCover (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) (hsource j))
    (orthogonalExteriorEndCover_isLocalDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j)
      (p j) (hsource j)) x v w
  refine h1.trans (Eq.trans ?_ h2.symm)
  have h3 := aleFlatCutoffMetric_inner_end ρ hdet hfree R₀ hR₀ e p hsource hp g hR j
    (orthogonalExteriorEndCover (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) (hsource j) x)
  exact DFunLike.congr_fun (DFunLike.congr_fun h3 _) _

end ALEMetric


/-! ### Transfer of curvature-energy integrals: lift → end → manifold -/

section Transfer

open MeasureTheory DifferentialGeometry.Integral.Measure
open scoped ENNReal

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]

private local instance instMeasM : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance instMeasOpen (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- An open-subtype integral of the curvature energy equals the corresponding integral on `M`. -/
private theorem riemannNormSq_restrictOpen_transfer [SigmaCompactSpace M]
    (h : SmoothRiemannianMetric (𝓡 4) M) (U : TopologicalSpace.Opens M) (s : Set U)
    (hs : IsOpen s) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen (𝓡 4) U.isOpen)
    (IntegrableOn (riemannNormSq h) (Subtype.val '' s)
        (riemannianVolumeMeasure (I := 𝓡 4) (M := M) h) ↔
      IntegrableOn (riemannNormSq (h.restrictOpen U)) s
        (riemannianVolumeMeasure (I := 𝓡 4) (M := U) (h.restrictOpen U))) ∧
    (∫ x in Subtype.val '' s, riemannNormSq h x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) h) =
      ∫ y in s, riemannNormSq (h.restrictOpen U) y
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := U) (h.restrictOpen U) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen (𝓡 4) U.isOpen)
  set μ := riemannianVolumeMeasure (I := 𝓡 4) (M := M) h
  set μU := riemannianVolumeMeasure (I := 𝓡 4) (M := U) (h.restrictOpen U)
  have hmap : Measure.map (Subtype.val : U → M) μU = μ.restrict U :=
    map_riemannianVolumeMeasure_restrictOpen h U
  have hval : Measurable (Subtype.val : U → M) := continuous_subtype_val.measurable
  have ht : IsOpen (Subtype.val '' s : Set M) := U.isOpen.isOpenMap_subtype_val s hs
  have htU : (Subtype.val '' s : Set M) ⊆ U := by rintro _ ⟨y, _, rfl⟩; exact y.property
  have hpre : (Subtype.val : U → M) ⁻¹' (Subtype.val '' s) = s :=
    Set.preimage_image_eq s Subtype.val_injective
  have hres : μ.restrict (Subtype.val '' s) =
      Measure.map (Subtype.val : U → M) (μU.restrict s) := by
    calc μ.restrict (Subtype.val '' s) = (μ.restrict U).restrict (Subtype.val '' s) := by
          rw [Measure.restrict_restrict ht.measurableSet, Set.inter_eq_left.mpr htU]
      _ = (Measure.map (Subtype.val : U → M) μU).restrict (Subtype.val '' s) := by rw [hmap]
      _ = Measure.map (Subtype.val : U → M) (μU.restrict ((Subtype.val : U → M) ⁻¹'
            (Subtype.val '' s))) := Measure.restrict_map hval ht.measurableSet
      _ = _ := by rw [hpre]
  have hf : Continuous (riemannNormSq h) := (riemannNormSq_contMDiff h).continuous
  have hcomp : riemannNormSq h ∘ (Subtype.val : U → M) = riemannNormSq (h.restrictOpen U) := by
    funext y
    exact (riemannNormSq_restrictOpen h U y).symm
  refine ⟨?_, ?_⟩
  · change Integrable (riemannNormSq h) (μ.restrict (Subtype.val '' s)) ↔
      Integrable (riemannNormSq (h.restrictOpen U)) (μU.restrict s)
    rw [hres, ← hcomp]
    exact integrable_map_measure hf.aestronglyMeasurable hval.aemeasurable
  · rw [hres, integral_map hval.aemeasurable hf.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun y => (riemannNormSq_restrictOpen h U y).symm)

end Transfer


section EndTransfer

open MeasureTheory DifferentialGeometry.Integral.Measure
open scoped ENNReal

variable {Γ : Type} [Group Γ] [Finite Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : sphere (0 : E4) 1, ρ a (x : E4) = x → a = 1)
  (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
  {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  (p : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4)
    ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × ℝ) M ∞)
  (hsource : p.source = univ ×ˢ Ioi (0 : ℝ))

local notation "Ext" => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi R₀))
  (isOpen_Ioi.preimage continuous_norm))
local notation "End" => (TopologicalSpace.Opens.mk p.target p.open_target)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens E4) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens E4) : BorelSpace U := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens E4) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen (𝓡 4) U.isOpen)

/-- The radius region `{r > S}` of the actual end, as a subset of `M`. -/
def endRadiusRegion (S : ℝ) : Set M :=
  Subtype.val '' {y : End | S < (p.symm y.val).2 + R₀}

/-- **Lift → end → manifold.** For any metric `h` on `M`, a curvature-energy tail bound for the
lift of `h|End` over `{‖x‖ > S}` gives the bound divided by `|Γ|` on the end region `{r > S}`
of `M`. -/
theorem endRadiusRegion_riemannNormSq_of_lift [SigmaCompactSpace M]
    (h : SmoothRiemannianMetric (𝓡 4) M) {S B : ℝ}
    (hint : IntegrableOn (riemannNormSq (localPullMetric (h.restrictOpen End)
        (orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource)
        (orthogonalExteriorEndCover_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ p hsource)))
      {x : Ext | S < ‖(x : E4)‖}
      (riemannianVolumeMeasure (I := 𝓡 4) (M := Ext) (localPullMetric (h.restrictOpen End)
        (orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource)
        (orthogonalExteriorEndCover_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ p hsource))))
    (hb : (∫ x in {x : Ext | S < ‖(x : E4)‖}, riemannNormSq (localPullMetric (h.restrictOpen End)
        (orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource)
        (orthogonalExteriorEndCover_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ p hsource)) x
      ∂riemannianVolumeMeasure (I := 𝓡 4) (M := Ext) (localPullMetric (h.restrictOpen End)
        (orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource)
        (orthogonalExteriorEndCover_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ p hsource))) ≤ B) :
    IntegrableOn (riemannNormSq h) (endRadiusRegion ρ hdet hfree R₀ p S)
        (riemannianVolumeMeasure (I := 𝓡 4) (M := M) h) ∧
      (∫ x in endRadiusRegion ρ hdet hfree R₀ p S, riemannNormSq h x
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) h) ≤ B / (Nat.card Γ : ℝ) := by
  let : SigmaCompactSpace End := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen (𝓡 4) (End).isOpen)
  let q := orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource
  let hq := orthogonalExteriorEndCover_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ p hsource
  let ge := h.restrictOpen End
  let gm := localPullMetric ge q hq
  have hc (y : End) : {x : Ext | q x = y}.encard = (Nat.card Γ : ℕ∞) :=
    orthogonalExteriorEndCover_encard_fiber ρ hdet hfree R₀ hR₀ p hsource y
  have hk : 0 < Nat.card Γ := Nat.card_pos
  have hkR : 0 < (Nat.card Γ : ℝ) := by exact_mod_cast hk
  have he : riemannNormSq ge ∘ q = riemannNormSq gm := by
    funext x
    exact (normSq0S_metricRm04At_localPullMetric ge q hq x).symm
  let s : Set End := {y | S < (p.symm y.val).2 + R₀}
  have hpcont : Continuous (fun y : End => p.symm y.val) :=
    p.symm.contMDiffOn_toFun.continuousOn.comp_continuous continuous_subtype_val
      (fun y => y.property)
  have hso : IsOpen s := isOpen_lt continuous_const (hpcont.snd.add continuous_const)
  have hs : MeasurableSet s := hso.measurableSet
  have hpre : q ⁻¹' s = {x : Ext | S < ‖(x : E4)‖} := by
    ext x
    change (S < (p.symm (q x).val).2 + R₀) ↔ S < ‖x.val‖
    rw [orthogonalExteriorEndCover_radius]
  have hf : Measurable (riemannNormSq ge) := (riemannNormSq_contMDiff ge).continuous.measurable
  have hi' : IntegrableOn (riemannNormSq ge ∘ q) (q ⁻¹' s)
      (riemannianVolumeMeasure (I := 𝓡 4) (M := Ext) (localPullMetric ge q hq)) := by
    rw [he, hpre]
    exact hint
  have hbase := (integrableOn_comp_iff_of_finite_localIsometry ge hq (Nat.card Γ) hk hc hf hs).mp hi'
  have hpush := riemannianVolumeMeasure_map_eq_natCast_smul_of_localPullMetric
    gm ge hq rfl (Nat.card Γ) hc
  have hid := setIntegral_map (μ := riemannianVolumeMeasure (I := 𝓡 4) (M := Ext) gm)
    hs hf.stronglyMeasurable.aestronglyMeasurable hq.contMDiff.continuous.measurable.aemeasurable
  rw [hpush, Measure.restrict_smul, integral_smul_measure] at hid
  change (Nat.card Γ : ℝ) * (∫ y in s, riemannNormSq ge y
      ∂riemannianVolumeMeasure (I := 𝓡 4) (M := End) ge) =
    ∫ x in q ⁻¹' s, (riemannNormSq ge ∘ q) x
      ∂riemannianVolumeMeasure (I := 𝓡 4) (M := Ext) gm at hid
  rw [he, hpre] at hid
  have hend : (∫ y in s, riemannNormSq ge y ∂riemannianVolumeMeasure (I := 𝓡 4) (M := End) ge) ≤
      B / (Nat.card Γ : ℝ) := by
    rw [le_div_iff₀ hkR, mul_comm, hid]
    exact hb
  have htr := riemannNormSq_restrictOpen_transfer h End s hso
  refine ⟨htr.1.mpr hbase, ?_⟩
  unfold endRadiusRegion
  rw [htr.2]
  exact hend

end EndTransfer


/-! ### Convergence of the signature integrals of the cutoff metrics -/

section ALEIntegral

open MeasureTheory DifferentialGeometry.Integral.Measure
open scoped ENNReal

variable {J : Type} [Fintype J] {Γ : J → Type} [∀ j, Group (Γ j)] [∀ j, Finite (Γ j)]
  (ρ : ∀ j, Γ j →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ j a, LinearMap.det (ρ j a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ j (a : Γ j) (x : sphere (0 : E4) 1), ρ j a (x : E4) = x → a = 1)
  (R₀ : J → ℝ) (hR₀ : ∀ j, 0 ≤ R₀ j)
  {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {K : Set M}
  (e : ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) × Ici (0 : ℝ))
    ≃ₜ ↥((interior K)ᶜ))
  (p : ∀ j, PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4)
    ((orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ) M ∞)
  (hsource : ∀ j, (p j).source = univ ×ˢ Ioi (0 : ℝ))
  (hp : ∀ j z t (ht : 0 < t), p j (z, t) = (e (⟨j, z⟩, ⟨t, ht.le⟩) : M))
  (g : SmoothRiemannianMetric (𝓡 4) M)

local notation "Ext" j => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi (R₀ j)))
  (isOpen_Ioi.preimage continuous_norm))

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens E4) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens E4) : BorelSpace U := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens E4) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen (𝓡 4) U.isOpen)

omit [Fintype J] [IsManifold (𝓡 4) ∞ M] [T2Space M] in
include hp hsource in
private theorem aleEndFar_subset_region {R : ℝ} (hR : ∀ j, R₀ j < R) (hR0 : 0 < R) (j : J) :
    aleEndFar ρ hdet hfree R₀ e R j ⊆
      endRadiusRegion (ρ j) (hdet j) (hfree j) (R₀ j) (p j) (R / 2) := by
  rintro _ ⟨_, ⟨⟨w1, ⟨t, ht'⟩⟩, ⟨⟨z, rfl⟩, ht⟩, rfl⟩, rfl⟩
  simp only at ht
  have ht0 : 0 < t := lt_of_lt_of_le (sub_pos.mpr (hR j)) ht
  have hsrc : ((z, t) : _ × ℝ) ∈ (p j).source := by rw [hsource j]; exact ⟨mem_univ _, ht0⟩
  have hx := hp j z t ht0
  refine ⟨⟨p j (z, t), (p j).map_source hsrc⟩, ?_, hx⟩
  have hl : (p j).symm (p j (z, t)) = (z, t) := (p j).left_inv hsrc
  change R / 2 < ((p j).symm (p j (z, t))).2 + R₀ j
  rw [hl]
  simp only
  linarith

omit [Fintype J] in
private theorem volume_restrict_eq_of_inner_eq [SigmaCompactSpace M]
    (h₁ h₂ : SmoothRiemannianMetric (𝓡 4) M) {A : Set M} (hA : MeasurableSet A)
    (heq : ∀ x ∈ A, ∀ v w : E4, h₁.inner x v w = h₂.inner x v w) :
    (riemannianVolumeMeasure (I := 𝓡 4) (M := M) h₁).restrict A =
      (riemannianVolumeMeasure (I := 𝓡 4) (M := M) h₂).restrict A := by
  have h12 := volumeMeasure_restrict_le h₂ h₁ one_pos hA
    (fun x hx v => by rw [heq x hx v v, one_mul])
  have h21 := volumeMeasure_restrict_le h₁ h₂ one_pos hA
    (fun x hx v => by rw [← heq x hx v v, one_mul])
  simp only [one_pow, Real.sqrt_one, ENNReal.ofReal_one, one_smul] at h12 h21
  exact le_antisymm h12 h21

end ALEIntegral


section ALEIntegralMain

open MeasureTheory DifferentialGeometry.Integral.Measure
open scoped ENNReal

variable {J : Type} [Fintype J] {Γ : J → Type} [∀ j, Group (Γ j)] [∀ j, Finite (Γ j)]
  (ρ : ∀ j, Γ j →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ j a, LinearMap.det (ρ j a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ j (a : Γ j) (x : sphere (0 : E4) 1), ρ j a (x : E4) = x → a = 1)
  (R₀ : J → ℝ) (hR₀ : ∀ j, 0 ≤ R₀ j)
  {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {K : Set M}
  (e : ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) × Ici (0 : ℝ))
    ≃ₜ ↥((interior K)ᶜ))
  (p : ∀ j, PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4)
    ((orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ) M ∞)
  (hsource : ∀ j, (p j).source = univ ×ˢ Ioi (0 : ℝ))
  (hp : ∀ j z t (ht : 0 < t), p j (z, t) = (e (⟨j, z⟩, ⟨t, ht.le⟩) : M))
  (g : SmoothRiemannianMetric (𝓡 4) M)

local notation "Ext" j => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi (R₀ j)))
  (isOpen_Ioi.preimage continuous_norm))

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens E4) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens E4) : BorelSpace U := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens E4) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen (𝓡 4) U.isOpen)

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
private theorem isOpen_endRadiusRegion {Γ' : Type} [Group Γ'] [Finite Γ']
    (ρ' : Γ' →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet' : ∀ a, LinearMap.det (ρ' a).toLinearEquiv.toLinearMap = 1)
    (hfree' : ∀ a : Γ', ∀ x : sphere (0 : E4) 1, ρ' a (x : E4) = x → a = 1) (R₀' : ℝ)
    (p' : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4)
      ((orthogonalSphereQuotientManifold ρ' hdet' hfree').Carrier × ℝ) M ∞) (S : ℝ) :
    IsOpen (endRadiusRegion ρ' hdet' hfree' R₀' p' S) := by
  have hpcont : Continuous (fun y : (TopologicalSpace.Opens.mk p'.target p'.open_target) =>
      p'.symm y.val) :=
    p'.symm.contMDiffOn_toFun.continuousOn.comp_continuous continuous_subtype_val
      (fun y => y.property)
  exact (TopologicalSpace.Opens.mk p'.target p'.open_target).isOpen.isOpenMap_subtype_val _
    (isOpen_lt continuous_const (hpcont.snd.add continuous_const))

omit [Fintype J] in
include hsource in
private theorem exists_end_tail_g [SigmaCompactSpace M] (j : J) {C τ Rd : ℝ} (hC : 0 ≤ C)
    (hτ : 0 < τ)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : Ext j, Rd ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen (Ext j) (orthogonalExteriorMetric (ρ j) (hdet j) (hfree j)
          (R₀ j) (hR₀ j) g (p j) (by rw [hsource j])) y -
            (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C * ‖(x : E4)‖ ^ (-τ - (k : ℝ))) :
    ∃ R₁ D : ℝ, 0 ≤ D ∧ ∀ S : ℝ, R₁ ≤ S →
      IntegrableOn (riemannNormSq g) (endRadiusRegion (ρ j) (hdet j) (hfree j) (R₀ j) (p j) S)
        (riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) ∧
      (∫ x in endRadiusRegion (ρ j) (hdet j) (hfree j) (R₀ j) (p j) S, riemannNormSq g x
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) ≤ D * S ^ (-2*τ) / (Nat.card (Γ j) : ℝ) := by
  obtain ⟨R₁, D, _, _, hD, h⟩ := exists_riemannNormSq_integrable_tail_of_coefficient_decay
    (Ext j) _ hC hτ hdecay
  refine ⟨R₁, D, hD, fun S hS => ?_⟩
  have hl := orthogonalExteriorMetric_eq_localPullMetric_end (ρ j) (hdet j) (hfree j) (R₀ j)
    (hR₀ j) g (p j) (hsource j)
  obtain ⟨hi, hb⟩ := h S hS
  rw [hl] at hi hb
  exact endRadiusRegion_riemannNormSq_of_lift (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j)
    (hsource j) g hi hb

include hp in
private theorem exists_end_tail_cutoff [SigmaCompactSpace M] (j : J) {C τ Rd : ℝ} (hC : 0 ≤ C)
    (hτ : 0 < τ) (hRd : 0 < Rd)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : Ext j, Rd ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen (Ext j) (orthogonalExteriorMetric (ρ j) (hdet j) (hfree j)
          (R₀ j) (hR₀ j) g (p j) (by rw [hsource j])) y -
            (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C * ‖(x : E4)‖ ^ (-τ - (k : ℝ))) :
    ∃ R₁ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, (∀ j, R₀ j < R) → ∀ S : ℝ, R₁ ≤ S →
      IntegrableOn (riemannNormSq (aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R))
        (endRadiusRegion (ρ j) (hdet j) (hfree j) (R₀ j) (p j) S)
        (riemannianVolumeMeasure (I := 𝓡 4) (M := M)
          (aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)) ∧
      (∫ x in endRadiusRegion (ρ j) (hdet j) (hfree j) (R₀ j) (p j) S,
        riemannNormSq (aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) x
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M)
          (aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)) ≤
        D * S ^ (-2*τ) / (Nat.card (Γ j) : ℝ) := by
  obtain ⟨C', hC', hdec'⟩ := exists_flatCutoffMetric_coefficient_decay (Ext j) _ hC hRd hdecay
  obtain ⟨R₁, D, _, _, hD, h⟩ := exists_uniform_riemannNormSq_tail (Ext j) (C := C') (R₀ := Rd)
    hC' hτ
  refine ⟨R₁, D, hD, fun R hR S hS => ?_⟩
  have hR0 : 0 < R := lt_of_le_of_lt (hR₀ j) (hR j)
  obtain ⟨hi, hb⟩ := h _ (hdec' R hR0) S hS
  rw [← localPullMetric_aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g hR j] at hi hb
  exact endRadiusRegion_riemannNormSq_of_lift (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j)
    (hsource j) _ hi hb


/-- Pointwise domination of `|L₁|` on a set covered by finitely many regions. -/
private theorem norm_setIntegral_signatureDensity_le [SigmaCompactSpace M]
    (h : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4) {B : Set M}
    (hB : MeasurableSet B) (s : J → Set M) (hs : ∀ j, MeasurableSet (s j))
    (hcov : B ⊆ ⋃ j, s j)
    (hint : ∀ j, IntegrableOn (riemannNormSq h) (s j) (riemannianVolumeMeasure (I := 𝓡 4) (M := M) h)) :
    IntegrableOn (metricSignatureDensity4 h o) B (riemannianVolumeMeasure (I := 𝓡 4) (M := M) h) ∧
    ‖∫ x in B, metricSignatureDensity4 h o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) h‖ ≤
      ∑ j, (1 / (48 * Real.pi ^ 2)) * ∫ x in s j, riemannNormSq h x
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) h := by
  set μ := riemannianVolumeMeasure (I := 𝓡 4) (M := M) h
  set F : M → ℝ := fun x => ∑ j, (1 / (48 * Real.pi ^ 2)) * (s j).indicator (riemannNormSq h) x
  have hFi : Integrable F μ := integrable_finsetSum _ fun j _ =>
    ((integrable_indicator_iff (hs j)).mpr (hint j)).const_mul _
  have hnn : ∀ x, 0 ≤ riemannNormSq h x := fun x => DifferentialGeometry.Tensor0SBundle.normSq0S_nonneg h x 4 _
  have hF0 : ∀ x, 0 ≤ F x := fun x => Finset.sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun y _ => hnn y) x)
  have hdom : ∀ x ∈ B, ‖metricSignatureDensity4 h o x‖ ≤ F x := by
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hx)
    rw [Real.norm_eq_abs]
    refine (abs_metricSignatureDensity4_le_riemannNormSq h o x).trans ?_
    have hterm : (1 / (48 * Real.pi ^ 2)) * riemannNormSq h x =
        (1 / (48 * Real.pi ^ 2)) * (s j).indicator (riemannNormSq h) x := by
      rw [Set.indicator_of_mem hj]
    rw [hterm]
    exact Finset.single_le_sum (f := fun j => (1 / (48 * Real.pi ^ 2)) *
      (s j).indicator (riemannNormSq h) x)
      (fun k _ => mul_nonneg (by positivity) (Set.indicator_nonneg (fun y _ => hnn y) x))
      (Finset.mem_univ j)
  have hmeas : AEStronglyMeasurable (metricSignatureDensity4 h o) (μ.restrict B) :=
    (metricSignatureDensity4_contMDiff h o).continuous.aestronglyMeasurable
  have hiB : IntegrableOn (metricSignatureDensity4 h o) B μ :=
    hFi.integrableOn.mono' hmeas ((ae_restrict_iff' hB).mpr (Eventually.of_forall hdom))
  refine ⟨hiB, ?_⟩
  calc ‖∫ x in B, metricSignatureDensity4 h o x ∂μ‖ ≤ ∫ x in B, F x ∂μ :=
        norm_integral_le_of_norm_le hFi.integrableOn
          ((ae_restrict_iff' hB).mpr (Eventually.of_forall hdom))
    _ ≤ ∫ x, F x ∂μ := setIntegral_le_integral hFi (Eventually.of_forall hF0)
    _ = ∑ j, (1 / (48 * Real.pi ^ 2)) * ∫ x in s j, riemannNormSq h x ∂μ := by
        rw [integral_finsetSum _ fun j _ =>
          ((integrable_indicator_iff (hs j)).mpr (hint j)).const_mul _]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, integral_indicator (hs j)]


/-- **The cutoff does not change the signature integral in the limit.** Under the hypotheses of
`chernGaussBonnet_ale_finite_ends` (compact core, actual quotient ends, C² decay of the lifted end
metrics with orders `τ j > 0`), the flat-cutoff metrics `g_R` satisfy
`∫_M L₁(g_R) dV_{g_R} → ∫_M L₁(g) dV_g` as `R → ∞`. The ends are integrated on `M` itself; the
covering factor `1/|Γ_j|` of each end appears in the error bound. -/
theorem tendsto_integral_signatureDensity_aleFlatCutoffMetric (hK : IsCompact K)
    (o : ManifoldOrientation (𝓡 4) M 4) {C τ Rdecay : J → ℝ} (hC : ∀ j, 0 ≤ C j)
    (hτ : ∀ j, 0 < τ j)
    (hdecay : ∀ j (k : ℕ), k ≤ 2 → ∀ x : Ext j, Rdecay j ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen (Ext j) (orthogonalExteriorMetric (ρ j) (hdet j) (hfree j)
          (R₀ j) (hR₀ j) g (p j) (by rw [hsource j])) y -
            (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C j * ‖(x : E4)‖ ^ (-τ j - (k : ℝ))) :
    let _ : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    Tendsto (fun R => ∫ x, metricSignatureDensity4
        (aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) o x
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M)
          (aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)) atTop
      (𝓝 (∫ x, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g)) := by
  intro _
  have hgint := (integrable_metricSignatureDensity4_and_tendsto_of_finite_orthogonal_exterior_decay
    ρ hdet hfree R₀ hR₀ hK e g o p hsource hp hC hτ hdecay).1
  choose Rg Dg hDg htg using fun j => exists_end_tail_g ρ hdet hfree R₀ hR₀ p hsource g j
    (Rd := max (Rdecay j) 1) (hC j) (hτ j)
    (fun k hk x hx => hdecay j k hk x ((le_max_left _ _).trans hx))
  choose RG DG hDG htG using fun j => exists_end_tail_cutoff ρ hdet hfree R₀ hR₀ e p hsource hp g
    j (hC j) (hτ j) (by positivity : (0 : ℝ) < max (Rdecay j) 1)
    (fun k hk x hx => hdecay j k hk x ((le_max_left _ _).trans hx))
  set bound : ℝ → ℝ := fun R => ∑ j, (1 / (48 * Real.pi ^ 2)) *
    ((Dg j + DG j) * (R / 2) ^ (-2 * τ j) / (Nat.card (Γ j) : ℝ))
  have hterm : ∀ j, Tendsto (fun R : ℝ => (1 / (48 * Real.pi ^ 2)) *
      ((Dg j + DG j) * (R / 2) ^ (-2 * τ j) / (Nat.card (Γ j) : ℝ))) atTop (𝓝 0) := by
    intro j
    have h2 : Tendsto (fun R : ℝ => R / 2) atTop atTop := Tendsto.atTop_div_const two_pos tendsto_id
    have h3 : Tendsto (fun R : ℝ => (R / 2) ^ (-2 * τ j)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (show 0 < 2 * τ j by linarith [hτ j])).comp h2
      refine this.congr (fun R => ?_)
      simp only [Function.comp_apply, neg_mul]
    have := ((h3.const_mul (Dg j + DG j)).div_const (Nat.card (Γ j) : ℝ)).const_mul
      (1 / (48 * Real.pi ^ 2))
    rw [mul_zero, zero_div, mul_zero] at this
    exact this
  have hlim : Tendsto bound atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset J) (fun j _ => hterm j)
    rw [Finset.sum_const_zero] at h
    exact h
  set Rbig : ℝ := 1 + ∑ j, (|2 * Rg j| + |2 * RG j| + |R₀ j|)
  have key : ∀ R, Rbig ≤ R →
      ‖(∫ x, metricSignatureDensity4 (aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) o x
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M)
          (aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)) -
        ∫ x, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g‖ ≤
      bound R := by
    intro R hRb
    have hsum : ∀ j, |2 * Rg j| + |2 * RG j| + |R₀ j| < R := fun j => by
      have := Finset.single_le_sum (f := fun j => |2 * Rg j| + |2 * RG j| + |R₀ j|)
        (fun k _ => by positivity) (Finset.mem_univ j)
      linarith
    have hR : ∀ j, R₀ j < R := fun j => by
      linarith [hsum j, le_abs_self (R₀ j), abs_nonneg (2 * Rg j), abs_nonneg (2 * RG j)]
    have hRg : ∀ j, Rg j ≤ R / 2 := fun j => by
      linarith [hsum j, le_abs_self (2 * Rg j), abs_nonneg (R₀ j), abs_nonneg (2 * RG j)]
    have hRG : ∀ j, RG j ≤ R / 2 := fun j => by
      linarith [hsum j, le_abs_self (2 * RG j), abs_nonneg (R₀ j), abs_nonneg (2 * Rg j)]
    have hR0 : 0 < R := by
      have : 0 ≤ ∑ j, (|2 * Rg j| + |2 * RG j| + |R₀ j|) :=
        Finset.sum_nonneg fun j _ => by positivity
      linarith
    set G := aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R
    set A : Set M := {x | ∀ j, x ∉ aleEndFar ρ hdet hfree R₀ e R j}
    have hAeq : A = (⋃ j, aleEndFar ρ hdet hfree R₀ e R j)ᶜ := by
      ext x; simp [A]
    have hAo : IsOpen A := by
      rw [hAeq]
      exact (isClosed_iUnion_of_finite (isClosed_aleEndFar ρ hdet hfree R₀ e R)).isOpen_compl
    have hAc : Aᶜ ⊆ ⋃ j, endRadiusRegion (ρ j) (hdet j) (hfree j) (R₀ j) (p j) (R / 2) := by
      intro x hx
      simp only [A, mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hx
      obtain ⟨j, hj⟩ := hx
      exact Set.mem_iUnion.mpr ⟨j, aleEndFar_subset_region ρ hdet hfree R₀ e p hsource hp hR hR0 j hj⟩
    have hsm : ∀ j, MeasurableSet (endRadiusRegion (ρ j) (hdet j) (hfree j) (R₀ j) (p j) (R / 2)) :=
      fun j => (isOpen_endRadiusRegion (ρ j) (hdet j) (hfree j) (R₀ j) (p j) (R / 2)).measurableSet
    have hloc : ∀ x ∈ A, metricSignatureDensity4 G o x = metricSignatureDensity4 g o x :=
      fun x hx => metricSignatureDensity4_eq_of_eventuallyEq G g o x (by
        filter_upwards [hAo.mem_nhds hx] with y hy v w
        rw [aleFlatCutoffMetric_inner_of_not_mem ρ hdet hfree R₀ hR₀ e p hsource hp g hR y hy])
    have hμ := volume_restrict_eq_of_inner_eq G g hAo.measurableSet (fun x hx v w => by
      rw [aleFlatCutoffMetric_inner_of_not_mem ρ hdet hfree R₀ hR₀ e p hsource hp g hR x hx])
    have hbG := norm_setIntegral_signatureDensity_le G o hAo.measurableSet.compl _ hsm hAc
      (fun j => (htG j R hR (R / 2) (hRG j)).1)
    have hbg := norm_setIntegral_signatureDensity_le g o hAo.measurableSet.compl _ hsm hAc
      (fun j => (htg j (R / 2) (hRg j)).1)
    have hGA : IntegrableOn (metricSignatureDensity4 G o) A
        (riemannianVolumeMeasure (I := 𝓡 4) (M := M) G) := by
      have h1 := hgint.integrableOn (s := A)
      unfold IntegrableOn at h1 ⊢
      rw [hμ]
      exact h1.congr ((ae_restrict_iff' hAo.measurableSet).mpr
        (Eventually.of_forall fun x hx => (hloc x hx).symm))
    have hGint : Integrable (metricSignatureDensity4 G o)
        (riemannianVolumeMeasure (I := 𝓡 4) (M := M) G) := by
      have h := hGA.union hbG.1
      rwa [union_compl_self, integrableOn_univ] at h
    have hsplitA : (∫ x in A, metricSignatureDensity4 G o x
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) G) =
        ∫ x in A, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g := by
      rw [hμ]
      exact setIntegral_congr_fun hAo.measurableSet hloc
    rw [← integral_add_compl hAo.measurableSet hGint, ← integral_add_compl hAo.measurableSet hgint,
      hsplitA, add_sub_add_left_eq_sub]
    refine (norm_sub_le _ _).trans ((add_le_add hbG.2 hbg.2).trans ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := (htG j R hR (R / 2) (hRG j)).2
    have h2 := (htg j (R / 2) (hRg j)).2
    have hc : 0 < 1 / (48 * Real.pi ^ 2) := by positivity
    calc (1 / (48 * Real.pi ^ 2)) * (∫ x in endRadiusRegion (ρ j) (hdet j) (hfree j) (R₀ j) (p j)
          (R / 2), riemannNormSq G x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) G) +
        (1 / (48 * Real.pi ^ 2)) * (∫ x in endRadiusRegion (ρ j) (hdet j) (hfree j) (R₀ j) (p j)
          (R / 2), riemannNormSq g x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g)
        ≤ (1 / (48 * Real.pi ^ 2)) * (DG j * (R / 2) ^ (-2 * τ j) / (Nat.card (Γ j) : ℝ)) +
          (1 / (48 * Real.pi ^ 2)) * (Dg j * (R / 2) ^ (-2 * τ j) / (Nat.card (Γ j) : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hc.le) (mul_le_mul_of_nonneg_left h2 hc.le)
      _ = (1 / (48 * Real.pi ^ 2)) *
          ((Dg j + DG j) * (R / 2) ^ (-2 * τ j) / (Nat.card (Γ j) : ℝ)) := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun R => norm_nonneg _)
    (by filter_upwards [eventually_ge_atTop Rbig] with R hR using key R hR) hlim

end ALEIntegralMain

end IndexTheory
