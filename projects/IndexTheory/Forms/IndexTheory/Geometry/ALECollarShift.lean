import IndexTheory.Geometry.ConformalRoundCollar
import IndexTheory.Topology.ExteriorCollarFrontier
import IndexTheory.Topology.ImageCupPairingSignatureInvariance

/-!
# Smooth orientation-preserving collar shifts of ALE cores

A collar profile is a smooth increasing homeomorphism of `ℝ` equal to the identity near `0`;
for `T, T' > 0` one exists with `ψ T = T'`. Applied along the collar of the ALE ends it gives a
diffeomorphism of `M` that is the identity near the core, preserves the orientation, and carries
the truncation `K_T` and its frontier onto `K_{T'}` and its frontier. The image-pairing
signatures of the truncations agree for any relative class pushed forward by this shift.
-/
/-!
# The smooth, orientation-preserving collar shift of an ALE manifold (E05)

A **collar profile** is a smooth homeomorphism `ψ` of `ℝ` with positive derivative that is the
identity on `(-∞, δ]` for some `δ > 0`. For `T, T' > 0` there is a profile with `ψ(T) = T'` and
`δ < min T T'`. The induced map `Φ = e ∘ (id × ψ) ∘ e⁻¹` on the collar, the identity on the core,
is a diffeomorphism of the ALE manifold `M` (smooth through the end charts `p_j`). It maps the
truncation `K_T` onto `K_{T'}` and its frontier onto the frontier, fixes the core, and preserves
every orientation `o` for which the end charts carry the time-first orientation to `o`.
-/

noncomputable section

open Set Filter Manifold Module Metric DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ### Collar profiles -/

/-- A **collar profile**: a smooth homeomorphism of `ℝ` with positive derivative, strictly
increasing, and the identity on `(-∞, δ]` for some `δ > 0`. -/
structure CollarProfile where
  /-- The underlying homeomorphism of `ℝ`. -/
  toHomeomorph : ℝ ≃ₜ ℝ
  /-- The profile is the identity on `(-∞, δ]`. -/
  δ : ℝ
  δ_pos : 0 < δ
  eq_of_le : ∀ t ≤ δ, toHomeomorph t = t
  strictMono : StrictMono toHomeomorph
  contDiff : ContDiff ℝ ∞ toHomeomorph
  hasDerivAt_pos : ∀ t, ∃ d, 0 < d ∧ HasDerivAt toHomeomorph d t


theorem CollarProfile.map_pos (ψ : CollarProfile) {t : ℝ} (ht : 0 < t) : 0 < ψ.toHomeomorph t := by
  have h0 := ψ.eq_of_le 0 ψ.δ_pos.le
  have h := ψ.strictMono ht
  rw [h0] at h
  exact h

theorem CollarProfile.map_nonneg (ψ : CollarProfile) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ψ.toHomeomorph t := by
  have h0 := ψ.eq_of_le 0 ψ.δ_pos.le
  have h := ψ.strictMono.monotone ht
  rw [h0] at h
  exact h

/-- The inverse profile. -/
def CollarProfile.symm (ψ : CollarProfile) : CollarProfile where
  toHomeomorph := ψ.toHomeomorph.symm
  δ := ψ.δ
  δ_pos := ψ.δ_pos
  eq_of_le t ht := by
    have h := ψ.toHomeomorph.symm_apply_apply t
    rw [ψ.eq_of_le t ht] at h
    exact h
  strictMono a b hab := by
    by_contra h
    have h' := ψ.strictMono.monotone (not_lt.mp h)
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at h'
    exact absurd hab (not_lt.mpr h')
  contDiff := ψ.toHomeomorph.contDiff_symm_deriv
    (f' := fun t => Classical.choose (ψ.hasDerivAt_pos t))
    (fun t => (Classical.choose_spec (ψ.hasDerivAt_pos t)).1.ne')
    (fun t => (Classical.choose_spec (ψ.hasDerivAt_pos t)).2) ψ.contDiff
  hasDerivAt_pos t := by
    obtain ⟨d, hd, hder⟩ := ψ.hasDerivAt_pos (ψ.toHomeomorph.symm t)
    exact ⟨d⁻¹, inv_pos.mpr hd, HasDerivAt.of_local_left_inverse
      ψ.toHomeomorph.symm.continuous.continuousAt hder hd.ne'
      (Eventually.of_forall ψ.toHomeomorph.apply_symm_apply)⟩

@[simp] theorem CollarProfile.symm_apply (ψ : CollarProfile) (t : ℝ) :
    ψ.symm.toHomeomorph t = ψ.toHomeomorph.symm t := rfl

/-- The profile as a diffeomorphism of `ℝ`. -/
def CollarProfile.toDiffeomorph (ψ : CollarProfile) : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ where
  toEquiv := ψ.toHomeomorph.toEquiv
  contMDiff_toFun := ψ.contDiff.contMDiff
  contMDiff_invFun := ψ.symm.contDiff.contMDiff


private theorem upProfile_part_monotone {δ T c : ℝ} (hδT : δ < T) (hc : 0 ≤ c) :
    Monotone (fun t : ℝ => c * Real.smoothTransition ((t - δ) / (T - δ))) := fun a b hab =>
  mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone
    ((div_le_div_iff_of_pos_right (by linarith)).mpr (by linarith))) hc

private theorem exists_upProfile {δ T c : ℝ} (hδ : 0 < δ) (hδT : δ < T) (hc : 0 ≤ c) :
    ∃ ψ : CollarProfile, ψ.δ = δ ∧ ψ.toHomeomorph T = T + c := by
  let g : ℝ → ℝ := fun t => c * Real.smoothTransition ((t - δ) / (T - δ))
  let f : ℝ → ℝ := fun t => t + g t
  have hm : Monotone g := upProfile_part_monotone hδT hc
  have hmono : StrictMono f := fun a b hab => add_lt_add_of_lt_of_le hab (hm hab.le)
  have hgd : ContDiff ℝ ∞ g := contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))
  have hcd : ContDiff ℝ ∞ f := contDiff_id.add hgd
  have hle : ∀ t ≤ δ, f t = t := fun t ht => by
    simp only [f, g, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith : t - δ ≤ 0) (by linarith : (0 : ℝ) ≤ T - δ)),
      mul_zero, add_zero]
  have hsurj : Function.Surjective f := by
    refine hcd.continuous.surjective ?_ ?_
    · exact tendsto_atTop_mono
        (fun t => le_add_of_nonneg_right (mul_nonneg hc (Real.smoothTransition.nonneg _)))
        tendsto_id
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_le_atBot δ] with t ht
      exact (hle t ht).symm
  refine ⟨⟨(StrictMono.orderIsoOfSurjective f hmono hsurj).toHomeomorph, δ, hδ, hle, hmono, hcd,
    fun t => ?_⟩, rfl, ?_⟩
  · refine ⟨1 + deriv g t, by linarith [hm.deriv_nonneg (x := t)], ?_⟩
    exact (hasDerivAt_id t).add (hgd.differentiable (by simp) t).hasDerivAt
  · change f T = T + c
    simp only [f, g, div_self (sub_ne_zero.mpr (ne_of_gt hδT)), Real.smoothTransition.one,
      mul_one]

/-- **Existence of the profile** for `T, T' > 0`: `ψ(T) = T'` and `ψ = id` on `(-∞, δ]` with
`δ < min T T'`. -/
theorem exists_collarProfile {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') :
    ∃ ψ : CollarProfile, ψ.δ < min T T' ∧ ψ.toHomeomorph T = T' := by
  rcases le_total T T' with h | h
  · obtain ⟨ψ, hδ, hψT⟩ := exists_upProfile (δ := T / 2) (T := T) (c := T' - T)
      (by linarith) (by linarith) (by linarith)
    refine ⟨ψ, ?_, by rw [hψT]; ring⟩
    rw [hδ, min_eq_left h]
    linarith
  · obtain ⟨ψ, hδ, hψT⟩ := exists_upProfile (δ := T' / 2) (T := T') (c := T - T')
      (by linarith) (by linarith) (by linarith)
    refine ⟨ψ.symm, ?_, ?_⟩
    · change ψ.δ < _
      rw [hδ, min_eq_right h]
      linarith
    · have h1 : ψ.toHomeomorph T' = T := by rw [hψT]; ring
      rw [CollarProfile.symm_apply, ← h1]
      exact ψ.toHomeomorph.symm_apply_apply T'

/-! ### The collar map of a profile (general collar) -/

section CollarMap

variable {L M : Type*} [TopologicalSpace L] [TopologicalSpace M] {K : Set M}
  (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))

/-- The profile acting on the collar coordinate. -/
def collarProfileCoord (ψ : CollarProfile) (q : L × Ici (0 : ℝ)) : L × Ici (0 : ℝ) :=
  (q.1, ⟨ψ.toHomeomorph q.2.val, ψ.map_nonneg q.2.property⟩)

open Classical in
/-- **The collar map of a profile**: `e(z, t) ↦ e(z, ψ t)` on the collar, the identity on the
interior of the core. -/
def collarProfileMap (ψ : CollarProfile) (x : M) : M :=
  if hx : x ∈ (interior K)ᶜ then (e (collarProfileCoord ψ (e.symm ⟨x, hx⟩)) : M) else x

theorem collarProfileMap_apply_collar (ψ : CollarProfile) (q : L × Ici (0 : ℝ)) :
    collarProfileMap e ψ (e q : M) = e (collarProfileCoord ψ q) := by
  unfold collarProfileMap
  simp only [Subtype.coe_prop, ↓reduceDIte, Subtype.coe_eta, Homeomorph.symm_apply_apply]

private theorem collarProfileMap_of_mem_interior (ψ : CollarProfile) {x : M}
    (hx : x ∈ interior K) : collarProfileMap e ψ x = x := by
  unfold collarProfileMap
  simp only [mem_compl_iff, hx, not_true_eq_false, ↓reduceDIte]

omit [TopologicalSpace L] in
private theorem collarProfileCoord_of_le (ψ : CollarProfile) {q : L × Ici (0 : ℝ)}
    (hq : q.2.val ≤ ψ.δ) : collarProfileCoord ψ q = q :=
  Prod.ext rfl (Subtype.ext (ψ.eq_of_le _ hq))

/-- The far part `{t ≥ S}` of the collar. -/
def collarFar (S : ℝ) : Set M := Subtype.val '' (e '' {q | S ≤ q.2.val})

theorem isClosed_collarFar (S : ℝ) : IsClosed (collarFar e S) := by
  have hcl : IsClosed {q : L × Ici (0 : ℝ) | S ≤ q.2.val} :=
    isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
  exact isOpen_interior.isClosed_compl.isClosedMap_subtype_val _ (e.isClosedMap _ hcl)

/-- The collar map is the identity off the far part `{t ≥ δ}`. -/
theorem collarProfileMap_of_not_mem_far (ψ : CollarProfile) {x : M}
    (hx : x ∉ collarFar e ψ.δ) : collarProfileMap e ψ x = x := by
  by_cases hi : x ∈ interior K
  · exact collarProfileMap_of_mem_interior e ψ hi
  · obtain ⟨q, hq⟩ : ∃ q, e q = ⟨x, hi⟩ := ⟨_, e.apply_symm_apply _⟩
    have hxq : (e q : M) = x := congrArg Subtype.val hq
    subst hxq
    have hlt : q.2.val ≤ ψ.δ := by
      by_contra h
      exact hx ⟨e q, ⟨q, (not_le.mp h).le, rfl⟩, rfl⟩
    rw [collarProfileMap_apply_collar, collarProfileCoord_of_le ψ hlt]

/-- The collar map is the identity on the core `K`. -/
theorem collarProfileMap_of_mem_core
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (ψ : CollarProfile) {x : M} (hx : x ∈ K) : collarProfileMap e ψ x = x := by
  by_cases hi : x ∈ interior K
  · exact collarProfileMap_of_mem_interior e ψ hi
  · obtain ⟨q, hq⟩ : ∃ q, e q = ⟨x, hi⟩ := ⟨_, e.apply_symm_apply _⟩
    have hxq : (e q : M) = x := congrArg Subtype.val hq
    subst hxq
    have h0 := hzero (e q) hx
    rw [e.symm_apply_apply] at h0
    rw [collarProfileMap_apply_collar, collarProfileCoord_of_le ψ (by rw [h0]; exact ψ.δ_pos.le)]

theorem collarProfileMap_symm_apply (ψ : CollarProfile) (x : M) :
    collarProfileMap e ψ.symm (collarProfileMap e ψ x) = x := by
  by_cases hi : x ∈ interior K
  · rw [collarProfileMap_of_mem_interior e ψ hi, collarProfileMap_of_mem_interior e ψ.symm hi]
  · obtain ⟨q, hq⟩ : ∃ q, e q = ⟨x, hi⟩ := ⟨_, e.apply_symm_apply _⟩
    have hxq : (e q : M) = x := congrArg Subtype.val hq
    subst hxq
    rw [collarProfileMap_apply_collar, collarProfileMap_apply_collar]
    congr 2
    exact Prod.ext rfl (Subtype.ext (ψ.toHomeomorph.symm_apply_apply _))

theorem collarProfileMap_apply_symm (ψ : CollarProfile) (x : M) :
    collarProfileMap e ψ (collarProfileMap e ψ.symm x) = x := by
  by_cases hi : x ∈ interior K
  · rw [collarProfileMap_of_mem_interior e ψ.symm hi, collarProfileMap_of_mem_interior e ψ hi]
  · obtain ⟨q, hq⟩ : ∃ q, e q = ⟨x, hi⟩ := ⟨_, e.apply_symm_apply _⟩
    have hxq : (e q : M) = x := congrArg Subtype.val hq
    subst hxq
    rw [collarProfileMap_apply_collar, collarProfileMap_apply_collar]
    congr 2
    exact Prod.ext rfl (Subtype.ext (ψ.toHomeomorph.apply_symm_apply _))

private theorem mem_truncation_collar_iff' {q : L × Ici (0 : ℝ)} (hq : (e q : M) ∉ K) (S : ℝ) :
    (e q : M) ∈ exteriorCollarTruncation e S ↔ q.2.val ≤ S := by
  unfold exteriorCollarTruncation
  constructor
  · rintro (h | ⟨q', hq', heq⟩)
    · exact absurd h hq
    · have hqq : q' = q := e.injective (Subtype.ext heq)
      rw [← hqq]
      exact hq'
  · intro h
    exact Or.inr ⟨q, h, rfl⟩

/-- `Φ(x) ∈ K_{ψ S} ↔ x ∈ K_S`. -/
theorem collarProfileMap_mem_truncation_iff
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (ψ : CollarProfile) (S : ℝ) (x : M) :
    collarProfileMap e ψ x ∈ exteriorCollarTruncation e (ψ.toHomeomorph S) ↔
      x ∈ exteriorCollarTruncation e S := by
  by_cases hxK : x ∈ K
  · rw [collarProfileMap_of_mem_core e hzero ψ hxK]
    exact ⟨fun _ => subset_exteriorCollarTruncation e S hxK,
      fun _ => subset_exteriorCollarTruncation e _ hxK⟩
  · have hi : x ∈ (interior K)ᶜ := fun h => hxK (interior_subset h)
    obtain ⟨q, hq⟩ : ∃ q, e q = ⟨x, hi⟩ := ⟨_, e.apply_symm_apply _⟩
    have hxq : (e q : M) = x := congrArg Subtype.val hq
    subst hxq
    have hK' : (e (collarProfileCoord ψ q) : M) ∉ K := by
      intro h
      have h0 := hzero _ h
      rw [e.symm_apply_apply] at h0
      have h0' : ψ.toHomeomorph q.2.val = ψ.toHomeomorph 0 := by
        rw [ψ.eq_of_le 0 ψ.δ_pos.le]
        exact h0
      have hq0 : q.2.val = 0 := ψ.strictMono.injective h0'
      apply hxK
      rw [collarProfileCoord_of_le ψ (by rw [hq0]; exact ψ.δ_pos.le)] at h
      exact h
    rw [collarProfileMap_apply_collar, mem_truncation_collar_iff' e hK',
      mem_truncation_collar_iff' e hxK]
    exact ψ.strictMono.le_iff_le

end CollarMap

/-! ### Time-first orientation and the profile on `(S³/Γ) × ℝ` -/

section TimeFirst

local notation "RI" => (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ))
variable {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : sphere (0 : E4) 1, ρ a (x : E4) = x → a = 1)
local notation "Q" => (Topology.ClosedOrientedManifold.Carrier
  (Topology.ConnectedClosedOrientedManifold.toClosedOrientedManifold
    (orthogonalSphereQuotientManifold ρ hdet hfree)))

private theorem timeFirst_basis_iff' (p : Q × ℝ)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace RI p)) :
    b.orientation = (timeFirstOrientation (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation).orientation p ↔
    0 < timeFirstForm (metricVolumeForm (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation) p b := by
  unfold timeFirstOrientation
  exact DifferentialForm.basis_orientation_eq_iff _ _ _ p b

private theorem timeFirstForm_scale_time' (α : DifferentialForm (𝓡 3) Q 3) (q : Q)
    (s s' c : ℝ) (v : Fin 4 → TangentSpace RI (q, s)) (w : Fin 4 → TangentSpace RI (q, s'))
    (hw1 : ∀ i, (w i).1 = (v i).1) (hw2 : ∀ i, (w i).2 = c * (v i).2) :
    timeFirstForm α (q, s') w = c * timeFirstForm α (q, s) v := by
  rw [timeFirstForm_apply, timeFirstForm_apply]
  simp only [hw1, hw2]
  ring

/-- **A positive rescaling of the time direction preserves the time-first orientation.** -/
theorem timeFirstOrientation_map_scale (q : Q) (s s' c : ℝ) (hc : 0 < c)
    (T : TangentSpace RI (q, s) ≃ₗ[ℝ] TangentSpace RI (q, s'))
    (hT : ∀ v, T v = ((v : EuclideanSpace ℝ (Fin 3) × ℝ).1, c * (v : EuclideanSpace ℝ (Fin 3) × ℝ).2)) :
    Orientation.map (Fin 4) T
      ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation).orientation (q, s)) =
    (timeFirstOrientation (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation).orientation (q, s') := by
  set oT := (timeFirstOrientation (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation)
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace RI (q, s)) := by
    change 4 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3) × ℝ)
    simp [Module.finrank_prod]
  set b := (oT.orientation (q, s)).someBasis hcard
  have hb : b.orientation = oT.orientation (q, s) := Orientation.someBasis_orientation _ _
  have hbpos := (timeFirst_basis_iff' ρ hdet hfree (q, s) b).mp hb
  rw [← hb, ← Module.Basis.orientation_map]
  apply (timeFirst_basis_iff' ρ hdet hfree _ (b.map T)).mpr
  have hval : timeFirstForm (metricVolumeForm (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation) (q, s') (b.map T) =
      c * timeFirstForm (metricVolumeForm (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation) (q, s) b :=
    timeFirstForm_scale_time' ρ hdet hfree _ q s s' c b (b.map T)
      (fun i => by rw [Module.Basis.map_apply, hT]) (fun i => by rw [Module.Basis.map_apply, hT])
  rw [hval]
  exact mul_pos hc hbpos

/-- The derivative of `id × ψ` is `(v, s) ↦ (v, ψ'(t) s)`. -/
theorem mfderiv_prodProfile (ψ : CollarProfile) (u : Q × ℝ) {d : ℝ}
    (hd : HasDerivAt ψ.toHomeomorph d u.2) (v : TangentSpace RI u) :
    mfderiv RI RI (fun w : Q × ℝ => (w.1, ψ.toHomeomorph w.2)) u v =
      ((v : EuclideanSpace ℝ (Fin 3) × ℝ).1, d * (v : EuclideanSpace ℝ (Fin 3) × ℝ).2) := by
  have hl : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) ψ.toHomeomorph u.2
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr hd.hasFDerivAt
  have h2 : HasMFDerivAt RI 𝓘(ℝ) (fun w : Q × ℝ => ψ.toHomeomorph w.2) u
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d).comp
        (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 3) u.1) (TangentSpace 𝓘(ℝ, ℝ) u.2))) :=
    hl.comp u (hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ)) u)
  have hfst := hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ)) u
  rw [mfderiv_prodMk hfst.mdifferentiableAt h2.mdifferentiableAt, hfst.mfderiv, h2.mfderiv]
  change (v.1, (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d) v.2) = _
  simp [mul_comm]

end TimeFirst

/-! ### The collar profile diffeomorphism of an ALE manifold -/

section ALEProfile

variable {J : Type} {Γ : J → Type} [∀ j, Group (Γ j)] [∀ j, Finite (Γ j)]
  (ρ : ∀ j, Γ j →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ j a, LinearMap.det (ρ j a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ j (a : Γ j) (x : sphere (0 : E4) 1), ρ j a (x : E4) = x → a = 1)
  {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {K : Set M}
  (e : ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) × Ici (0 : ℝ))
    ≃ₜ ↥((interior K)ᶜ))
  (p : ∀ j, PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4)
    ((orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ) M ∞)
  (hsource : ∀ j, (p j).source = univ ×ˢ Ioi (0 : ℝ))
  (hp : ∀ j z t (ht : 0 < t), p j (z, t) = (e (⟨j, z⟩, ⟨t, ht.le⟩) : M))

omit [IsManifold (𝓡 4) ∞ M] in
include hsource hp in
/-- On the end chart `p_j`, the collar map is `p_j ∘ (id × ψ) ∘ p_j⁻¹`. -/
theorem collarProfileMap_eq_on_end (ψ : CollarProfile) (j : J) {y : M} (hy : y ∈ (p j).target) :
    collarProfileMap e ψ y = p j (((p j).symm y).1, ψ.toHomeomorph ((p j).symm y).2) := by
  have hs : (p j).symm y ∈ univ ×ˢ Ioi (0 : ℝ) := hsource j ▸ (p j).map_target hy
  have hs2 : (0 : ℝ) < ((p j).symm y).2 := hs.2
  have hy' : y = (e (⟨j, ((p j).symm y).1⟩, ⟨((p j).symm y).2, hs2.le⟩) : M) :=
    ((p j).right_inv hy).symm.trans (hp j ((p j).symm y).1 ((p j).symm y).2 hs.2)
  conv_lhs => rw [hy']
  rw [collarProfileMap_apply_collar, hp j _ _ (ψ.map_pos hs.2)]
  rfl

omit [IsManifold (𝓡 4) ∞ M] in
include hsource hp in
private theorem contMDiffAt_collarProfileMap_end (ψ : CollarProfile) (j : J) {x : M}
    (hx : x ∈ (p j).target) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (collarProfileMap e ψ) x := by
  have hs : (p j).symm x ∈ univ ×ˢ Ioi (0 : ℝ) := hsource j ▸ (p j).map_target hx
  have hsym : ContMDiffAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) ∞ (p j).symm x :=
    (p j).symm.contMDiffOn_toFun.contMDiffAt ((p j).open_target.mem_nhds hx)
  have hinner : ContMDiffAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) ∞
      (fun y => (((p j).symm y).1, ψ.toHomeomorph ((p j).symm y).2)) x :=
    (contMDiffAt_fst.comp x hsym).prodMk
      (ψ.contDiff.contMDiff.contMDiffAt.comp x (contMDiffAt_snd.comp x hsym))
  have hsrc : (((p j).symm x).1, ψ.toHomeomorph ((p j).symm x).2) ∈ (p j).source := by
    rw [hsource j]
    exact ⟨mem_univ _, ψ.map_pos hs.2⟩
  have hc0 := ((p j).contMDiffOn_toFun.contMDiffAt ((p j).open_source.mem_nhds hsrc)).comp x
    hinner
  have hc : ContMDiffAt (𝓡 4) (𝓡 4) ∞
      (fun y => p j (((p j).symm y).1, ψ.toHomeomorph ((p j).symm y).2)) x := hc0
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [(p j).open_target.mem_nhds hx] with y hy
  exact collarProfileMap_eq_on_end ρ hdet hfree e p hsource hp ψ j hy

omit [IsManifold (𝓡 4) ∞ M] in
include hsource hp in
/-- **The collar map is smooth.** -/
theorem contMDiff_collarProfileMap (ψ : CollarProfile) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (collarProfileMap e ψ) := by
  intro x
  by_cases hx : x ∈ collarFar e ψ.δ
  · obtain ⟨_, ⟨⟨⟨j, z⟩, t⟩, ht, rfl⟩, rfl⟩ := hx
    have ht0 : 0 < t.val := lt_of_lt_of_le ψ.δ_pos ht
    have hxe : p j (z, t.val) = (e (⟨j, z⟩, t) : M) := hp j z t.val ht0
    rw [← hxe]
    exact contMDiffAt_collarProfileMap_end ρ hdet hfree e p hsource hp ψ j
      ((p j).map_source (by rw [hsource j]; exact ⟨mem_univ _, ht0⟩))
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_collarFar e ψ.δ).isOpen_compl.mem_nhds hx] with y hy
    exact collarProfileMap_of_not_mem_far e ψ hy

/-- **The collar profile diffeomorphism** `Φ = e ∘ (id × ψ) ∘ e⁻¹` (identity on the core). -/
def collarProfileDiffeomorph (ψ : CollarProfile) : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M where
  toFun := collarProfileMap e ψ
  invFun := collarProfileMap e ψ.symm
  left_inv := collarProfileMap_symm_apply e ψ
  right_inv := collarProfileMap_apply_symm e ψ
  contMDiff_toFun := contMDiff_collarProfileMap ρ hdet hfree e p hsource hp ψ
  contMDiff_invFun := contMDiff_collarProfileMap ρ hdet hfree e p hsource hp ψ.symm

omit [IsManifold (𝓡 4) ∞ M] in
theorem collarProfileDiffeomorph_apply (ψ : CollarProfile) (x : M) :
    collarProfileDiffeomorph ρ hdet hfree e p hsource hp ψ x = collarProfileMap e ψ x := rfl

omit [IsManifold (𝓡 4) ∞ M] in
/-- **Truncations and their frontiers** are carried to truncations and frontiers. -/
theorem collarProfileDiffeomorph_truncation
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (ψ : CollarProfile) (T : ℝ) :
    collarProfileDiffeomorph ρ hdet hfree e p hsource hp ψ '' exteriorCollarTruncation e T =
        exteriorCollarTruncation e (ψ.toHomeomorph T) ∧
      collarProfileDiffeomorph ρ hdet hfree e p hsource hp ψ ''
          frontier (exteriorCollarTruncation e T) =
        frontier (exteriorCollarTruncation e (ψ.toHomeomorph T)) := by
  have himage : collarProfileDiffeomorph ρ hdet hfree e p hsource hp ψ ''
      exteriorCollarTruncation e T = exteriorCollarTruncation e (ψ.toHomeomorph T) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (collarProfileMap_mem_truncation_iff e hzero ψ T x).mpr hx
    · intro hy
      refine ⟨collarProfileMap e ψ.symm y, ?_, collarProfileMap_apply_symm e ψ y⟩
      rw [← collarProfileMap_mem_truncation_iff e hzero ψ T, collarProfileMap_apply_symm]
      exact hy
  refine ⟨himage, ?_⟩
  have h1 := (collarProfileDiffeomorph ρ hdet hfree e p hsource hp ψ).toHomeomorph.image_frontier
    (exteriorCollarTruncation e T)
  have h2 : (collarProfileDiffeomorph ρ hdet hfree e p hsource hp ψ).toHomeomorph ''
      exteriorCollarTruncation e T = exteriorCollarTruncation e (ψ.toHomeomorph T) := himage
  rw [h2] at h1
  exact h1

private theorem orientation_map_of_eq_self (o : ManifoldOrientation (𝓡 4) M 4) {x y : M}
    (hxy : y = x) (D : TangentSpace (𝓡 4) x ≃ₗ[ℝ] TangentSpace (𝓡 4) y) (hD : ∀ v, D v = v) :
    Orientation.map (Fin 4) D (o.orientation x) = o.orientation y := by
  subst hxy
  have h : D = LinearEquiv.refl ℝ _ := LinearEquiv.ext hD
  rw [h, Orientation.map_refl]
  rfl

private theorem orientation_transport {V : Type*} [AddCommGroup V] [Module ℝ V]
    (o : ManifoldOrientation (𝓡 4) M 4) {y y' : M} (h : y = y')
    (D : V ≃ₗ[ℝ] TangentSpace (𝓡 4) y) (D' : V ≃ₗ[ℝ] TangentSpace (𝓡 4) y')
    (hD : ∀ v, D v = D' v) (a : Orientation ℝ V (Fin 4))
    (h' : Orientation.map (Fin 4) D' a = o.orientation y') :
    Orientation.map (Fin 4) D a = o.orientation y := by
  subst h
  have hDD : D = D' := LinearEquiv.ext hD
  rw [hDD]
  exact h'

/-- **The collar profile diffeomorphism preserves the orientation** `o`, whenever every end
chart carries the time-first product orientation to `o` (the ALE hypothesis `hpos`). -/
theorem collarProfileDiffeomorph_orientation (o : ManifoldOrientation (𝓡 4) M 4)
    (hpos : ∀ j z t (ht : 0 < t), Orientation.map (Fin 4)
      (((p j).isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (by rw [hsource]; exact ⟨mem_univ _, ht⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
          (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation).orientation
            (z, t)) =
          o.orientation (p j (z, t)))
    (ψ : CollarProfile) (x : M) :
    Orientation.map (Fin 4)
      ((collarProfileDiffeomorph ρ hdet hfree e p hsource hp ψ).mfderivToContinuousLinearEquiv
        (by simp) x).toLinearEquiv (o.orientation x) =
      o.orientation (collarProfileDiffeomorph ρ hdet hfree e p hsource hp ψ x) := by
  by_cases hx : x ∈ collarFar e ψ.δ
  · obtain ⟨_, ⟨⟨⟨j, z⟩, t⟩, ht, rfl⟩, rfl⟩ := hx
    have ht0 : 0 < t.val := lt_of_lt_of_le ψ.δ_pos ht
    have hxe : p j (z, t.val) = (e (⟨j, z⟩, t) : M) := hp j z t.val ht0
    rw [← hxe]
    set Φ := collarProfileDiffeomorph ρ hdet hfree e p hsource hp ψ
    let Ψ := (Diffeomorph.refl (𝓡 3)
      (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier ∞).prodCongr
        ψ.toDiffeomorph
    have hw : ((z, t.val) : _ × ℝ) ∈ (p j).source := by
      rw [hsource j]; exact ⟨mem_univ _, ht0⟩
    have hw' : ((z, ψ.toHomeomorph t.val) : _ × ℝ) ∈ (p j).source := by
      rw [hsource j]; exact ⟨mem_univ _, ψ.map_pos ht0⟩
    obtain ⟨d, hd, hder⟩ := ψ.hasDerivAt_pos t.val
    have hA := hpos j z t.val ht0
    have hB := hpos j z (ψ.toHomeomorph t.val) (ψ.map_pos ht0)
    have hΦp : Φ (p j (z, t.val)) = p j (z, ψ.toHomeomorph t.val) := by
      have hl : (p j).symm.toPartialEquiv ((p j).toPartialEquiv (z, t.val)) = (z, t.val) :=
        (p j).left_inv hw
      rw [collarProfileDiffeomorph_apply, collarProfileMap_eq_on_end ρ hdet hfree e p hsource hp ψ j
        ((p j).map_source hw), hl]
    have hcomp : (Φ ∘ p j) =ᶠ[𝓝 (z, t.val)] (p j ∘ Ψ) := by
      filter_upwards [(p j).open_source.mem_nhds hw] with u hu
      have hu' : u ∈ univ ×ˢ Ioi (0 : ℝ) := hsource j ▸ hu
      change collarProfileMap e ψ (p j u) = p j (u.1, ψ.toHomeomorph u.2)
      have hl : (p j).symm.toPartialEquiv ((p j).toPartialEquiv u) = u := (p j).left_inv hu
      rw [collarProfileMap_eq_on_end ρ hdet hfree e p hsource hp ψ j ((p j).map_source hu), hl]
    have hΦd : MDifferentiableAt (𝓡 4) (𝓡 4) Φ (p j (z, t.val)) :=
      Φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hpd : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (p j) (z, t.val) :=
      ((p j).contMDiffOn_toFun.contMDiffAt ((p j).open_source.mem_nhds hw)).mdifferentiableAt
        (by simp)
    have hpd' : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (p j) (Ψ (z, t.val)) :=
      ((p j).contMDiffOn_toFun.contMDiffAt ((p j).open_source.mem_nhds hw')).mdifferentiableAt
        (by simp)
    have hΨd : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ)) Ψ (z, t.val) :=
      Ψ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    set Dp := (((p j).isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        hw).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
    set Dp' := (((p j).isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        hw').mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
    set DΨ := (Ψ.mfderivToContinuousLinearEquiv (by simp) (z, t.val)).toLinearEquiv
    have hDΨ : ∀ v, DΨ v = ((v : EuclideanSpace ℝ (Fin 3) × ℝ).1,
        d * (v : EuclideanSpace ℝ (Fin 3) × ℝ).2) := fun v =>
      mfderiv_prodProfile (ρ j) (hdet j) (hfree j) ψ (z, t.val) hder v
    have hTF := timeFirstOrientation_map_scale (ρ j) (hdet j) (hfree j) z t.val
      (ψ.toHomeomorph t.val) d hd DΨ hDΨ
    rw [← hA, ← orientation_map_trans_fin]
    refine orientation_transport o hΦp _ (DΨ.trans Dp') (fun v => ?_) _ ?_
    · change mfderiv (𝓡 4) (𝓡 4) Φ (p j (z, t.val))
          (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (p j) (z, t.val) v) =
        mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (p j) (Ψ (z, t.val))
          (mfderiv ((𝓡 3).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ)) Ψ (z, t.val) v)
      have hc1 : HasMFDerivAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (p j ∘ Ψ) (z, t.val)
          ((mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (p j) (Ψ (z, t.val))).comp
            (mfderiv ((𝓡 3).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ)) Ψ (z, t.val))) :=
        hpd'.hasMFDerivAt.comp (z, t.val) hΨd.hasMFDerivAt
      have hc2 : HasMFDerivAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Φ ∘ p j) (z, t.val)
          ((mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (p j) (Ψ (z, t.val))).comp
            (mfderiv ((𝓡 3).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ)) Ψ (z, t.val))) :=
        hc1.congr_of_eventuallyEq hcomp
      rw [← mfderiv_comp_apply (z, t.val) hΦd hpd, hc2.mfderiv]
      rfl
    · exact (orientation_map_trans_fin DΨ Dp' _).trans
        ((congrArg (Orientation.map (Fin 4) Dp') hTF).trans hB)
  · have hΦx : collarProfileDiffeomorph ρ hdet hfree e p hsource hp ψ x = x :=
      collarProfileMap_of_not_mem_far e ψ hx
    have hev : (collarProfileDiffeomorph ρ hdet hfree e p hsource hp ψ : M → M) =ᶠ[𝓝 x] id := by
      filter_upwards [(isClosed_collarFar e ψ.δ).isOpen_compl.mem_nhds hx] with y hy
      exact collarProfileMap_of_not_mem_far e ψ hy
    refine orientation_map_of_eq_self o hΦx _ (fun v => ?_)
    change mfderiv (𝓡 4) (𝓡 4) (collarProfileDiffeomorph ρ hdet hfree e p hsource hp ψ) x v = v
    rw [hev.mfderiv_eq, mfderiv_id]
    rfl

include hp in
/-- **E05: the smooth, orientation-preserving collar shift.** For `T, T' > 0` there is a
diffeomorphism `Φ` of `M` that is the identity on the core `K` and near it, carries `K_T` onto
`K_{T'}` and `∂K_T` onto `∂K_{T'}`, acts on the collar as `e(z, t) ↦ e(z, ψ t)` for a collar
profile `ψ`, and preserves the orientation `o`. -/
theorem exists_collarShift_diffeomorph (o : ManifoldOrientation (𝓡 4) M 4)
    (hpos : ∀ j z t (ht : 0 < t), Orientation.map (Fin 4)
      (((p j).isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (by rw [hsource]; exact ⟨mem_univ _, ht⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
          (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation).orientation
            (z, t)) =
          o.orientation (p j (z, t)))
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') :
    ∃ (ψ : CollarProfile) (Φ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M),
      ψ.δ < min T T' ∧ ψ.toHomeomorph T = T' ∧
      (∀ q, Φ (e q : M) = e (collarProfileCoord ψ q)) ∧
      (∀ x ∈ K, Φ x = x) ∧
      Φ '' exteriorCollarTruncation e T = exteriorCollarTruncation e T' ∧
      Φ '' frontier (exteriorCollarTruncation e T) = frontier (exteriorCollarTruncation e T') ∧
      ∀ x, Orientation.map (Fin 4) (Φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
        (o.orientation x) = o.orientation (Φ x) := by
  obtain ⟨ψ, hδ, hψT⟩ := exists_collarProfile hT hT'
  have htr := collarProfileDiffeomorph_truncation ρ hdet hfree e p hsource hp hzero ψ T
  rw [hψT] at htr
  exact ⟨ψ, collarProfileDiffeomorph ρ hdet hfree e p hsource hp ψ, hδ, hψT,
    fun q => collarProfileMap_apply_collar e ψ q,
    fun x hx => collarProfileMap_of_mem_core e hzero ψ hx, htr.1, htr.2,
    collarProfileDiffeomorph_orientation ρ hdet hfree e p hsource hp o hpos ψ⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- **The profile shift of truncations** `K_T ≃ₜ K_{ψ T}` (restriction of `Φ`). -/
def truncationProfileShift
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (ψ : CollarProfile) (T : ℝ) :
    exteriorCollarTruncation e T ≃ₜ exteriorCollarTruncation e (ψ.toHomeomorph T) :=
  ((collarProfileDiffeomorph ρ hdet hfree e p hsource hp ψ).toHomeomorph.image
    (exteriorCollarTruncation e T)).trans
    (Homeomorph.setCongr (collarProfileDiffeomorph_truncation ρ hdet hfree e p hsource hp hzero
      ψ T).1)

omit [IsManifold (𝓡 4) ∞ M] in
theorem truncationProfileShift_apply
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (ψ : CollarProfile) (T : ℝ) (x : exteriorCollarTruncation e T) :
    (truncationProfileShift ρ hdet hfree e p hsource hp hzero ψ T x : M) =
      collarProfileMap e ψ x := rfl

omit [IsManifold (𝓡 4) ∞ M] in
/-- **The profile shift is a homeomorphism of pairs** `(K_T, ∂K_T) ≃ (K_{ψ T}, ∂K_{ψ T})`. -/
theorem truncationProfileShift_image_boundary (hK : IsClosed K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (ψ : CollarProfile) {T : ℝ} (hT : 0 < T) :
    truncationProfileShift ρ hdet hfree e p hsource hp hzero ψ T '' truncationBoundary e T =
      truncationBoundary e (ψ.toHomeomorph T) := by
  have hfr := (collarProfileDiffeomorph_truncation ρ hdet hfree e p hsource hp hzero ψ T).2
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (truncationProfileShift ρ hdet hfree e p hsource hp hzero ψ T x : M) ∈
      frontier (exteriorCollarTruncation e (ψ.toHomeomorph T))
    rw [← hfr]
    exact ⟨x, hx, rfl⟩
  · intro hy
    have hy' : (y : M) ∈ frontier (exteriorCollarTruncation e (ψ.toHomeomorph T)) := hy
    rw [← hfr] at hy'
    obtain ⟨x0, hx0, hx0y⟩ := hy'
    have hmem : x0 ∈ exteriorCollarTruncation e T :=
      (isClosed_exteriorCollarTruncation hK e hzero hT.le).frontier_subset hx0
    exact ⟨⟨x0, hmem⟩, hx0, Subtype.ext hx0y⟩

omit [IsManifold (𝓡 4) ∞ M] in
open IndexTheory.DeRham DifferentialGeometry.Topology.SingularPair in
/-- **Stability of the positive index under the smooth profile shift**, for any relative class
`c` of `(K_T, ∂K_T)` in degree `2k` and its pushforward by `Φ`. -/
theorem sigPos_truncationProfileShift (hK : IsClosed K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (ψ : CollarProfile) {T : ℝ} (hT : 0 < T) (k : ℕ)
    (c : (pair (TopCat.of (exteriorCollarTruncation e T)) (truncationBoundary e T)).homology
      (C := ModuleCat.{0} ℝ) (ModuleCat.of ℝ (ULift.{0} ℝ)) (2 * k)) :
    sigPos (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing
        (pair (TopCat.of (exteriorCollarTruncation e (ψ.toHomeomorph T)))
          (truncationBoundary e (ψ.toHomeomorph T))) k
        (SSetPair.homologyMap (pairIsoOfHomeomorph
          (truncationProfileShift ρ hdet hfree e p hsource hp hzero ψ T)
          (truncationProfileShift_image_boundary ρ hdet hfree e p hsource hp hK hzero ψ hT)).hom
          (ModuleCat.of ℝ (ULift.{0} ℝ)) (2 * k) c))) =
      sigPos (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing
        (pair (TopCat.of (exteriorCollarTruncation e T)) (truncationBoundary e T)) k c)) :=
  sigPos_ssetImageCupPairing_homeomorph _ _ k c

omit [IsManifold (𝓡 4) ∞ M] in
open IndexTheory.DeRham DifferentialGeometry.Topology.SingularPair in
/-- **Stability of the negative index under the smooth profile shift.** -/
theorem sigNeg_truncationProfileShift (hK : IsClosed K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (ψ : CollarProfile) {T : ℝ} (hT : 0 < T) (k : ℕ)
    (c : (pair (TopCat.of (exteriorCollarTruncation e T)) (truncationBoundary e T)).homology
      (C := ModuleCat.{0} ℝ) (ModuleCat.of ℝ (ULift.{0} ℝ)) (2 * k)) :
    sigNeg (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing
        (pair (TopCat.of (exteriorCollarTruncation e (ψ.toHomeomorph T)))
          (truncationBoundary e (ψ.toHomeomorph T))) k
        (SSetPair.homologyMap (pairIsoOfHomeomorph
          (truncationProfileShift ρ hdet hfree e p hsource hp hzero ψ T)
          (truncationProfileShift_image_boundary ρ hdet hfree e p hsource hp hK hzero ψ hT)).hom
          (ModuleCat.of ℝ (ULift.{0} ℝ)) (2 * k) c))) =
      sigNeg (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing
        (pair (TopCat.of (exteriorCollarTruncation e T)) (truncationBoundary e T)) k c)) :=
  sigNeg_ssetImageCupPairing_homeomorph _ _ k c

end ALEProfile

end IndexTheory
