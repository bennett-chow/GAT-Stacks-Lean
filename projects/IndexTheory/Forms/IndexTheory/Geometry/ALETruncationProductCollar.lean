import IndexTheory.Geometry.ALEConformalCollarMetric
import IndexTheory.Topology.ExteriorCollarFrontier

/-!
# Product collar at the boundary of ALE truncations

The frontier of the truncation `K_T` is the disjoint union of smooth closed embeddings of the
round space forms `S³/Γ_j`. The log charts `Ξ_j(z, s) = p_j(z, eˢ - R₀ j)` are local
diffeomorphisms that carry the product metric `ds² + g_round` isometrically to the conformal
collar metric `ĝ_R` for `s ≥ log 4R`, carry the time-first orientation to `o`, have `∂_s`
pointing out of `K_T`, and restrict to the boundary embeddings at `s = log(T + R₀ j)`. Hence
`K_T` with `ĝ_R` is a compact oriented Riemannian manifold with boundary whose boundary has an
exact round product collar. Compatibility with the charts of a smooth boundary atlas is not
proved here.
-/
/-!
# The boundary geometry of the ALE truncations for the conformal collar metric

For the conformal collar metric `ĝ_R` and a truncation `K_T` (collar parameter `t ≤ T`):

* **Boundary.** `∂K_T = ⊔_j ι_j(S³/Γ_j)` with `ι_j(z) = p_j(z, T)` a smooth closed embedding of
  the quotient `orthogonalSphereQuotientManifold`; the end log coordinates send `ι_j(z)` to
  `(z, log (T + R₀ j))` and their first component is a smooth left inverse of `ι_j`.
* **Product collar.** The end log chart `Ξ_j(z, s) = p_j(z, e^s − R₀ j)` is, for `s ≥ log 4R`,
  an isometry from `(S³/Γ_j × ℝ, g_round + ds²)` to `(M, ĝ_R)`; it carries the time-first
  orientation to `o`, and `Ξ_j(z, s) ∈ K_T ↔ s ≤ log (T + R₀ j)`, so `∂_s` is the outward normal.
-/

noncomputable section

open Set Filter Manifold Module Metric DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ### Orientation of the inverse log shift -/

section TimeFirst

local notation "RI" => (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ))
variable {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : sphere (0 : E4) 1, ρ a (x : E4) = x → a = 1)
local notation "Q" => (Topology.ClosedOrientedManifold.Carrier
  (Topology.ConnectedClosedOrientedManifold.toClosedOrientedManifold
    (orthogonalSphereQuotientManifold ρ hdet hfree)))

private theorem timeFirst_basis_iff₂ (p : Q × ℝ)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace RI p)) :
    b.orientation = (timeFirstOrientation (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation).orientation p ↔
    0 < timeFirstForm (metricVolumeForm (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation) p b := by
  unfold timeFirstOrientation
  exact DifferentialForm.basis_orientation_eq_iff _ _ _ p b

private theorem timeFirstForm_scale_time₂ (α : DifferentialForm (𝓡 3) Q 3) (q : Q)
    (s s' c : ℝ) (v : Fin 4 → TangentSpace RI (q, s)) (w : Fin 4 → TangentSpace RI (q, s'))
    (hw1 : ∀ i, (w i).1 = (v i).1) (hw2 : ∀ i, (w i).2 = c * (v i).2) :
    timeFirstForm α (q, s') w = c * timeFirstForm α (q, s) v := by
  rw [timeFirstForm_apply, timeFirstForm_apply]
  simp only [hw1, hw2]
  ring

private theorem timeFirstOrientation_map_scale₂ (q : Q) (s s' c : ℝ) (hc : 0 < c)
    (T : TangentSpace RI (q, s) ≃ₗ[ℝ] TangentSpace RI (q, s'))
    (hT : ∀ v, T v = ((v : EuclideanSpace ℝ (Fin 3) × ℝ).1,
      c * (v : EuclideanSpace ℝ (Fin 3) × ℝ).2)) :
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
  have hbpos := (timeFirst_basis_iff₂ ρ hdet hfree (q, s) b).mp hb
  rw [← hb, ← Module.Basis.orientation_map]
  apply (timeFirst_basis_iff₂ ρ hdet hfree _ (b.map T)).mpr
  have hval : timeFirstForm (metricVolumeForm (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation) (q, s') (b.map T) =
      c * timeFirstForm (metricVolumeForm (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation) (q, s) b :=
    timeFirstForm_scale_time₂ ρ hdet hfree _ q s s' c b (b.map T)
      (fun i => by rw [Module.Basis.map_apply, hT]) (fun i => by rw [Module.Basis.map_apply, hT])
  rw [hval]
  exact mul_pos hc hbpos

/-- The derivative of the inverse log shift `(q, s) ↦ (q, e^s − R₀)` is `(v, σ) ↦ (v, e^s σ)`. -/
theorem mfderiv_logShift_symm (R₀ : ℝ) (u : Q × ℝ) (v : TangentSpace RI u) :
    mfderiv RI RI (logShiftPartialDiffeomorph ρ hdet hfree R₀).symm u v =
      ((v : EuclideanSpace ℝ (Fin 3) × ℝ).1,
        Real.exp u.2 * (v : EuclideanSpace ℝ (Fin 3) × ℝ).2) := by
  have hd : HasDerivAt (fun s : ℝ => Real.exp s - R₀) (Real.exp u.2) u.2 :=
    (Real.hasDerivAt_exp u.2).sub_const R₀
  have hl : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => Real.exp s - R₀) u.2
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp u.2)) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr hd.hasFDerivAt
  have h2 : HasMFDerivAt RI 𝓘(ℝ) (fun w : Q × ℝ => Real.exp w.2 - R₀) u
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp u.2)).comp
        (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 3) u.1) (TangentSpace 𝓘(ℝ, ℝ) u.2))) :=
    hl.comp u (hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ)) u)
  have hfst := hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ)) u
  change mfderiv RI RI (fun w : Q × ℝ => (w.1, Real.exp w.2 - R₀)) u v = _
  rw [mfderiv_prodMk hfst.mdifferentiableAt h2.mdifferentiableAt, hfst.mfderiv, h2.mfderiv]
  change (v.1, (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp u.2)) v.2) = _
  simp [mul_comm]

/-- **The inverse log shift preserves the time-first orientation.** -/
theorem logShift_symm_positive (R₀ : ℝ) (u : Q × ℝ) :
    Orientation.map (Fin 4)
      (((logShiftPartialDiffeomorph ρ hdet hfree R₀).symm.isLocalDiffeomorphAt RI RI ∞
        (mem_univ u)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation).orientation u) =
    (timeFirstOrientation (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation).orientation
      ((logShiftPartialDiffeomorph ρ hdet hfree R₀).symm u) :=
  timeFirstOrientation_map_scale₂ ρ hdet hfree u.1 u.2 (Real.exp u.2 - R₀) (Real.exp u.2)
    (Real.exp_pos _) _ (fun v => mfderiv_logShift_symm ρ hdet hfree R₀ u v)

end TimeFirst

private theorem positive_comp_at₂
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {K : ModelWithCorners ℝ G H''}
    {A B C : Type*} [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace B] [ChartedSpace H' B] [TopologicalSpace C] [ChartedSpace H'' C]
    [IsManifold I ∞ A] [IsManifold J ∞ B] [IsManifold K ∞ C]
    {n : ℕ} {f : A → B} {g : B → C} {x : A}
    (hf : IsLocalDiffeomorphAt I J ∞ f x) (hg : IsLocalDiffeomorphAt J K ∞ g (f x))
    (oA : ManifoldOrientation I A n) (oB : ManifoldOrientation J B n)
    (oC : ManifoldOrientation K C n)
    (hfo : Orientation.map (Fin n) (hf.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      (oA.orientation x) = oB.orientation (f x))
    (hgo : Orientation.map (Fin n) (hg.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      (oB.orientation (f x)) = oC.orientation (g (f x))) :
    Orientation.map (Fin n) ((hf.comp K C hg).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      (oA.orientation x) = oC.orientation (g (f x)) := by
  have hd : ((hf.comp K C hg).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv =
      (hf.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.trans
        (hg.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    exact mfderiv_comp_apply x (hg.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)) v
  rw [hd, orientation_map_trans_fin, hfo, hgo]

/-! ### Boundary components and the end log chart -/

section ALEBoundary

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

/-- **The boundary component `j` of `K_T`**: `ι_j(z) = p_j(z, T)`. -/
def aleBoundaryEmbedding (T : ℝ) (j : J)
    (z : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) : M :=
  p j (z, T)

/-- **The end log chart** `Ξ_j(z, s) = p_j(z, e^s − R₀ j)`, the inverse of the end log
coordinates. -/
def aleEndLogChart (j : J)
    (w : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ) : M :=
  p j ((logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j)).symm w)

omit [Fintype J] [IsManifold (𝓡 4) ∞ M] [T2Space M] in
theorem aleEndLogChart_apply (j : J)
    (w : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ) :
    aleEndLogChart ρ hdet hfree R₀ p j w = p j (w.1, Real.exp w.2 - R₀ j) := rfl

omit [Fintype J] [IsManifold (𝓡 4) ∞ M] [T2Space M] in
include hsource in
private theorem logShift_symm_mem_source (j : J)
    {w : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ}
    (hw : R₀ j < Real.exp w.2) :
    (logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j)).symm w ∈ (p j).source := by
  rw [hsource j]
  refine ⟨mem_univ _, ?_⟩
  change 0 < Real.exp w.2 - R₀ j
  linarith

omit [Fintype J] [IsManifold (𝓡 4) ∞ M] [T2Space M] in
include hsource in
/-- The end log coordinates invert the end log chart. -/
theorem aleEndLogCoordinates_aleEndLogChart (j : J)
    {w : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ}
    (hw : R₀ j < Real.exp w.2) :
    aleEndLogCoordinates ρ hdet hfree R₀ p j (aleEndLogChart ρ hdet hfree R₀ p j w) = w := by
  have hl := (p j).left_inv (logShift_symm_mem_source ρ hdet hfree R₀ p hsource j hw)
  unfold aleEndLogCoordinates aleEndLogChart
  exact (congrArg (⇑(logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j))) hl).trans
    ((logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j)).right_inv (mem_univ w))

omit [Fintype J] [IsManifold (𝓡 4) ∞ M] [T2Space M] in
include hsource in
/-- The end log chart is a local diffeomorphism where `e^s > R₀ j`. -/
theorem aleEndLogChart_isLocalDiffeomorphAt (j : J)
    {w : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ}
    (hw : R₀ j < Real.exp w.2) :
    IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞ (aleEndLogChart ρ hdet hfree R₀ p j) w :=
  ((logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j)).symm.isLocalDiffeomorphAt
    ((𝓡 3).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ)) ∞ (mem_univ w)).comp (𝓡 4) M
    ((p j).isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
      (logShift_symm_mem_source ρ hdet hfree R₀ p hsource j hw))

include hsource hp in
/-- **Exact product collar.** For `s ≥ log 4R` the end log chart is an isometry from
`(S³/Γ_j × ℝ, g_round + ds²)` to `(M, ĝ_R)`. -/
theorem aleEndLogChart_isometry {R : ℝ} (hR0 : 0 < R) (hR : ∀ j, R₀ j < R) (j : J)
    {w : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ}
    (hw : 4 * R ≤ Real.exp w.2) (v v' : EuclideanSpace ℝ (Fin 3) × ℝ) :
    (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R).inner
        (aleEndLogChart ρ hdet hfree R₀ p j w)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (aleEndLogChart ρ hdet hfree R₀ p j) w v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (aleEndLogChart ρ hdet hfree R₀ p j) w v') =
      ((orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j)).prod
        (euclideanMetric (E := ℝ))).inner w v v' := by
  have hRj : R₀ j < Real.exp w.2 := by linarith [hR j]
  have hsrc := logShift_symm_mem_source ρ hdet hfree R₀ p hsource j hRj
  have hy : aleEndLogChart ρ hdet hfree R₀ p j w ∈ aleEnd ρ hdet hfree p j :=
    (p j).map_source hsrc
  have hl : (p j).symm.toPartialEquiv ((p j).toPartialEquiv
      ((logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j)).symm w)) =
      (logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j)).symm w := (p j).left_inv hsrc
  have hr : 4 * R ≤ ((p j).symm (aleEndLogChart ρ hdet hfree R₀ p j w)).2 + R₀ j := by
    have h2 : ((p j).symm (aleEndLogChart ρ hdet hfree R₀ p j w)).2 = Real.exp w.2 - R₀ j :=
      congrArg Prod.snd hl
    rw [h2]
    linarith
  rw [aleConformalCollarMetric_eq_product ρ hdet hfree R₀ hR₀ e p hsource hp g hR0 hR j hy hr]
  have hFΞ := aleEndLogCoordinates_aleEndLogChart ρ hdet hfree R₀ p hsource j hRj
  -- differentiability of the log coordinates at `Ξ w`
  have hs : (p j).symm (aleEndLogChart ρ hdet hfree R₀ p j w) ∈ univ ×ˢ Ioi (0 : ℝ) :=
    hsource j ▸ (p j).map_target hy
  have h1 : MDifferentiableAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) (p j).symm
      (aleEndLogChart ρ hdet hfree R₀ p j w) :=
    ((p j).symm.contMDiffOn_toFun.contMDiffAt ((p j).open_target.mem_nhds hy)).mdifferentiableAt
      (by simp)
  have hmem : (p j).symm (aleEndLogChart ρ hdet hfree R₀ p j w) ∈
      (logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j)).source := by
    refine ⟨mem_univ _, ?_⟩
    have h0 : 0 < ((p j).symm (aleEndLogChart ρ hdet hfree R₀ p j w)).2 := hs.2
    change -R₀ j < _
    linarith [hR₀ j]
  have h2 : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ))
      (logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j))
      ((p j).symm (aleEndLogChart ρ hdet hfree R₀ p j w)) :=
    ((logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j)).contMDiffOn_toFun.contMDiffAt
      ((logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j)).open_source.mem_nhds
        hmem)).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) (aleEndLogCoordinates ρ hdet hfree R₀ p j)
      (aleEndLogChart ρ hdet hfree R₀ p j w) := h2.comp _ h1
  have hΞ : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (aleEndLogChart ρ hdet hfree R₀ p j) w :=
    (aleEndLogChart_isLocalDiffeomorphAt ρ hdet hfree R₀ p hsource j hRj).mdifferentiableAt
      (by simp)
  have hev : (aleEndLogCoordinates ρ hdet hfree R₀ p j ∘ aleEndLogChart ρ hdet hfree R₀ p j)
      =ᶠ[𝓝 w] id := by
    filter_upwards [(isOpen_lt continuous_const (Real.continuous_exp.comp continuous_snd)).mem_nhds
      hRj] with u hu
    exact aleEndLogCoordinates_aleEndLogChart ρ hdet hfree R₀ p hsource j hu
  have hd : ∀ u : EuclideanSpace ℝ (Fin 3) × ℝ,
      mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) (aleEndLogCoordinates ρ hdet hfree R₀ p j)
        (aleEndLogChart ρ hdet hfree R₀ p j w)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (aleEndLogChart ρ hdet hfree R₀ p j) w u) = u := by
    intro u
    have hc1 : HasMFDerivAt ((𝓡 3).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ)) id w
        (ContinuousLinearMap.id ℝ _) := hasMFDerivAt_id w
    have hc2 : HasMFDerivAt ((𝓡 3).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ))
        (aleEndLogCoordinates ρ hdet hfree R₀ p j ∘ aleEndLogChart ρ hdet hfree R₀ p j) w
        (ContinuousLinearMap.id ℝ _) := hc1.congr_of_eventuallyEq hev
    exact (mfderiv_comp_apply w hF hΞ u).symm.trans (congrArg (fun L => L u) hc2.mfderiv)
  rw [hd, hd]
  have key : ∀ a, a = w → ((orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j)).prod
      (euclideanMetric (E := ℝ))).inner a v v' =
      ((orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j)).prod
        (euclideanMetric (E := ℝ))).inner w v v' := by
    rintro a rfl
    rfl
  exact key _ hFΞ

include hsource in
omit [Fintype J] [T2Space M] in
/-- **Orientation of the collar.** The end log chart carries the time-first orientation of
`S³/Γ_j × ℝ` to `o` (under the ALE orientation hypothesis `hpos`). -/
theorem aleEndLogChart_orientation (o : ManifoldOrientation (𝓡 4) M 4)
    (hpos : ∀ j z t (ht : 0 < t), Orientation.map (Fin 4)
      (((p j).isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (by rw [hsource]; exact ⟨mem_univ _, ht⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
          (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation).orientation
            (z, t)) =
          o.orientation (p j (z, t)))
    (j : J) {w : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ}
    (hw : R₀ j < Real.exp w.2) :
    Orientation.map (Fin 4)
      ((aleEndLogChart_isLocalDiffeomorphAt ρ hdet hfree R₀ p hsource j
        hw).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
        (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation).orientation w) =
      o.orientation (aleEndLogChart ρ hdet hfree R₀ p j w) := by
  have ht : 0 < Real.exp w.2 - R₀ j := by linarith
  exact positive_comp_at₂ _ _ _ _ _
    (logShift_symm_positive (ρ j) (hdet j) (hfree j) (R₀ j) w)
    (hpos j w.1 (Real.exp w.2 - R₀ j) ht)

include hp in
omit [Fintype J] [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- **Outward normal.** In the collar, `Ξ_j(z, s) ∈ K_T ↔ s ≤ log (T + R₀ j)`: increasing `s`
leaves `K_T`, so `∂_s` is the outward normal. -/
theorem aleEndLogChart_mem_truncation_iff
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (j : J) {T : ℝ} (hT : 0 < T + R₀ j)
    {w : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ}
    (hw : R₀ j < Real.exp w.2) :
    aleEndLogChart ρ hdet hfree R₀ p j w ∈ exteriorCollarTruncation e T ↔
      w.2 ≤ Real.log (T + R₀ j) := by
  have ht : 0 < Real.exp w.2 - R₀ j := by linarith
  have hx : aleEndLogChart ρ hdet hfree R₀ p j w =
      (e (⟨j, w.1⟩, ⟨Real.exp w.2 - R₀ j, ht.le⟩) : M) := hp j w.1 _ ht
  have hnK : aleEndLogChart ρ hdet hfree R₀ p j w ∉ K := by
    intro hK
    rw [hx] at hK
    have h0 := hzero _ hK
    rw [e.symm_apply_apply] at h0
    exact (ne_of_gt ht) h0
  rw [Real.le_log_iff_exp_le hT]
  unfold exteriorCollarTruncation
  constructor
  · rintro (h | ⟨q, hq, heq⟩)
    · exact absurd h hnK
    · rw [hx] at heq
      have hqq := e.injective (Subtype.ext heq)
      rw [hqq] at hq
      change Real.exp w.2 - R₀ j ≤ T at hq
      linarith
  · intro h
    refine Or.inr ⟨(⟨j, w.1⟩, ⟨Real.exp w.2 - R₀ j, ht.le⟩), ?_, hx.symm⟩
    change Real.exp w.2 - R₀ j ≤ T
    linarith

omit [Fintype J] [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- The end log chart at `s = log (T + R₀ j)` is the boundary embedding. -/
theorem aleEndLogChart_log (j : J) {T : ℝ} (hT : 0 < T + R₀ j)
    (z : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) :
    aleEndLogChart ρ hdet hfree R₀ p j (z, Real.log (T + R₀ j)) =
      aleBoundaryEmbedding ρ hdet hfree p T j z := by
  rw [aleEndLogChart_apply, Real.exp_log hT, add_sub_cancel_right]
  rfl

include hp in
omit [Fintype J] [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- **The boundary of `K_T` is `⊔_j ι_j(S³/Γ_j)`.** -/
theorem frontier_truncation_eq_iUnion (hK : IsClosed K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0) {T : ℝ} (hT : 0 < T) :
    frontier (exteriorCollarTruncation e T) =
      ⋃ j, range (aleBoundaryEmbedding ρ hdet hfree p T j) := by
  rw [frontier_exteriorCollarTruncation hK e hzero hT]
  ext x
  simp only [mem_range, mem_iUnion]
  constructor
  · rintro ⟨⟨j, z⟩, rfl⟩
    exact ⟨j, z, hp j z T hT⟩
  · rintro ⟨j, z, rfl⟩
    exact ⟨⟨j, z⟩, (hp j z T hT).symm⟩

include hp in
omit [Fintype J] [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- The boundary components are pairwise disjoint. -/
theorem aleBoundaryEmbedding_disjoint {T : ℝ} (hT : 0 < T) {i j : J} (hij : i ≠ j) :
    Disjoint (range (aleBoundaryEmbedding ρ hdet hfree p T i))
      (range (aleBoundaryEmbedding ρ hdet hfree p T j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
  have h1 := hp i z T hT
  have h2 := hp j z' T hT
  have := e.injective (Subtype.ext (h2.symm.trans (hz'.trans h1)))
  exact hij (congrArg (fun w => w.1.1) this).symm

include hsource in
omit [Fintype J] [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- `ι_j` is smooth. -/
theorem contMDiff_aleBoundaryEmbedding {T : ℝ} (hT : 0 < T) (j : J) :
    ContMDiff (𝓡 3) (𝓡 4) ∞ (aleBoundaryEmbedding ρ hdet hfree p T j) := by
  intro z
  have hsrc : ((z, T) : _ × ℝ) ∈ (p j).source := by rw [hsource j]; exact ⟨mem_univ _, hT⟩
  have h := ((p j).contMDiffOn_toFun.contMDiffAt ((p j).open_source.mem_nhds hsrc)).comp z
    (contMDiffAt_id.prodMk contMDiffAt_const :
      ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ)) ∞ (fun z' => (z', T)) z)
  exact h

include hsource in
omit [Fintype J] [IsManifold (𝓡 4) ∞ M] in
/-- **`ι_j` is a closed embedding** of the compact quotient `S³/Γ_j` onto the boundary
component, with the first end log coordinate as left inverse. -/
theorem isClosedEmbedding_aleBoundaryEmbedding {T : ℝ} (hT : 0 < T) (j : J) :
    Topology.IsClosedEmbedding (aleBoundaryEmbedding ρ hdet hfree p T j) ∧
      ∀ z, aleEndLogCoordinates ρ hdet hfree R₀ p j (aleBoundaryEmbedding ρ hdet hfree p T j z) =
        (z, Real.log (T + R₀ j)) := by
  have hsrc : ∀ z : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier,
      ((z, T) : _ × ℝ) ∈ (p j).source := fun z => by
    rw [hsource j]; exact ⟨mem_univ _, hT⟩
  have hinv : ∀ z, aleEndLogCoordinates ρ hdet hfree R₀ p j
      (aleBoundaryEmbedding ρ hdet hfree p T j z) = (z, Real.log (T + R₀ j)) := by
    intro z
    have hl := (p j).left_inv (hsrc z)
    unfold aleEndLogCoordinates aleBoundaryEmbedding
    exact congrArg (⇑(logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j))) hl
  refine ⟨?_, hinv⟩
  have hcont : Continuous (aleBoundaryEmbedding ρ hdet hfree p T j) :=
    (p j).contMDiffOn_toFun.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) hsrc
  refine hcont.isClosedEmbedding (fun z z' h => ?_)
  have := congrArg Prod.fst ((hinv z).symm.trans ((congrArg _ h).trans (hinv z')))
  exact this

include hsource hp in
/-- **Item 3: `K_T` with `ĝ_R` is a compact oriented Riemannian 4-manifold with boundary whose
collar is an exact round product.** For `0 < R`, `R₀ j < R` and `4R < T + R₀ j` on every end:
`K_T` is compact with a smooth boundary atlas whose boundary points are the slice `t = T`; that
slice is `⊔_j ι_j(S³/Γ_j)` with each `ι_j` a smooth closed embedding of the quotient; and on each
end the log chart `Ξ_j` is, for `log 4R ≤ s` (a collar `(log 4R, log (T + R₀ j)]` of length
`log ((T + R₀ j)/4R) > 0` at the boundary), an isometry from `g_round + ds²` to `ĝ_R`, carries the
time-first orientation to `o`, lies in `K_T` exactly for `s ≤ log (T + R₀ j)` (so `∂_s` is the
outward normal), and restricts to `ι_j` at `s = log (T + R₀ j)`. -/
theorem aleTruncation_productCollar [Nonempty J] (hK : IsCompact K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (o : ManifoldOrientation (𝓡 4) M 4)
    (hpos : ∀ j z t (ht : 0 < t), Orientation.map (Fin 4)
      (((p j).isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (by rw [hsource]; exact ⟨mem_univ _, ht⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
          (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation).orientation
            (z, t)) =
          o.orientation (p j (z, t)))
    {R T : ℝ} (hR0 : 0 < R) (hR : ∀ j, R₀ j < R) (hT : 0 < T) (hTR : ∀ j, 4 * R < T + R₀ j) :
    IsCompact (exteriorCollarTruncation e T) ∧
      (∃ C : Topology.SmoothBoundaryAtlas (𝓡 4) 4 (exteriorCollarTruncation e T),
        ∀ x : exteriorCollarTruncation e T,
          C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier (exteriorCollarTruncation e T)) ∧
      frontier (exteriorCollarTruncation e T) =
        ⋃ j, range (aleBoundaryEmbedding ρ hdet hfree p T j) ∧
      (∀ j, Topology.IsClosedEmbedding (aleBoundaryEmbedding ρ hdet hfree p T j) ∧
        ContMDiff (𝓡 3) (𝓡 4) ∞ (aleBoundaryEmbedding ρ hdet hfree p T j)) ∧
      (∀ j, Real.log (4 * R) < Real.log (T + R₀ j)) ∧
      (∀ j w, Real.log (4 * R) ≤ w.2 → ∀ v v' : EuclideanSpace ℝ (Fin 3) × ℝ,
        (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R).inner
            (aleEndLogChart ρ hdet hfree R₀ p j w)
            (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (aleEndLogChart ρ hdet hfree R₀ p j) w v)
            (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (aleEndLogChart ρ hdet hfree R₀ p j) w v') =
          ((orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j)).prod
            (euclideanMetric (E := ℝ))).inner w v v') ∧
      (∀ j w (hw : R₀ j < Real.exp w.2), Orientation.map (Fin 4)
        ((aleEndLogChart_isLocalDiffeomorphAt ρ hdet hfree R₀ p hsource j
          hw).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
          (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation).orientation w) =
        o.orientation (aleEndLogChart ρ hdet hfree R₀ p j w)) ∧
      (∀ j w, Real.log (4 * R) ≤ w.2 →
        (aleEndLogChart ρ hdet hfree R₀ p j w ∈ exteriorCollarTruncation e T ↔
          w.2 ≤ Real.log (T + R₀ j))) ∧
      (∀ j z, aleEndLogChart ρ hdet hfree R₀ p j (z, Real.log (T + R₀ j)) =
        aleBoundaryEmbedding ρ hdet hfree p T j z) := by
  have hexp : ∀ j (w : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ),
      Real.log (4 * R) ≤ w.2 → R₀ j < Real.exp w.2 := by
    intro j w hw
    have h4 : 4 * R ≤ Real.exp w.2 := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 * R)]
      exact Real.exp_le_exp.mpr hw
    linarith [hR j]
  obtain ⟨hcpt, hfr, C, hC⟩ := aleTruncation_smoothBoundary ρ hdet hfree e p hsource hp hK hzero hT
  refine ⟨hcpt, ⟨C, fun x => by rw [hfr]; exact hC x⟩,
    frontier_truncation_eq_iUnion ρ hdet hfree e p hp hK.isClosed hzero hT,
    fun j => ⟨(isClosedEmbedding_aleBoundaryEmbedding ρ hdet hfree R₀ p hsource hT j).1,
      contMDiff_aleBoundaryEmbedding ρ hdet hfree p hsource hT j⟩,
    fun j => Real.log_lt_log (by positivity) (hTR j),
    fun j w hw v v' => aleEndLogChart_isometry ρ hdet hfree R₀ hR₀ e p hsource hp g hR0 hR j
      (by rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 * R)]; exact Real.exp_le_exp.mpr hw) v v',
    fun j w hw => aleEndLogChart_orientation ρ hdet hfree R₀ p hsource o hpos j hw,
    fun j w hw => aleEndLogChart_mem_truncation_iff ρ hdet hfree R₀ e p hp hzero j
      (by linarith [hTR j, hR0]) (hexp j w hw),
    fun j z => aleEndLogChart_log ρ hdet hfree R₀ p j (by linarith [hTR j, hR0]) z⟩

end ALEBoundary

end IndexTheory
