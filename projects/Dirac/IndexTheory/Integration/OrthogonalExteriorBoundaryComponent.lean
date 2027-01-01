import IndexTheory.Integration.OrthogonalExteriorBoundaryAngular

/-! # Boundary angular integration on one component of a common exterior collar -/
noncomputable section
open Bundle Set Manifold Module Metric Filter DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open scoped Manifold ContDiff Topology

namespace IndexTheory
variable {n : ℕ} {M L Q : Type*}
  [TopologicalSpace L] [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Q]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  {K : Set M}

private theorem componentRadius_eventuallyEq
    (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ)) (b : Q → L)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (p : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) (Q × ℝ) M ∞)
    (hsource : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source)
    (hp : ∀ (z : Q) (r : ℝ) (hr : 0 < r),
      p (z, r) = (e (b z, ⟨r, by exact hr.le⟩) : M))
    (z : Q) {r : ℝ} (hr : 0 < r) :
    exteriorCollarRadius e =ᶠ[𝓝 (p (z, r))] fun x => (p.symm x).2 := by
  have hs : (z, r) ∈ p.source := hsource ⟨mem_univ z, hr⟩
  have ht := p.map_source hs
  have hc : ContinuousAt (fun x => (p.symm x).2) (p (z, r)) :=
    (p.contMDiffOn_invFun.contMDiffAt (p.open_target.mem_nhds ht)).continuousAt.snd
  have hpos : ∀ᶠ y in 𝓝 (p (z, r)), 0 < (p.symm y).2 :=
    hc.preimage_mem_nhds (isOpen_Ioi.mem_nhds (show (p.symm (p (z, r))).2 ∈ Ioi (0 : ℝ) by
      have heq := congrArg Prod.snd (p.left_inv hs)
      exact heq.symm ▸ hr))
  filter_upwards [p.open_target.mem_nhds ht, hpos] with y hy hyr
  have heq : y = (e (b (p.symm y).1, ⟨(p.symm y).2, by exact hyr.le⟩) : M) := by
    rw [← hp (p.symm y).1 (p.symm y).2 hyr]
    exact (p.right_inv hy).symm
  calc
    exteriorCollarRadius e y = exteriorCollarRadius e
        (e (b (p.symm y).1, ⟨(p.symm y).2, by exact hyr.le⟩)) := congrArg (exteriorCollarRadius e) heq
    _ = (p.symm y).2 := exteriorCollarRadius_apply e hzero _

/-- The derivative of the actual radius is the last coordinate of the inverse
end chart, rather than an independently supplied defining function. -/
private theorem componentRadius_derivative
    (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ)) (b : Q → L)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (p : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) (Q × ℝ) M ∞)
    (hsource : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source)
    (hp : ∀ (z : Q) (r : ℝ) (hr : 0 < r),
      p (z, r) = (e (b z, ⟨r, by exact hr.le⟩) : M))
    (z : Q) {r : ℝ} (hr : 0 < r) :
    MDifferentiableAt (𝓡 (n + 1)) 𝓘(ℝ) (exteriorCollarRadius e) (p (z, r)) ∧
      mfderiv (𝓡 (n + 1)) 𝓘(ℝ) (exteriorCollarRadius e) (p (z, r)) =
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
          (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ)) p.symm (p (z, r))) ∧
      mfderiv (𝓡 (n + 1)) 𝓘(ℝ) (exteriorCollarRadius e) (p (z, r)) ≠ 0 := by
  have hs : (z, r) ∈ p.source := hsource ⟨mem_univ z, hr⟩
  have ht := p.map_source hs
  have hi := p.symm.mdifferentiableAt (by simp) ht
  have hc : MDifferentiableAt (𝓡 (n + 1)) 𝓘(ℝ)
      (fun x => (p.symm x).2) (p (z, r)) := mdifferentiableAt_snd.comp _ hi
  have he := componentRadius_eventuallyEq e b hzero p hsource hp z hr
  have hd : mfderiv (𝓡 (n + 1)) 𝓘(ℝ) (exteriorCollarRadius e) (p (z, r)) =
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
        (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ)) p.symm (p (z, r))) := by
    rw [he.mfderiv_eq]
    change mfderiv (𝓡 (n + 1)) 𝓘(ℝ) (Prod.snd ∘ p.symm) (p (z, r)) = _
    rw [mfderiv_comp _ mdifferentiableAt_snd hi, mfderiv_snd]
    rfl
  refine ⟨hc.congr_of_eventuallyEq he, hd, ?_⟩
  let Q := (p.symm.isLocalDiffeomorphAt (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ)) ∞ ht).mfderivToContinuousLinearEquiv (by simp)
  obtain ⟨v, hv⟩ := Q.surjective (0, (1 : ℝ))
  intro hz
  have h := congrArg (fun A => A v) hd
  rw [hz] at h
  change 0 = (Q v).2 at h
  rw [hv] at h
  norm_num at h

private theorem componentRadius_radial
    (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ)) (b : Q → L)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (p : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n+1)) (Q × ℝ) M ∞)
    (hsource : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source)
    (hp : ∀ (z : Q) (r : ℝ) (hr : 0 < r), p (z,r) = (e (b z,⟨r,hr.le⟩) : M))
    (z : Q) {r : ℝ} (hr : 0 < r) :
    mfderiv (𝓡 (n+1)) 𝓘(ℝ) (exteriorCollarRadius e) (p (z,r))
      (mfderiv ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n+1)) p (z,r) (0,1)) = 1 := by
  have hs : (z,r) ∈ p.source := hsource ⟨mem_univ z,hr⟩
  have he : (p.symm ∘ p : Q × ℝ → Q × ℝ) =ᶠ[𝓝 (z,r)] id := by
    filter_upwards [p.open_source.mem_nhds hs] with w hw
    exact p.left_inv hw
  have hc := mfderiv_comp (z,r)
    (p.symm.mdifferentiableAt (by simp) (p.map_source hs))
    (p.mdifferentiableAt (by simp) hs)
  rw [he.mfderiv_eq,mfderiv_id] at hc
  have hv := congrArg (fun A => A (0,(1 : ℝ))) hc
  rw [(componentRadius_derivative e b hzero p hsource hp z hr).2.1]
  exact (congrArg Prod.snd hv).symm

private theorem componentNormal_radial_pos
    [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M]
    (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ)) (b : Q → L)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (p : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n+1)) (Q × ℝ) M ∞)
    (hsource : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source)
    (hp : ∀ (z : Q) (r : ℝ) (hr : 0 < r), p (z,r) = (e (b z,⟨r,hr.le⟩) : M))
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) {r : ℝ} (hr : 0 < r)
    (C : Topology.SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) (exteriorCollarTruncation e r)) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ (z : Q) (x : BoundaryManifold (𝓡∂ (n+1)) (exteriorCollarTruncation e r)),
      x.val.val = p (z,r) →
      0 < g.inner (p (z,r))
        (mfderiv ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n+1)) p (z,r) (0,1))
        (mfderiv (𝓡∂ (n+1)) (𝓡 (n+1))
          (Subtype.val : exteriorCollarTruncation e r → M) x.val
          (outwardNormal (C.inducedMetric g) x)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro z x hx
  have hjet := componentRadius_derivative e b hzero p hsource hp z hr
  have hrad : exteriorCollarRadius e x.val.val = r := by
    rw [hx,hp z r hr,exteriorCollarRadius_apply e hzero]
  have hmax : IsLocalMax
      ((exteriorCollarRadius e) ∘ (Subtype.val : exteriorCollarTruncation e r → M)) x.val := by
    apply Filter.Eventually.of_forall
    intro y
    change exteriorCollarRadius e y.val ≤ exteriorCollarRadius e x.val.val
    rw [hrad]
    exact (congrArg (fun S : Set M => y.val ∈ S)
      (exteriorCollarTruncation_eq_radius_sublevel e hzero hr.le)).mp y.property
  have hν := C.inclusion_outwardNormal_eq_levelSetOutwardNormal g x
    (exteriorCollarRadius e) (hx.symm ▸ hjet.1) (hx.symm ▸ hjet.2.2) hmax
  rw [hν,hx,g.symm,levelSetOutwardNormal_inner]
  have hgrad : 0 < normGradSqFun g (exteriorCollarRadius e) (p (z,r)) :=
    lt_of_le_of_ne (normGradSqFun_nonneg g (exteriorCollarRadius e) (p (z,r)))
      (Ne.symm (mt normGradSqFun_eq_zero_iff.mp hjet.2.2))
  have hd : mvfderiv (I := 𝓡 (n+1)) (exteriorCollarRadius e) (p (z,r))
      (mfderiv ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n+1)) p (z,r) (0,1)) = 1 :=
    componentRadius_radial e b hzero p hsource hp z hr
  rw [hd,mul_one]
  exact inv_pos.mpr (Real.sqrt_pos.mpr hgrad)

end IndexTheory

namespace IndexTheory.AngularForm
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
local notation "RI" => (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ))
variable {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1)
  (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
local notation "Q" => (Topology.ClosedOrientedManifold.Carrier
  (Topology.ConnectedClosedOrientedManifold.toClosedOrientedManifold
    (orthogonalSphereQuotientManifold ρ hdet hfree)))
variable {L : Type*} [TopologicalSpace L]
  {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {K : Set M}

/-- On a selected orthogonal end of one common exterior collar, pull back the
actual outward normal by its specified boundary parametrization. Its angular
integral equals the lifted radial integral divided by the original group order.
The radius and normal sign are derived from the common collar and actual atlas. -/
theorem integral_four_outwardNormal_orthogonalEnd_eq_lifted_radial
    (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ)) (b : Q → L)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (p : PartialDiffeomorph RI (𝓡 4) (Q × ℝ) M ∞)
    (hsource : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source)
    (hp : ∀ (z : Q) (t : ℝ) (ht : 0 < t),
      p (z,t) = (e (b z,⟨t,ht.le⟩) : M))
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (hpos : ∀ (z : Q) (t : ℝ) (ht : 0 < t), Orientation.map (Fin 4)
      ((p.isLocalDiffeomorphAt RI (𝓡 4) ∞
        (hsource (show (z,t) ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨mem_univ z,ht⟩))).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
          (orthogonalSphereQuotientManifold ρ hdet hfree).orientation).orientation (z,t)) =
          o.orientation (p (z,t)))
    (r : ℝ) (hr : R₀ < r)
    (C : Topology.SmoothBoundaryAtlas (𝓡 4) 4 (exteriorCollarTruncation e (r-R₀))) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ (B : C^∞⟮𝓡 3,Q;HasSmoothBoundary.boundaryModel (𝓡∂ 4),
      BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e (r-R₀))⟯),
      (∀ z, (B z).val.val = p (z,r-R₀)) →
    let q := exteriorSphereMap R₀ hR₀ r hr
    let gp := orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p hsource
    let hne : ∀ z : S3, (q z : E4) ≠ 0 := by
      intro z hz
      have hz' : R₀ < ‖(q z : E4)‖ := (q z).property
      rw [hz,norm_zero] at hz'
      exact (not_lt_of_ge hR₀) hz'
    let u := normalizeAlong gp q (fun z => (q z : E4))
      (contMDiff_radialFieldAlong_onOpen _ q) hne
    let oE := (ManifoldOrientation.modelSpace
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)).restrictOpen
      (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi R₀))
        (isOpen_Ioi.preimage (continuous_norm : Continuous (norm : E4 → ℝ))))
    integralTopForm (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation
      (DifferentialForm.pullback ((C.outwardUnitNormalMap g).comp B)
        ((C.outwardUnitNormalMap g).comp B).contMDiff (four g o)) =
      (Nat.card Γ : ℝ)⁻¹ * integralTopForm
        (DifferentialGeometry.Geometry.roundMetric (E := E4) (n := 3))
        (sphereOrientation 3 (by decide))
        (DifferentialForm.pullback u u.contMDiff (four gp oE)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro B hB
  let q := exteriorSphereMap R₀ hR₀ r hr
  let gp := orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p hsource
  have hne (z : S3) : (q z : E4) ≠ 0 := by
    intro hz
    have hz' : R₀ < ‖(q z : E4)‖ := (q z).property
    rw [hz,norm_zero] at hz'
    exact (not_lt_of_ge hR₀) hz'
  let u := normalizeAlong gp q (fun z => (q z : E4))
    (contMDiff_radialFieldAlong_onOpen _ q) hne
  let oE := (ManifoldOrientation.modelSpace
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)).restrictOpen
      (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi R₀))
        (isOpen_Ioi.preimage (continuous_norm : Continuous (norm : E4 → ℝ))))
  let gQ := orientedOrthogonalSphereRoundMetric ρ hdet hfree
  let oQ := (orthogonalSphereQuotientManifold ρ hdet hfree).orientation
  let proj : C^∞⟮𝓡 3,S3;𝓡 3,Q⟯ :=
    ⟨orthogonalSphereProjection ρ hdet hfree,
      (orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree).contMDiff⟩
  let v := C.outwardUnitNormalMap g
  let w := v.comp B
  let f := orthogonalExteriorMap ρ hdet hfree R₀ hR₀ p
  have hbase (z : S3) : f (base (u z)) = base (w (proj z)) := by
    change f (q z) = (B (proj z)).val.val
    rw [hB]
    exact orthogonalExteriorMap_exteriorSphereMap ρ hdet hfree R₀ hR₀ p r hr z
  have hpair (z : S3) : 0 < g.inner (f (base (u z)))
      (mfderiv (𝓡 4) (𝓡 4) f (base (u z)) (vec (u z))) (vec (w (proj z))) := by
    have hrad := componentNormal_radial_pos e b hzero p hsource hp g
      (sub_pos.mpr hr) C (proj z) (B (proj z)) (hB (proj z))
    have hnorm : 0 < (Real.sqrt (gp.inner (q z) (q z : E4) (q z : E4)))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (gp.pos (q z) (q z : E4) (hne z)))
    change 0 < g.inner (f (q z))
      (mfderiv (𝓡 4) (𝓡 4) f (q z)
        ((Real.sqrt (gp.inner (q z) (q z : E4) (q z : E4)))⁻¹ • (q z : E4)))
      (vec (w (proj z)))
    erw [map_smul,mfderiv_orthogonalExteriorMap_radial ρ hdet hfree R₀ hR₀ p hsource r hr z]
    have hfq : f (q z) = p (proj z,r-R₀) :=
      orthogonalExteriorMap_exteriorSphereMap ρ hdet hfree R₀ hR₀ p r hr z
    have hsign : 0 < g.inner (f (q z))
        (mfderiv RI (𝓡 4) p (proj z,r-R₀) (0,1)) (vec (w (proj z))) := by
      erw [hfq]
      exact hrad
    let a : ℝ := (Real.sqrt (gp.inner (q z) (q z : E4) (q z : E4)))⁻¹
    let W : TangentSpace (𝓡 4) (f (q z)) :=
      mfderiv RI (𝓡 4) p (proj z,r-R₀) (0,1)
    change 0 < g.inner (f (q z)) (a • r • W) (vec (w (proj z)))
    simp only [map_smul]
    exact mul_pos hnorm (mul_pos (hR₀.trans_lt hr) hsign)
  have hcover := integral_four_finiteCover_of_inner_pos g
    (orthogonalExteriorMap_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ p hsource) oE o
    (orthogonalExteriorMap_positive ρ hdet hfree R₀ hR₀ p hsource o hpos)
    (DifferentialGeometry.Geometry.roundMetric (E := E4) (n := 3)) gQ
    (sphereOrientation 3 (by decide)) oQ proj
    (orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree)
    (orthogonalSphereProjection_positive ρ hdet hfree) (Nat.card Γ)
    (orthogonalSphereProjection_encard_fiber ρ hdet hfree) u w hbase hpair
  change integralTopForm (DifferentialGeometry.Geometry.roundMetric (E := E4) (n := 3))
    (sphereOrientation 3 (by decide))
    (DifferentialForm.pullback u u.contMDiff (four gp oE)) =
    (Nat.card Γ : ℝ) * integralTopForm gQ oQ
      (DifferentialForm.pullback w w.contMDiff (four g o)) at hcover
  have hcard : (Nat.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [hcover,← mul_assoc,inv_mul_cancel₀ hcard,one_mul]

end IndexTheory.AngularForm
