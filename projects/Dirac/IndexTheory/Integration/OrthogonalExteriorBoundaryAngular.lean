import IndexTheory.Integration.AngularFiniteCover4
import IndexTheory.Geometry.OrthogonalExteriorOrientation
import IndexTheory.Geometry.OrthogonalExteriorRadial
import IndexTheory.Topology.ExteriorCollarOrientation
import IndexTheory.Geometry.ExteriorCollarRadialPairing
import IndexTheory.Geometry.AngularRadialFirstJet
import IndexTheory.Geometry.SmoothDomainNormalLift
import IndexTheory.Integration.TopFormChangeVariables

/-! # Actual outer-boundary angular integration through a finite quotient -/
noncomputable section
open Bundle Set Manifold Module Metric DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open scoped Manifold ContDiff Topology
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
variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {K : Set M}

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
private theorem compactBoundary (hK : IsClosed K)
    (e : (Q × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    {R : ℝ} (hR : 0 < R)
    (C : Topology.SmoothBoundaryAtlas (𝓡 4) 4 (exteriorCollarTruncation e R)) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    CompactSpace (BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e R)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  have hc : IsCompact (frontier (exteriorCollarTruncation e R)) := by
    rw [frontier_exteriorCollarTruncation hK e hzero hR]
    exact isCompact_range (continuous_subtype_val.comp
      (e.continuous.comp (continuous_id.prodMk continuous_const)))
  let _ : CompactSpace (frontier (exteriorCollarTruncation e R)) :=
    isCompact_iff_compactSpace.mp hc
  exact (C.boundaryFrontierHomeomorph
    (isClosed_exteriorCollarTruncation hK e hzero hR.le)).symm.compactSpace

/-- At every physical radius above the core, the actual outward-boundary
angular integral is the actual lifted radial integral divided by the order of
the original group. The normal sign and the covering degree are derived from
the specified end chart and its actual orthogonal quotient. -/
theorem integral_four_outwardNormal_exteriorCollarTruncation_eq_lifted_radial
    (hK : IsClosed K) (e : (Q × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (p : PartialDiffeomorph RI (𝓡 4) (Q × ℝ) M ∞)
    (hsource : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source)
    (hp : ∀ (z : Q) (t : ℝ) (ht : 0 < t),
      p (z,t) = (e (z,⟨t,ht.le⟩) : M))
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
    let _ : CompactSpace (BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e (r-R₀))) :=
      compactBoundary ρ hdet hfree hK e hzero (sub_pos.mpr hr) C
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
    integralTopForm (inducedMetric (C.inducedMetric g))
      (boundaryOrientation (C.inducedMetric g) (C.orientation o))
      (DifferentialForm.pullback (C.outwardUnitNormalMap g) (C.outwardUnitNormalMap g).contMDiff
        (four g o)) =
      (Nat.card Γ : ℝ)⁻¹ * integralTopForm
        (DifferentialGeometry.Geometry.roundMetric (E := E4) (n := 3))
        (sphereOrientation 3 (by decide))
        (DifferentialForm.pullback u u.contMDiff (four gp oE)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace (BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e (r-R₀))) :=
    compactBoundary ρ hdet hfree hK e hzero (sub_pos.mpr hr) C
  dsimp only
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
  change integralTopForm (inducedMetric (C.inducedMetric g))
    (boundaryOrientation (C.inducedMetric g) (C.orientation o))
    (DifferentialForm.pullback (C.outwardUnitNormalMap g) (C.outwardUnitNormalMap g).contMDiff (four g o)) =
    (Nat.card Γ : ℝ)⁻¹ * integralTopForm
      (DifferentialGeometry.Geometry.roundMetric (E := E4) (n := 3))
      (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback u u.contMDiff (four gp oE))
  let gQ := orientedOrthogonalSphereRoundMetric ρ hdet hfree
  let oQ := (orthogonalSphereQuotientManifold ρ hdet hfree).orientation
  obtain ⟨F,hF,_,hFo⟩ := exists_oriented_boundaryDiffeomorph_exteriorCollarTruncation
    hK e hzero p hsource hp (sub_pos.mpr hr) C g o gQ oQ
    (fun z => hpos z (r-R₀) (sub_pos.mpr hr))
  let B := BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e (r-R₀))
  let proj : C^∞⟮𝓡 3,S3;𝓡 3,Q⟯ :=
    ⟨orthogonalSphereProjection ρ hdet hfree,
      (orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree).contMDiff⟩
  let v := C.outwardUnitNormalMap g
  let w := v.comp (⟨F,F.contMDiff⟩ : C^∞⟮𝓡 3,Q;HasSmoothBoundary.boundaryModel (𝓡∂ 4),B⟯)
  let f := orthogonalExteriorMap ρ hdet hfree R₀ hR₀ p
  have hbase (z : S3) : f (base (u z)) = base (w (proj z)) := by
    change f (q z) = (F (proj z)).val.val
    rw [hF]
    exact orthogonalExteriorMap_exteriorSphereMap ρ hdet hfree R₀ hR₀ p r hr z
  have hpair (z : S3) : 0 < g.inner (f (base (u z)))
      (mfderiv (𝓡 4) (𝓡 4) f (base (u z)) (vec (u z))) (vec (w (proj z))) := by
    have hν := inclusion_outwardNormal_exteriorCollarTruncation
      hK e hzero p hsource hp (sub_pos.mpr hr) C g (F (proj z))
    change vec (w (proj z)) =
      levelSetOutwardNormal g (exteriorCollarRadius e) (F (proj z)).val.val at hν
    rw [hF] at hν
    have hrad := levelSetOutwardNormal_inner_exteriorCollar_radial_pos
      g e hzero p hsource hp (proj z) (sub_pos.mpr hr)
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
      erw [hfq,hν,g.symm]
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
  have hchange := integralTopForm_pullback gQ (inducedMetric (C.inducedMetric g)) F oQ
    (boundaryOrientation (C.inducedMetric g) (C.orientation o)) hFo
    (DifferentialForm.pullback v v.contMDiff (four g o))
  have hcomp := DifferentialForm.pullback_comp F F.contMDiff v v.contMDiff (four g o)
  change DifferentialForm.pullback w w.contMDiff (four g o) = _ at hcomp
  rw [hcomp,hchange] at hcover
  change integralTopForm (DifferentialGeometry.Geometry.roundMetric (E := E4) (n := 3))
    (sphereOrientation 3 (by decide))
    (DifferentialForm.pullback u u.contMDiff (four gp oE)) =
    (Nat.card Γ : ℝ) * integralTopForm (inducedMetric (C.inducedMetric g))
      (boundaryOrientation (C.inducedMetric g) (C.orientation o))
      (DifferentialForm.pullback (C.outwardUnitNormalMap g)
        (C.outwardUnitNormalMap g).contMDiff (four g o)) at hcover
  have hcard : (Nat.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [hcover,← mul_assoc,inv_mul_cancel₀ hcard,one_mul]

end IndexTheory.AngularForm
