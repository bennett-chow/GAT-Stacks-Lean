import IndexTheory.Integration.TopFormSigmaDiffeomorph
import IndexTheory.Topology.SigmaCollarOrientation
import IndexTheory.Integration.OrthogonalExteriorBoundaryComponent
import IndexTheory.Topology.ExteriorCollarExhaustion

/-! # The actual angular integral on a finite-ended collar boundary -/
noncomputable section
open Set Manifold Module Metric DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open scoped Manifold ContDiff Topology BigOperators
namespace IndexTheory.AngularForm
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
local notation "RI" => (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ))
variable {J : Type} [Fintype J] {Γ : J → Type}
  [∀ j, Group (Γ j)] [∀ j, Finite (Γ j)]
  (ρ : ∀ j, Γ j →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ j a, LinearMap.det (ρ j a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ j (a : Γ j) (x : S3), ρ j a (x : E4) = x → a = 1)
  (R₀ : J → ℝ) (hR₀ : ∀ j, 0 ≤ R₀ j)
local notation "Q" j:max => (Topology.ClosedOrientedManifold.Carrier
  (Topology.ConnectedClosedOrientedManifold.toClosedOrientedManifold
    (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j))))
local notation "L" => (Σ j, Topology.ClosedOrientedManifold.Carrier
  (Topology.ConnectedClosedOrientedManifold.toClosedOrientedManifold
    (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j))))
variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {K : Set M}

/-- The actual outer boundary integral is the sum of the lifted radial
integrals with their original finite-cover factors. All components use one
collar time `T`; the physical radius on the `j`th end is `T + R₀ j`. -/
theorem integral_four_outwardNormal_finiteExteriorCollarTruncation_eq_sum_radial
    (hK : IsCompact K) (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (p : ∀ j, PartialDiffeomorph RI (𝓡 4) (Q j × ℝ) M ∞)
    (hsource : ∀ j, (p j).source = univ ×ˢ Ioi (0 : ℝ))
    (hp : ∀ j z t (ht : 0 < t), p j (z,t) = (e (⟨j,z⟩,⟨t,ht.le⟩) : M))
    (P : PartialDiffeomorph RI (𝓡 4) (L × ℝ) M ∞)
    (hPsource : P.source = univ ×ˢ Ioi (0 : ℝ))
    (hP : ∀ j z t, P (⟨j,z⟩,t) = p j (z,t))
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (hpos : ∀ j (z : Q j) (t : ℝ) (ht : 0 < t), Orientation.map (Fin 4)
      (((p j).isLocalDiffeomorphAt RI (𝓡 4) ∞
        (by rw [hsource]; exact ⟨mem_univ _,ht⟩)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
          (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation).orientation (z,t)) =
          o.orientation (p j (z,t)))
    {T : ℝ} (hT : 0 < T)
    (C : Topology.SmoothBoundaryAtlas (𝓡 4) 4 (exteriorCollarTruncation e T)) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace (exteriorCollarTruncation e T) :=
      isCompact_iff_compactSpace.mp (isCompact_exteriorCollarTruncation hK e T)
    integralTopForm (inducedMetric (C.inducedMetric g))
      (boundaryOrientation (C.inducedMetric g) (C.orientation o))
      (DifferentialForm.pullback (C.outwardUnitNormalMap g)
        (C.outwardUnitNormalMap g).contMDiff (four g o)) =
    ∑ j,
      let q := exteriorSphereMap (R₀ j) (hR₀ j) (T+R₀ j) (by linarith)
      let gp := orthogonalExteriorMetric (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j)
        g (p j) (by rw [hsource])
      let hne : ∀ z : S3, (q z : E4) ≠ 0 := by
        intro z hz
        have hz' : R₀ j < ‖(q z : E4)‖ := (q z).property
        rw [hz,norm_zero] at hz'
        exact (not_lt_of_ge (hR₀ j)) hz'
      let u := normalizeAlong gp q (fun z => (q z : E4))
        (contMDiff_radialFieldAlong_onOpen _ q) hne
      let oE := (ManifoldOrientation.modelSpace
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)).restrictOpen
        (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi (R₀ j)))
          (isOpen_Ioi.preimage (continuous_norm : Continuous (norm : E4 → ℝ))))
      (Nat.card (Γ j) : ℝ)⁻¹ * integralTopForm
        (DifferentialGeometry.Geometry.roundMetric (E := E4) (n := 3))
        (sphereOrientation 3 (by decide))
        (DifferentialForm.pullback u u.contMDiff (four gp oE)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace (exteriorCollarTruncation e T) :=
    isCompact_iff_compactSpace.mp (isCompact_exteriorCollarTruncation hK e T)
  dsimp only
  have hpP (z : L) (t : ℝ) (ht : 0 < t) : P (z,t) = (e (z,⟨t,ht.le⟩) : M) := by
    rcases z with ⟨j,z⟩
    exact (hP j z t).trans (hp j z t ht)
  have hs (z : L) : (z,T) ∈ P.source := by rw [hPsource]; exact ⟨mem_univ _,hT⟩
  have hc := isClosed_exteriorCollarTruncation hK.isClosed e hzero hT.le
  have hfrontier : frontier (exteriorCollarTruncation e T) = range (fun z : L => P (z,T)) := by
    rw [frontier_exteriorCollarTruncation hK.isClosed e hzero hT]
    congr 1
    funext z
    exact (hpP z T hT).symm
  let F₀ := C.boundaryDiffeomorphOfCylinder hc P T hs hfrontier
  let gB := inducedMetric (C.inducedMetric g)
  let oB := boundaryOrientation (C.inducedMetric g) (C.orientation o)
  let gL := Diffeomorph.pullbackMetricCross gB F₀
  let gQ (j : J) := orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j)
  let oQ (j : J) := (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation
  let oL := Topology.manifoldOrientationUnion (by simp) oQ
  have hposP := sigma_collar_preserves_timeFirstOrientation P p hPsource hsource hP
    gL gQ oQ o hpos
  obtain ⟨F,hF,_,hFo⟩ := exists_oriented_boundaryDiffeomorph_exteriorCollarTruncation
    hK.isClosed e hzero P (by rw [hPsource]) hpP hT C g o gL oL
    (fun z => hposP z T hT)
  let α := DifferentialForm.pullback (C.outwardUnitNormalMap g)
    (C.outwardUnitNormalMap g).contMDiff (four g o)
  have hsum := integralTopForm_eq_sum_pullback_of_sigma_diffeomorph
    gQ gB (by simp) oQ oB F hFo α
  rw [hsum]
  apply Finset.sum_congr rfl
  intro j _
  have hmk : ContMDiff (𝓡 3) (𝓡 3) ∞ (Sigma.mk (β := fun i : J => Q i) j : Q j → L) := by
    exact (Topology.isLocalDiffeomorph_sigmaMk
      (M := fun j => Q j) (I := 𝓡 3) (n := ∞) j).contMDiff
  let B : C^∞⟮𝓡 3,Q j;HasSmoothBoundary.boundaryModel (𝓡∂ 4),
      BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e T)⟯ :=
    ⟨fun z => F (Sigma.mk (β := fun i : J => Q i) j z),F.contMDiff.comp hmk⟩
  have hB (z : Q j) : (B z).val.val = p j (z,T) := by
    change (F (Sigma.mk (β := fun i : J => Q i) j z)).val.val = p j (z,T)
    rw [hF,hP]
  have hr : R₀ j < T+R₀ j := by linarith
  have hj := integral_four_outwardNormal_orthogonalEnd_eq_lifted_radial
    (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) e (Sigma.mk (β := fun i : J => Q i) j) hzero (p j)
    (by rw [hsource]) (hp j) g o (hpos j) (T+R₀ j) hr
  have hcancel : T+R₀ j-R₀ j = T := by ring
  rw [hcancel] at hj
  have hcomp := hj C B hB
  change integralTopForm (gQ j) (oQ j)
    (DifferentialForm.pullback B B.contMDiff α) = _
  rw [← DifferentialForm.pullback_comp B B.contMDiff
    (C.outwardUnitNormalMap g) (C.outwardUnitNormalMap g).contMDiff (four g o)]
  exact hcomp

end IndexTheory.AngularForm
