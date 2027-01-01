import IndexTheory.Integration.OrthogonalExteriorBoundaryAngular
import IndexTheory.Geometry.AngularExteriorSphereLimit4

/-! # The actual outer-boundary angular limit of an orthogonal ALE end -/
noncomputable section
open Set Manifold Module Metric Filter DifferentialGeometry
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
private theorem compactBoundaryForLimit (hK : IsClosed K)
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

/-- C² decay of the actual lifted end metric yields the boundary correction
`1 / |Γ|` on the actual collar truncations. Every radius uses its supplied
smooth boundary atlas; no boundary integral or normal-transport identity is
assumed. The decay threshold is independent of the end's inner radius. -/
theorem tendsto_integral_four_outwardNormal_exteriorCollarTruncation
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
    (C : ∀ r : Ioi R₀,
      Topology.SmoothBoundaryAtlas (𝓡 4) 4 (exteriorCollarTruncation e (r.val-R₀)))
    {A τ Rdecay : ℝ} (hA : 0 ≤ A) (hτ : 0 < τ)
    (hdecay :
      let U := TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi R₀))
        (isOpen_Ioi.preimage (continuous_norm : Continuous (norm : E4 → ℝ)))
      let gp := orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p hsource
      ∀ k : ℕ, k ≤ 2 → ∀ x : U, Rdecay ≤ ‖(x : E4)‖ →
        ‖iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen U gp y -
          (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
          A * ‖(x : E4)‖ ^ (-τ - (k : ℝ))) :
    Tendsto (fun r : Ioi R₀ =>
      let _ := (C r).toChartedSpace
      let _ := (C r).isManifold
      let _ : CompactSpace (BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e (r.val-R₀))) :=
        compactBoundaryForLimit ρ hdet hfree hK e hzero (sub_pos.mpr r.property) (C r)
      integralTopForm (inducedMetric ((C r).inducedMetric g))
        (boundaryOrientation ((C r).inducedMetric g) ((C r).orientation o))
        (DifferentialForm.pullback ((C r).outwardUnitNormalMap g)
          ((C r).outwardUnitNormalMap g).contMDiff (four g o)))
      atTop (𝓝 ((Nat.card Γ : ℝ)⁻¹)) := by
  have hlim := tendsto_integral_normalizedRadial_exteriorSphere_one R₀ hR₀
    (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p hsource)
    (DifferentialGeometry.Geometry.roundMetric (E := E4) (n := 3)) hA hτ hdecay
  have hmul := hlim.const_mul (Nat.card Γ : ℝ)⁻¹
  simp only [mul_one] at hmul
  apply hmul.congr'
  exact Filter.Eventually.of_forall (fun r =>
    (integral_four_outwardNormal_exteriorCollarTruncation_eq_lifted_radial
      ρ hdet hfree R₀ hR₀ hK e hzero p hsource hp g o hpos r.val r.property (C r)).symm)

end IndexTheory.AngularForm
