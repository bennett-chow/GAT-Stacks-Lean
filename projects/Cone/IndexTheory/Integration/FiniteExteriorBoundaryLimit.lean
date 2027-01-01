import IndexTheory.Integration.FiniteExteriorBoundarySum
import IndexTheory.Geometry.AngularExteriorSphereLimit4

/-! # The boundary correction for finitely many actual ALE ends -/
noncomputable section
open Set Manifold Module Metric Filter DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open scoped Manifold ContDiff Topology BigOperators
namespace IndexTheory.AngularForm
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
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

/-- Each actual end contributes the reciprocal of its own group order. The
whole boundary uses one collar time tending to infinity, with independent
physical radius offsets and independent positive C² decay orders. -/
theorem tendsto_integral_four_outwardNormal_finiteExteriorCollarTruncation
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
    (C : ∀ T : Ioi (0 : ℝ),
      Topology.SmoothBoundaryAtlas (𝓡 4) 4 (exteriorCollarTruncation e T.val))
    {A τ Rdecay : J → ℝ} (hA : ∀ j, 0 ≤ A j) (hτ : ∀ j, 0 < τ j)
    (hdecay : ∀ j,
      let U := TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi (R₀ j)))
        (isOpen_Ioi.preimage (continuous_norm : Continuous (norm : E4 → ℝ)))
      let gp := orthogonalExteriorMetric (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j)
        g (p j) (by rw [hsource])
      ∀ k : ℕ, k ≤ 2 → ∀ x : U, Rdecay j ≤ ‖(x : E4)‖ →
        ‖iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen U gp y -
          (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
          A j * ‖(x : E4)‖ ^ (-τ j - (k : ℝ))) :
    Tendsto (fun T : Ioi (0 : ℝ) =>
      let _ := (C T).toChartedSpace
      let _ := (C T).isManifold
      let _ : CompactSpace (exteriorCollarTruncation e T.val) :=
        isCompact_iff_compactSpace.mp (isCompact_exteriorCollarTruncation hK e T.val)
      integralTopForm (inducedMetric ((C T).inducedMetric g))
        (boundaryOrientation ((C T).inducedMetric g) ((C T).orientation o))
        (DifferentialForm.pullback ((C T).outwardUnitNormalMap g)
          ((C T).outwardUnitNormalMap g).contMDiff (four g o)))
      atTop (𝓝 (∑ j, (Nat.card (Γ j) : ℝ)⁻¹)) := by
  have hlim (j : J) := tendsto_integral_normalizedRadial_exteriorSphere_one
    (R₀ j) (hR₀ j)
    (orthogonalExteriorMetric (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j)
      g (p j) (by rw [hsource]))
    (DifferentialGeometry.Geometry.roundMetric (E := E4) (n := 3))
    (hA j) (hτ j) (hdecay j)
  let shift (j : J) (T : Ioi (0 : ℝ)) : Ioi (R₀ j) := ⟨T.val+R₀ j,by
    change R₀ j < T.val+R₀ j
    have hT : 0 < T.val := T.property
    linarith⟩
  have hshift (j : J) : Tendsto (shift j) atTop atTop :=
    tendsto_Ioi_atTop.mpr (tendsto_atTop_add_const_right atTop (R₀ j)
      (tendsto_Ioi_atTop.mp tendsto_id))
  have hmul (j : J) := ((hlim j).comp (hshift j)).const_mul (Nat.card (Γ j) : ℝ)⁻¹
  simp only [mul_one] at hmul
  have hsum := tendsto_finsetSum Finset.univ (fun j _ => hmul j)
  apply hsum.congr'
  exact Filter.Eventually.of_forall (fun T =>
    (integral_four_outwardNormal_finiteExteriorCollarTruncation_eq_sum_radial
      ρ hdet hfree R₀ hR₀ hK e hzero p hsource hp P hPsource hP g o hpos
      T.property (C T)).symm)

end IndexTheory.AngularForm
