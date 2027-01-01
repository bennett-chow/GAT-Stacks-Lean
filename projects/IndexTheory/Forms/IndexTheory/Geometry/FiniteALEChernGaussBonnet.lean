import IndexTheory.Geometry.ExteriorMetricComponentDecay
import IndexTheory.Geometry.ClosedChernGaussBonnet
import IndexTheory.Integration.CurvatureEnergyPositive
import IndexTheory.Geometry.ExteriorCollarChernGaussBonnet
import IndexTheory.Topology.SigmaCollarAssembly
import IndexTheory.Integration.FiniteExteriorEulerIntegralLimit
import IndexTheory.Integration.FiniteExteriorBoundaryLimit
import IndexTheory.Integration.CurvatureIntegrability4
import IndexTheory.Integration.ExteriorCollarIntegralLimit

/-! # Chern–Gauss–Bonnet for finitely many actual ALE ends -/
noncomputable section
open Set Manifold Module MeasureTheory DifferentialGeometry Metric Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators
namespace IndexTheory
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
variable {J : Type} [Fintype J] {Γ : J → Type} [∀ j, Group (Γ j)] [∀ j, Finite (Γ j)]
  (ρ : ∀ j, Γ j →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ j a, LinearMap.det (ρ j a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ j (a : Γ j) (x : sphere (0 : E4) 1), ρ j a (x : E4) = x → a = 1)
  (R₀ : J → ℝ) (hR₀ : ∀ j, 0 ≤ R₀ j)
  {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
local notation "Ext" j => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi (R₀ j))) (isOpen_Ioi.preimage continuous_norm))

/-- Finitely many actual ALE ends with independent positive C² decay give
finite rational homology, all curvature integrability and the full Euler defect
formula. The empty end set is included. -/
theorem chernGaussBonnet_ale_finite_ends
    {K : Set M} (C₀ : Topology.SmoothBoundaryAtlas (𝓡 4) 4 K) (hK : IsCompact K)
    (e : ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hboundary : ∀ z, (e (z,⟨0,by simp⟩) : M) ∈ K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (g : SmoothRiemannianMetric (𝓡 4) M)
    (o : ManifoldOrientation (𝓡 4) M 4)
    (p : ∀ j, PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ((orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ) M ∞)
    (hsource : ∀ j, (p j).source = univ ×ˢ Ioi (0 : ℝ))
    (hp : ∀ j z t (ht : 0 < t), p j (z,t) = (e (⟨j,z⟩,⟨t,ht.le⟩) : M))
    (hpos : ∀ j z t (ht : 0 < t), Orientation.map (Fin 4)
      (((p j).isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (by rw [hsource]; exact ⟨mem_univ _,ht⟩)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
          (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation).orientation (z,t)) =
          o.orientation (p j (z,t)))
    {C τ Rdecay : J → ℝ} (hC : ∀ j, 0 ≤ C j) (hτ : ∀ j, 0 < τ j)
    (hdecay : ∀ j (k : ℕ), k ≤ 2 → ∀ x : Ext j, Rdecay j ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen (Ext j) (orthogonalExteriorMetric (ρ j) (hdet j) (hfree j)
          (R₀ j) (hR₀ j) g (p j) (by rw [hsource])) y -
            (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C j * ‖(x : E4)‖ ^ (-τ j - (k : ℝ))) :
    let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    Homology.finiteHomologyType ℚ (TopCat.of M) ∧
    Integrable (riemannNormSq g) (riemannianVolumeMeasure (𝓡 4) M g) ∧
    Integrable (ricciNormSq g) (riemannianVolumeMeasure (𝓡 4) M g) ∧
    Integrable (fun x => metricScalarAt g x ^ 2) (riemannianVolumeMeasure (𝓡 4) M g) ∧
    Integrable (metricEulerDensity4 g) (riemannianVolumeMeasure (𝓡 4) M g) ∧
    (Homology.eulerChar ℚ (TopCat.of M) : ℝ) - ∑ j, (Nat.card (Γ j) : ℝ)⁻¹ =
      ∫ x : M, metricEulerDensity4 g x ∂riemannianVolumeMeasure (𝓡 4) M g := by
  classical
  let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
  have hRm := integrable_riemannNormSq_of_finite_orthogonal_exterior_decay
    ρ hdet hfree R₀ hR₀ hK e g p hsource hp hC hτ hdecay
  obtain ⟨hEuler,hEulerLim⟩ :=
    integrable_metricEulerDensity4_and_tendsto_of_finite_orthogonal_exterior_decay
      ρ hdet hfree R₀ hR₀ hK e g p hsource hp hC hτ hdecay
  refine ⟨(finiteHomologyType_and_eulerChar_exterior_collar C₀ hK e hboundary hzero ℚ).1,
    hRm,integrable_ricciNormSq_of_riemannNormSq g hRm,
    integrable_metricScalar_sq_of_riemannNormSq g hRm,hEuler,?_⟩
  by_cases hJ : IsEmpty J
  · let := hJ
    have hKuniv : K = univ := by
      apply eq_univ_of_forall
      intro x
      by_contra hx
      let y : ↥((interior K)ᶜ) := ⟨x,fun hi => hx (interior_subset hi)⟩
      exact isEmptyElim (e.symm y).1.1
    let : CompactSpace M := isCompact_univ_iff.mp (hKuniv ▸ hK)
    simpa using (chernGaussBonnet_closed g o).2.symm
  · have : Nonempty J := not_isEmpty_iff.mp hJ
    have : Nonempty (Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) := by
      obtain ⟨j⟩ := ‹Nonempty J›
      exact ⟨⟨j,Classical.choice (inferInstance : Nonempty
        (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier)⟩⟩
    obtain ⟨P,hPS,hmap,_,_⟩ := exists_partialDiffeomorph_sigma_collar e p hsource hp
    have hPs : univ ×ˢ Ioi (0 : ℝ) ⊆ P.source := by rw [hPS]
    have hP (z : Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier)
        (t : ℝ) (ht : 0 < t) : P (z,t) = (e (z,⟨t,ht.le⟩) : M) := by
      rcases z with ⟨j,z⟩
      rw [hmap]
      exact hp j z t ht
    let C (T : Ioi (0 : ℝ)) : Topology.SmoothBoundaryAtlas (𝓡 4) 4
        (exteriorCollarTruncation e T.val) :=
      Classical.choose (exists_chernGaussBonnet_exteriorCollarTruncation
        C₀ hK e hboundary hzero P hPs hP g o T.property)
    have hBoundaryLim := AngularForm.tendsto_integral_four_outwardNormal_finiteExteriorCollarTruncation
      ρ hdet hfree R₀ hR₀ hK e hzero p hsource hp P hPS hmap g o hpos C hC hτ hdecay
    have hsum := (hEulerLim.comp (tendsto_Ioi_atTop.mp tendsto_id)).add hBoundaryLim
    have hχlim : Tendsto (fun _ : Ioi (0 : ℝ) => (Homology.eulerChar ℚ (TopCat.of M) : ℝ))
        atTop (𝓝 ((∫ x : M, metricEulerDensity4 g x ∂riemannianVolumeMeasure (𝓡 4) M g) +
          ∑ j, (Nat.card (Γ j) : ℝ)⁻¹)) := by
      apply hsum.congr'
      exact Filter.Eventually.of_forall (fun T => by
        have hc := Classical.choose_spec (exists_chernGaussBonnet_exteriorCollarTruncation
          C₀ hK e hboundary hzero P hPs hP g o T.property)
        simpa only [C,integralTopFormOn,EulerForm.topFormDensity_four,Function.comp_apply,id_eq] using hc.symm)
    have hχ := tendsto_nhds_unique hχlim tendsto_const_nhds
    linarith

/-- The finite-end ALE formula with the full-tensor curvature normalization. -/
theorem chernGaussBonnet_ale_finite_ends_curvature
    {K : Set M} (C₀ : Topology.SmoothBoundaryAtlas (𝓡 4) 4 K) (hK : IsCompact K)
    (e : ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hboundary : ∀ z, (e (z,⟨0,by simp⟩) : M) ∈ K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (g : SmoothRiemannianMetric (𝓡 4) M)
    (o : ManifoldOrientation (𝓡 4) M 4)
    (p : ∀ j, PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ((orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ) M ∞)
    (hsource : ∀ j, (p j).source = univ ×ˢ Ioi (0 : ℝ))
    (hp : ∀ j z t (ht : 0 < t), p j (z,t) = (e (⟨j,z⟩,⟨t,ht.le⟩) : M))
    (hpos : ∀ j z t (ht : 0 < t), Orientation.map (Fin 4)
      (((p j).isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (by rw [hsource]; exact ⟨mem_univ _,ht⟩)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
          (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation).orientation (z,t)) =
          o.orientation (p j (z,t)))
    {C τ Rdecay : J → ℝ} (hC : ∀ j, 0 ≤ C j) (hτ : ∀ j, 0 < τ j)
    (hdecay : ∀ j (k : ℕ), k ≤ 2 → ∀ x : Ext j, Rdecay j ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen (Ext j) (orthogonalExteriorMetric (ρ j) (hdet j) (hfree j)
          (R₀ j) (hR₀ j) g (p j) (by rw [hsource])) y -
            (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C j * ‖(x : E4)‖ ^ (-τ j - (k : ℝ))) :
    let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    (Homology.eulerChar ℚ (TopCat.of M) : ℝ) - ∑ j, (Nat.card (Γ j) : ℝ)⁻¹ =
      (∫ x : M, riemannNormSq g x - 4 * ricciNormSq g x + metricScalarAt g x ^ 2
        ∂riemannianVolumeMeasure (𝓡 4) M g) / (32 * Real.pi ^ 2) := by
  let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
  simpa only [metricEulerDensity4,eulerDensity4,eulerPolynomial4,integral_div] using
    (chernGaussBonnet_ale_finite_ends ρ hdet hfree R₀ hR₀ C₀ hK e hboundary hzero g o p hsource hp hpos hC hτ hdecay).2.2.2.2.2

/-- The original ALE target, with group orders fixed by the actual finite actions. -/
theorem ale_conclusions_of_finite_ends
    {K : Set M} (C₀ : Topology.SmoothBoundaryAtlas (𝓡 4) 4 K) (hK : IsCompact K)
    (e : ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hboundary : ∀ z, (e (z,⟨0,by simp⟩) : M) ∈ K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (g : SmoothRiemannianMetric (𝓡 4) M)
    (o : ManifoldOrientation (𝓡 4) M 4)
    (p : ∀ j, PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ((orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ) M ∞)
    (hsource : ∀ j, (p j).source = univ ×ˢ Ioi (0 : ℝ))
    (hp : ∀ j z t (ht : 0 < t), p j (z,t) = (e (⟨j,z⟩,⟨t,ht.le⟩) : M))
    (hpos : ∀ j z t (ht : 0 < t), Orientation.map (Fin 4)
      (((p j).isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (by rw [hsource]; exact ⟨mem_univ _,ht⟩)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
          (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation).orientation (z,t)) =
          o.orientation (p j (z,t)))
    {C τ Rdecay : J → ℝ} (hC : ∀ j, 0 ≤ C j) (hτ : ∀ j, 0 < τ j)
    (hdecay : ∀ j (k : ℕ), k ≤ 2 → ∀ x : Ext j, Rdecay j ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen (Ext j) (orthogonalExteriorMetric (ρ j) (hdet j) (hfree j)
          (R₀ j) (hR₀ j) g (p j) (by rw [hsource])) y -
            (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C j * ‖(x : E4)‖ ^ (-τ j - (k : ℝ))) :
    let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    Skeleton.ALEConclusions g (fun j => ⟨Nat.card (Γ j),Nat.card_pos⟩) := by
  let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
  obtain ⟨hfin,hRm,hRic,hScal,_,hχ⟩ :=
    chernGaussBonnet_ale_finite_ends ρ hdet hfree R₀ hR₀ C₀ hK e hboundary hzero g o p hsource hp hpos hC hτ hdecay
  refine ⟨hfin,⟨hRm,hRic,hScal⟩,?_⟩
  simpa [Skeleton.ALEFormula,Skeleton.eulerCharacteristicReal,one_div] using hχ.symm

/-- Ricci-flat curvature energy and strict positivity for any finite set of ALE ends. -/
theorem chernGaussBonnet_ale_finite_ends_of_ricciFlat
    {K : Set M} (C₀ : Topology.SmoothBoundaryAtlas (𝓡 4) 4 K) (hK : IsCompact K)
    (e : ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hboundary : ∀ z, (e (z,⟨0,by simp⟩) : M) ∈ K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (g : SmoothRiemannianMetric (𝓡 4) M)
    (o : ManifoldOrientation (𝓡 4) M 4)
    (p : ∀ j, PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ((orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ) M ∞)
    (hsource : ∀ j, (p j).source = univ ×ˢ Ioi (0 : ℝ))
    (hp : ∀ j z t (ht : 0 < t), p j (z,t) = (e (⟨j,z⟩,⟨t,ht.le⟩) : M))
    (hpos : ∀ j z t (ht : 0 < t), Orientation.map (Fin 4)
      (((p j).isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (by rw [hsource]; exact ⟨mem_univ _,ht⟩)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
          (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation).orientation (z,t)) =
          o.orientation (p j (z,t)))
    {C τ Rdecay : J → ℝ} (hC : ∀ j, 0 ≤ C j) (hτ : ∀ j, 0 < τ j)
    (hdecay : ∀ j (k : ℕ), k ≤ 2 → ∀ x : Ext j, Rdecay j ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen (Ext j) (orthogonalExteriorMetric (ρ j) (hdet j) (hfree j)
          (R₀ j) (hR₀ j) g (p j) (by rw [hsource])) y -
            (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C j * ‖(x : E4)‖ ^ (-τ j - (k : ℝ)))
    (hRic : IsRicciFlat g) :
    let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    (∫ x : M, riemannNormSq g x ∂riemannianVolumeMeasure (𝓡 4) M g) =
      (32 * Real.pi ^ 2) *
        ((Homology.eulerChar ℚ (TopCat.of M) : ℝ) - ∑ j, (Nat.card (Γ j) : ℝ)⁻¹) ∧
    ((∑ j, (Nat.card (Γ j) : ℝ)⁻¹) < (Homology.eulerChar ℚ (TopCat.of M) : ℝ) ↔
      ∃ x : M, metricRm04At g x ≠ 0) := by
  let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
  obtain ⟨_,hRm,_,_,_,hχ⟩ :=
    chernGaussBonnet_ale_finite_ends ρ hdet hfree R₀ hR₀ C₀ hK e hboundary hzero g o p hsource hp hpos hC hτ hdecay
  have hn : (Homology.eulerChar ℚ (TopCat.of M) : ℝ) - ∑ j, (Nat.card (Γ j) : ℝ)⁻¹ =
      (∫ x : M, riemannNormSq g x ∂riemannianVolumeMeasure (𝓡 4) M g) /
        (32 * Real.pi ^ 2) := by
    simpa only [metricEulerDensity4_eq_riemannNormSq_of_ricci_eq_zero g _ (hRic _),
      integral_div] using hχ
  have hc : 0 < 32 * Real.pi ^ 2 := by positivity
  have he : (∫ x : M, riemannNormSq g x ∂riemannianVolumeMeasure (𝓡 4) M g) =
      (32 * Real.pi ^ 2) *
        ((Homology.eulerChar ℚ (TopCat.of M) : ℝ) - ∑ j, (Nat.card (Γ j) : ℝ)⁻¹) := by
    calc
      _ = ((Homology.eulerChar ℚ (TopCat.of M) : ℝ) - ∑ j, (Nat.card (Γ j) : ℝ)⁻¹) *
          (32 * Real.pi ^ 2) := ((eq_div_iff (ne_of_gt hc)).mp hn).symm
      _ = _ := mul_comm _ _
  refine ⟨he,?_⟩
  have hpositive := integral_riemannNormSq_pos_iff g hRm
  rw [he,mul_pos_iff_of_pos_left hc] at hpositive
  simpa only [sub_pos] using hpositive

/-- The finite-end formula from classical scalar componentwise C² decay, with
independent orders and thresholds on the actual lifted end metrics. -/
theorem chernGaussBonnet_ale_finite_ends_of_component_decay
    {K : Set M} (C₀ : Topology.SmoothBoundaryAtlas (𝓡 4) 4 K) (hK : IsCompact K)
    (e : ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hboundary : ∀ z, (e (z,⟨0,by simp⟩) : M) ∈ K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (g : SmoothRiemannianMetric (𝓡 4) M)
    (o : ManifoldOrientation (𝓡 4) M 4)
    (p : ∀ j, PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ((orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ) M ∞)
    (hsource : ∀ j, (p j).source = univ ×ˢ Ioi (0 : ℝ))
    (hp : ∀ j z t (ht : 0 < t), p j (z,t) = (e (⟨j,z⟩,⟨t,ht.le⟩) : M))
    (hpos : ∀ j z t (ht : 0 < t), Orientation.map (Fin 4)
      (((p j).isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (by rw [hsource]; exact ⟨mem_univ _,ht⟩)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
          (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation).orientation (z,t)) =
          o.orientation (p j (z,t)))
    {C τ Rdecay : J → ℝ} (hC : ∀ j, 0 ≤ C j) (hτ : ∀ j, 0 < τ j)
    (hdecay : ∀ j (k : ℕ), k ≤ 2 → ∀ x : Ext j, Rdecay j ≤ ‖(x : E4)‖ →
      ∀ d : Fin k → Fin 4, ∀ i₁ i₂ : Fin 4,
      |iteratedFDeriv ℝ k (fun y =>
        (metricCoefficientsOnOpen (Ext j) (orthogonalExteriorMetric (ρ j) (hdet j) (hfree j)
          (R₀ j) (hR₀ j) g (p j) (by rw [hsource])) y -
            (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ))
          ((EuclideanSpace.basisFun (Fin 4) ℝ) i₁)
          ((EuclideanSpace.basisFun (Fin 4) ℝ) i₂)) x
        (fun a => (EuclideanSpace.basisFun (Fin 4) ℝ) (d a))| ≤
          C j * ‖(x : E4)‖ ^ (-τ j - (k : ℝ))) :
    let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    Homology.finiteHomologyType ℚ (TopCat.of M) ∧
    Integrable (riemannNormSq g) (riemannianVolumeMeasure (𝓡 4) M g) ∧
    Integrable (ricciNormSq g) (riemannianVolumeMeasure (𝓡 4) M g) ∧
    Integrable (fun x => metricScalarAt g x ^ 2) (riemannianVolumeMeasure (𝓡 4) M g) ∧
    Integrable (metricEulerDensity4 g) (riemannianVolumeMeasure (𝓡 4) M g) ∧
    (Homology.eulerChar ℚ (TopCat.of M) : ℝ) - ∑ j, (Nat.card (Γ j) : ℝ)⁻¹ =
      ∫ x : M, metricEulerDensity4 g x ∂riemannianVolumeMeasure (𝓡 4) M g := by
  classical
  have hoperator (j : J) := exists_exterior_metric_coefficient_decay_of_scalar_components
    (R₀ j) (orthogonalExteriorMetric (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j)
      g (p j) (by rw [hsource])) 2 (hC j) (hdecay j)
  choose R₁ D _ _ hD hbound using hoperator
  exact chernGaussBonnet_ale_finite_ends ρ hdet hfree R₀ hR₀ C₀ hK e hboundary hzero
    g o p hsource hp hpos hD hτ hbound

end IndexTheory
