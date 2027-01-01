import IndexTheory.Integration.CurvatureEnergyPositive
import IndexTheory.Geometry.ExteriorMetricComponentDecay
import IndexTheory.Integration.ExteriorGlobalCurvatureEnergy
import IndexTheory.Integration.ExteriorEulerIntegralLimit
import IndexTheory.Geometry.ExteriorCollarChernGaussBonnet
import IndexTheory.Integration.OrthogonalExteriorBoundaryLimit

/-! # Chern–Gauss–Bonnet for an actual four-dimensional ALE end -/
noncomputable section
open Set Manifold MeasureTheory Metric Filter Module DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {Γ : Type} [Group Γ] [Finite Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : sphere (0 : E4) 1, ρ a (x : E4) = x → a = 1)
  (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
  {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
local notation "Ext" => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi R₀)) (isOpen_Ioi.preimage (continuous_norm : Continuous (norm : E4 → ℝ))))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : NormedAddCommGroup (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- Chern–Gauss–Bonnet on an oriented four-manifold with one actual orthogonal
ALE end. Finite rational homology, integrability of all three curvature terms,
and the Euler identity are conclusions. The metric decay is imposed only on
the actual lifted end metric beyond an independent radius. -/
theorem chernGaussBonnet_ale
    {K : Set M} (C₀ : Topology.SmoothBoundaryAtlas (𝓡 4) 4 K) (hK : IsCompact K)
    (e : ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hboundary : ∀ z : (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier, (e (z,⟨0,by simp⟩) : M) ∈ K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (p : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × ℝ) M ∞)
    (hsource : p.source = univ ×ˢ Ioi (0 : ℝ))
    (hp : ∀ (z : (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier) (r : ℝ) (hr : 0 < r),
      p (z,r) = (e (z,⟨r,hr.le⟩) : M))
    (hpos : ∀ (z : (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier)
      (t : ℝ) (ht : 0 < t), Orientation.map (Fin 4)
      ((p.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (show (z,t) ∈ p.source by rw [hsource]; exact ⟨mem_univ z,ht⟩)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
          (orthogonalSphereQuotientManifold ρ hdet hfree).orientation).orientation (z,t)) =
          o.orientation (p (z,t)))
    {A τ Rdecay : ℝ} (hA : 0 ≤ A) (hτ : 0 < τ)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : Ext, Rdecay ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen Ext (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p
          (by rw [hsource])) y - (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        A * ‖(x : E4)‖ ^ (-τ - (k : ℝ))) :
    let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    Homology.finiteHomologyType ℚ (TopCat.of M) ∧
    Integrable (riemannNormSq g) (riemannianVolumeMeasure (𝓡 4) M g) ∧
    Integrable (ricciNormSq g) (riemannianVolumeMeasure (𝓡 4) M g) ∧
    Integrable (fun x => metricScalarAt g x ^ 2) (riemannianVolumeMeasure (𝓡 4) M g) ∧
    Integrable (metricEulerDensity4 g) (riemannianVolumeMeasure (𝓡 4) M g) ∧
    (Homology.eulerChar ℚ (TopCat.of M) : ℝ) - (Nat.card Γ : ℝ)⁻¹ =
      ∫ x : M, metricEulerDensity4 g x ∂riemannianVolumeMeasure (𝓡 4) M g := by
  classical
  let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
  have hs : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source := by rw [hsource]
  have hRm := integrable_riemannNormSq_of_orthogonal_exterior_decay
    ρ hdet hfree R₀ hR₀ hK e hboundary hzero g p hsource hp hA hτ hdecay
  obtain ⟨hEuler,hEulerLim⟩ :=
    integrable_metricEulerDensity4_and_tendsto_of_orthogonal_exterior_decay
      ρ hdet hfree R₀ hR₀ hK e hboundary hzero g p hsource hp hA hτ hdecay
  refine ⟨(finiteHomologyType_and_eulerChar_exterior_collar C₀ hK e hboundary hzero ℚ).1,
    hRm,integrable_ricciNormSq_of_riemannNormSq g hRm,
    integrable_metricScalar_sq_of_riemannNormSq g hRm,hEuler,?_⟩
  let C (r : Ioi R₀) : Topology.SmoothBoundaryAtlas (𝓡 4) 4
      (exteriorCollarTruncation e (r.val-R₀)) :=
    Classical.choose (exists_chernGaussBonnet_exteriorCollarTruncation
      C₀ hK e hboundary hzero p hs hp g o (sub_pos.mpr r.property))
  have hBoundaryLim := AngularForm.tendsto_integral_four_outwardNormal_exteriorCollarTruncation
    ρ hdet hfree R₀ hR₀ hK.isClosed e hzero p hs hp g o hpos C hA hτ hdecay
  have hshift : Tendsto (fun r : Ioi R₀ => r.val-R₀) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using
      tendsto_atTop_add_const_right atTop (-R₀) (tendsto_Ioi_atTop.mp tendsto_id)
  have hsum := (hEulerLim.comp hshift).add hBoundaryLim
  have hχlim : Tendsto (fun _ : Ioi R₀ => (Homology.eulerChar ℚ (TopCat.of M) : ℝ))
      atTop (𝓝 ((∫ x : M, metricEulerDensity4 g x ∂riemannianVolumeMeasure (𝓡 4) M g) +
        (Nat.card Γ : ℝ)⁻¹)) := by
    apply hsum.congr'
    exact Filter.Eventually.of_forall (fun r => by
      have hc := Classical.choose_spec (exists_chernGaussBonnet_exteriorCollarTruncation
        C₀ hK e hboundary hzero p hs hp g o (sub_pos.mpr r.property))
      simpa only [C,integralTopFormOn,EulerForm.topFormDensity_four,Function.comp_apply] using hc.symm)
  have hχ := tendsto_nhds_unique hχlim tendsto_const_nhds
  linarith

/-- The one-ended ALE formula with the full-tensor curvature normalization 1/(32π²). -/
theorem chernGaussBonnet_ale_curvature
    {K : Set M} (C₀ : Topology.SmoothBoundaryAtlas (𝓡 4) 4 K) (hK : IsCompact K)
    (e : ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hboundary : ∀ z : (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier, (e (z,⟨0,by simp⟩) : M) ∈ K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (p : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × ℝ) M ∞)
    (hsource : p.source = univ ×ˢ Ioi (0 : ℝ))
    (hp : ∀ (z : (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier) (r : ℝ) (hr : 0 < r),
      p (z,r) = (e (z,⟨r,hr.le⟩) : M))
    (hpos : ∀ (z : (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier)
      (t : ℝ) (ht : 0 < t), Orientation.map (Fin 4)
      ((p.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (show (z,t) ∈ p.source by rw [hsource]; exact ⟨mem_univ z,ht⟩)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
          (orthogonalSphereQuotientManifold ρ hdet hfree).orientation).orientation (z,t)) =
          o.orientation (p (z,t)))
    {A τ Rdecay : ℝ} (hA : 0 ≤ A) (hτ : 0 < τ)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : Ext, Rdecay ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen Ext (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p
          (by rw [hsource])) y - (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        A * ‖(x : E4)‖ ^ (-τ - (k : ℝ))) :
    let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    (Homology.eulerChar ℚ (TopCat.of M) : ℝ) - (Nat.card Γ : ℝ)⁻¹ =
      (∫ x : M, riemannNormSq g x - 4 * ricciNormSq g x + metricScalarAt g x ^ 2
        ∂riemannianVolumeMeasure (𝓡 4) M g) / (32 * Real.pi ^ 2) := by
  let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
  simpa only [metricEulerDensity4,eulerDensity4,eulerPolynomial4,integral_div] using
    (chernGaussBonnet_ale ρ hdet hfree R₀ hR₀ C₀ hK e hboundary hzero g o p hsource hp hpos hA hτ hdecay).2.2.2.2.2

/-- The full one-ended ALE conclusion from the classical componentwise C²
coordinate decay of the actual metric. No operator-norm decay or regularity
of a coefficient extension across the inner boundary is assumed. -/
theorem chernGaussBonnet_ale_of_component_decay
    {K : Set M} (C₀ : Topology.SmoothBoundaryAtlas (𝓡 4) 4 K) (hK : IsCompact K)
    (e : ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hboundary : ∀ z : (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier, (e (z,⟨0,by simp⟩) : M) ∈ K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (p : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × ℝ) M ∞)
    (hsource : p.source = univ ×ˢ Ioi (0 : ℝ))
    (hp : ∀ (z : (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier) (r : ℝ) (hr : 0 < r),
      p (z,r) = (e (z,⟨r,hr.le⟩) : M))
    (hpos : ∀ (z : (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier)
      (t : ℝ) (ht : 0 < t), Orientation.map (Fin 4)
      ((p.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (show (z,t) ∈ p.source by rw [hsource]; exact ⟨mem_univ z,ht⟩)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
          (orthogonalSphereQuotientManifold ρ hdet hfree).orientation).orientation (z,t)) =
          o.orientation (p (z,t)))
    {A τ Rdecay : ℝ} (hA : 0 ≤ A) (hτ : 0 < τ)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : Ext, Rdecay ≤ ‖(x : E4)‖ →
      ∀ d : Fin k → Fin 4, ∀ i j : Fin 4,
      |iteratedFDeriv ℝ k (fun y =>
        (metricCoefficientsOnOpen Ext (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p
          (by rw [hsource])) y - (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ))
          ((EuclideanSpace.basisFun (Fin 4) ℝ) i)
          ((EuclideanSpace.basisFun (Fin 4) ℝ) j)) x
        (fun s => (EuclideanSpace.basisFun (Fin 4) ℝ) (d s))| ≤
          A * ‖(x : E4)‖ ^ (-τ - (k : ℝ))) :
    let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    Homology.finiteHomologyType ℚ (TopCat.of M) ∧
    Integrable (riemannNormSq g) (riemannianVolumeMeasure (𝓡 4) M g) ∧
    Integrable (ricciNormSq g) (riemannianVolumeMeasure (𝓡 4) M g) ∧
    Integrable (fun x => metricScalarAt g x ^ 2) (riemannianVolumeMeasure (𝓡 4) M g) ∧
    Integrable (metricEulerDensity4 g) (riemannianVolumeMeasure (𝓡 4) M g) ∧
    (Homology.eulerChar ℚ (TopCat.of M) : ℝ) - (Nat.card Γ : ℝ)⁻¹ =
      ∫ x : M, metricEulerDensity4 g x ∂riemannianVolumeMeasure (𝓡 4) M g := by
  obtain ⟨R₁,D,_,_,hD,hoperator⟩ :=
    exists_exterior_metric_coefficient_decay_of_scalar_components R₀
      (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p (by rw [hsource])) 2 hA hdecay
  exact chernGaussBonnet_ale ρ hdet hfree R₀ hR₀ C₀ hK e hboundary hzero
    g o p hsource hp hpos hD hτ hoperator

/-- For a Ricci-flat ALE four-manifold the full curvature energy is the Euler
characteristic defect times 32π². The defect is strictly positive precisely when
the actual Riemann curvature tensor is nonzero somewhere. -/
theorem chernGaussBonnet_ale_of_ricciFlat
    {K : Set M} (C₀ : Topology.SmoothBoundaryAtlas (𝓡 4) 4 K) (hK : IsCompact K)
    (e : ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hboundary : ∀ z : (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier, (e (z,⟨0,by simp⟩) : M) ∈ K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
    (p : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × ℝ) M ∞)
    (hsource : p.source = univ ×ˢ Ioi (0 : ℝ))
    (hp : ∀ (z : (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier) (r : ℝ) (hr : 0 < r),
      p (z,r) = (e (z,⟨r,hr.le⟩) : M))
    (hpos : ∀ (z : (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier)
      (t : ℝ) (ht : 0 < t), Orientation.map (Fin 4)
      ((p.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (show (z,t) ∈ p.source by rw [hsource]; exact ⟨mem_univ z,ht⟩)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
          (orthogonalSphereQuotientManifold ρ hdet hfree).orientation).orientation (z,t)) =
          o.orientation (p (z,t)))
    {A τ Rdecay : ℝ} (hA : 0 ≤ A) (hτ : 0 < τ)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : Ext, Rdecay ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen Ext (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p
          (by rw [hsource])) y - (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        A * ‖(x : E4)‖ ^ (-τ - (k : ℝ)))
    (hRic : IsRicciFlat g) :
    let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    (∫ x : M, riemannNormSq g x ∂riemannianVolumeMeasure (𝓡 4) M g) =
      (32 * Real.pi ^ 2) *
        ((Homology.eulerChar ℚ (TopCat.of M) : ℝ) - (Nat.card Γ : ℝ)⁻¹) ∧
    ((Nat.card Γ : ℝ)⁻¹ < (Homology.eulerChar ℚ (TopCat.of M) : ℝ) ↔
      ∃ x : M, metricRm04At g x ≠ 0) := by
  let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
  obtain ⟨_,hRm,_,_,_,hχ⟩ := chernGaussBonnet_ale ρ hdet hfree R₀ hR₀
    C₀ hK e hboundary hzero g o p hsource hp hpos hA hτ hdecay
  have hn : (Homology.eulerChar ℚ (TopCat.of M) : ℝ) - (Nat.card Γ : ℝ)⁻¹ =
      (∫ x : M, riemannNormSq g x ∂riemannianVolumeMeasure (𝓡 4) M g) /
        (32 * Real.pi ^ 2) := by
    simpa only [metricEulerDensity4_eq_riemannNormSq_of_ricci_eq_zero g _ (hRic _),
      integral_div] using hχ
  have hc : 0 < 32 * Real.pi ^ 2 := by positivity
  have he : (∫ x : M, riemannNormSq g x ∂riemannianVolumeMeasure (𝓡 4) M g) =
      (32 * Real.pi ^ 2) *
        ((Homology.eulerChar ℚ (TopCat.of M) : ℝ) - (Nat.card Γ : ℝ)⁻¹) := by
    calc
      _ = ((Homology.eulerChar ℚ (TopCat.of M) : ℝ) - (Nat.card Γ : ℝ)⁻¹) *
          (32 * Real.pi ^ 2) := ((eq_div_iff (ne_of_gt hc)).mp hn).symm
      _ = _ := mul_comm _ _
  refine ⟨he,?_⟩
  have hpos := integral_riemannNormSq_pos_iff g hRm
  rw [he,mul_pos_iff_of_pos_left hc] at hpos
  simpa only [sub_pos] using hpos

end IndexTheory
