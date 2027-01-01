import IndexTheory.Integration.OrthogonalEndCurvatureEnergy
import IndexTheory.Integration.OpenScalarIntegrability
import IndexTheory.Integration.EulerCurvatureIntegral
import IndexTheory.Topology.ExteriorCollarExhaustion

/-! # Global curvature integrability for finitely many actual ALE ends -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

private theorem compl_truncation_subset_component_tails
    {J M : Type*} {L : J → Type*} [TopologicalSpace M]
    [∀ j, TopologicalSpace (L j)] {K : Set M}
    (e : ((Σ j, L j) × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (p : ∀ j, OpenPartialHomeomorph (L j × ℝ) M)
    (hsource : ∀ j, (p j).source = univ ×ˢ Ioi (0 : ℝ))
    (hp : ∀ j z t (ht : 0 < t), p j (z,t) = (e (⟨j,z⟩,⟨t,ht.le⟩) : M))
    {T : ℝ} (hT : 0 ≤ T) :
    (exteriorCollarTruncation e T)ᶜ ⊆
      ⋃ j, {x | x ∈ (p j).target ∧ T < ((p j).symm x).2} := by
  intro x hx
  have hxK : x ∉ K := fun hk => hx (subset_exteriorCollarTruncation e T hk)
  let y : ↥((interior K)ᶜ) := ⟨x, fun hi => hxK (interior_subset hi)⟩
  let z := e.symm y
  have hrad : T < z.2.val := by
    by_contra hn
    exact hx (Or.inr ⟨z, le_of_not_gt hn, congrArg Subtype.val (e.apply_symm_apply y)⟩)
  have hpos : 0 < z.2.val := hT.trans_lt hrad
  have hs : (z.1.2,z.2.val) ∈ (p z.1.1).source := by
    rw [hsource]
    exact ⟨mem_univ _,hpos⟩
  have he : p z.1.1 (z.1.2,z.2.val) = x := by
    rw [hp _ _ _ hpos]
    exact congrArg Subtype.val (e.apply_symm_apply y)
  refine mem_iUnion.mpr ⟨z.1.1, he ▸ (p z.1.1).map_source hs, ?_⟩
  rw [← he, (p z.1.1).left_inv hs]
  exact hrad

variable {J : Type} [Finite J] {Γ : J → Type} [∀ j, Group (Γ j)] [∀ j, Finite (Γ j)]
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

/-- Independent positive C² decay orders on finitely many actual ends imply
square integrability of the original curvature on the whole manifold. The
single compact core and the end charts are tied to the same exterior collar. -/
theorem integrable_riemannNormSq_of_finite_orthogonal_exterior_decay
    {K : Set M} (hK : IsCompact K)
    (e : ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (g : SmoothRiemannianMetric (𝓡 4) M)
    (p : ∀ j, PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ((orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ) M ∞)
    (hsource : ∀ j, (p j).source = univ ×ˢ Ioi (0 : ℝ))
    (hp : ∀ j z t (ht : 0 < t), p j (z,t) = (e (⟨j,z⟩,⟨t,ht.le⟩) : M))
    {C τ Rdecay : J → ℝ} (hC : ∀ j, 0 ≤ C j) (hτ : ∀ j, 0 < τ j)
    (hdecay : ∀ j (k : ℕ), k ≤ 2 → ∀ x : Ext j, Rdecay j ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen (Ext j) (orthogonalExteriorMetric (ρ j) (hdet j) (hfree j)
          (R₀ j) (hR₀ j) g (p j) (by rw [hsource])) y -
            (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C j * ‖(x : E4)‖ ^ (-τ j - (k : ℝ))) :
    let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    Integrable (riemannNormSq g) (riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) := by
  let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
  let U (j : J) : TopologicalSpace.Opens M := ⟨(p j).target,(p j).open_target⟩
  let (j : J) : SigmaCompactSpace (U j) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen (𝓡 4) (U j).isOpen)
  have hend (j : J) := exists_end_riemannNormSq_integrable_tail_of_coefficient_decay
    (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) g (p j) (hsource j) (hC j) (hτ j) (hdecay j)
  choose S D hS hSone hD htail using hend
  obtain ⟨B,hB⟩ := (finite_range (fun j => S j - R₀ j)).bddAbove
  let T := max 0 B
  have hT : 0 ≤ T := le_max_left _ _
  let tail (j : J) : Set M := {x | x ∈ (p j).target ∧ T < ((p j).symm x).2}
  have htailInt (j : J) : IntegrableOn (riemannNormSq g) (tail j)
      (riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) := by
    have hbound : S j ≤ T + R₀ j := by
      have hb := hB (mem_range_self j)
      have hBT : B ≤ T := le_max_right _ _
      linarith
    have hi := (htail j (T+R₀ j) hbound).1
    have hopen : IsOpen (tail j) := by
      exact ((p j).symm.contMDiffOn_toFun.continuousOn.snd.isOpen_inter_preimage
        (p j).open_target isOpen_Ioi)
    have hpre : (Subtype.val : U j → M) ⁻¹' tail j =
        {y : U j | T + R₀ j < ((p j).symm y.val).2 + R₀ j} := by
      ext y
      change (y.val ∈ (p j).target ∧ T < ((p j).symm y.val).2) ↔
        T + R₀ j < ((p j).symm y.val).2 + R₀ j
      have hy : y.val ∈ (p j).target := y.property
      simp only [hy,true_and,add_lt_add_iff_right]
    have hrestrict : (fun y : U j => riemannNormSq g y.val) =
        riemannNormSq (g.restrictOpen (U j)) := by
      funext y
      exact (riemannNormSq_restrictOpen g (U j) y).symm
    have hiff := integrableOn_restrictOpen_iff g (U j)
      (riemannNormSq_contMDiff g).continuous.measurable hopen.measurableSet
    rw [hpre,hrestrict,inter_eq_left.mpr (fun _ hx => hx.1)] at hiff
    exact hiff.mp hi
  have hcover := compl_truncation_subset_component_tails e
    (fun j => (p j).toOpenPartialHomeomorph) hsource hp hT
  have hends := (integrableOn_finite_iUnion.mpr htailInt).mono_set hcover
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hcore := integrableOn_riemannNormSq_of_isCompact g
    (μ := riemannianVolumeMeasure (I := 𝓡 4) (M := M) g)
    (isCompact_exteriorCollarTruncation hK e T)
  simpa only [union_compl_self,integrableOn_univ] using
    (integrableOn_union.mpr ⟨hcore,hends⟩)

end IndexTheory
