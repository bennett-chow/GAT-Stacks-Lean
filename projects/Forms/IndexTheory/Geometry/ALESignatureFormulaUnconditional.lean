import IndexTheory.Geometry.ALECanonicalTruncationClass
import IndexTheory.Geometry.EtaEvenSmallTimeUnconditional3

/-!
# The ALE boundary eta and signature-formula reductions without a Mellin hypothesis

`integrableOn_etaEven_integrand` (the `c₁ = 0` small-time bound) says the Mellin integral defining
`etaEven` converges on every closed oriented Riemannian three-manifold
(`mellinConvergent_signedHeatTrace_evenSigEigenvalue`). So the Mellin hypothesis `hm` can be dropped
from `etaEven_sigma`, `etaEven_aleTruncationBoundary`, `aleSignatureFormula_of_compactAPS` and
`aleSignatureFormula_of_compactAPS_canonical`.
-/

noncomputable section

open Set Filter Bundle Manifold Module DifferentialGeometry
open MeasureTheory DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators Topology

namespace IndexTheory

section MellinUnconditional
open IndexTheory.SpectralEta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- **The Mellin integral defining `etaEven` converges** on every closed oriented Riemannian
three-manifold: `∫₀^∞ t^{-1/2} Σ sign(λ) e^{-tλ²} dt` is absolutely convergent. -/
theorem mellinConvergent_signedHeatTrace_evenSigEigenvalue (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    MellinConvergent (signedHeatTrace (evenSigEigenvalue g o)) ((0 + 1) / 2) := by
  unfold MellinConvergent
  refine (integrableOn_etaEven_integrand g o).congr_fun (fun t (ht : 0 < t) => ?_) measurableSet_Ioi
  have h : ((0 : ℂ) + 1) / 2 - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [h, smul_eq_mul]
  dsimp only
  rw [Complex.ofReal_cpow ht.le]

end MellinUnconditional

section SigmaEtaUnconditional
open IndexTheory.SpectralEta

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] [Nonempty H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : ι → Type} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)] [∀ i, T2Space (X i)] [∀ i, CompactSpace (X i)]

/-- **Additivity of the even eta invariant over a finite disjoint union** (and of the reduced
invariant), with no Mellin hypothesis. -/
theorem etaEven_sigma_unconditional (g : SmoothRiemannianMetric I (Σ i, X i))
    (q : ∀ i, SmoothRiemannianMetric I (X i))
    (hg : ∀ i x v w, g.inner ⟨i, x⟩ v w = (q i).inner x v w)
    (o : ∀ i, ManifoldOrientation I (X i) 3) (hdim : Module.finrank ℝ E = 3) :
    etaEven g (Topology.manifoldOrientationUnion hdim o) = ∑ i, etaEven (q i) (o i) ∧
      reducedEtaEven g (Topology.manifoldOrientationUnion hdim o) =
        ∑ i, reducedEtaEven (q i) (o i) :=
  etaEven_sigma g q hg o hdim fun i => mellinConvergent_signedHeatTrace_evenSigEigenvalue (q i) (o i)

end SigmaEtaUnconditional

local notation "E4" => EuclideanSpace ℝ (Fin 4)

section ALEBoundaryEtaUnconditional

open IndexTheory.SpectralEta DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {J : Type} [Fintype J] {Γ : J → Type} [∀ j, Group (Γ j)] [∀ j, Finite (Γ j)]
  (ρ : ∀ j, Γ j →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ j a, LinearMap.det (ρ j a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ j (a : Γ j) (x : Metric.sphere (0 : E4) 1), ρ j a (x : E4) = x → a = 1)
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

/-- **`η(∂K_T) = Σ_j η(S³/Γ_j)`, unconditionally** (no Mellin hypothesis), together with the
reduced invariant and the kernel dimension. -/
theorem etaEven_aleTruncationBoundary_unconditional [Nonempty J] (hK : IsCompact K)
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
    {R T : ℝ} (hR0 : 0 < R) (hR : ∀ j, R₀ j < R) (hT : 0 < T) (hTR : ∀ j, 4 * R ≤ T + R₀ j)
    (C : Topology.SmoothBoundaryAtlas (𝓡 4) 4 (exteriorCollarTruncation e T)) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace (exteriorCollarTruncation e T) :=
      isCompact_iff_compactSpace.mp (isCompact_exteriorCollarTruncation hK e T)
    let _ : CompactSpace (BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e T)) :=
      isCompact_iff_compactSpace.mp
        (((𝓡∂ 4).isClosed_boundary (M := exteriorCollarTruncation e T) (n := ∞) (by simp)).isCompact)
    etaEven (inducedMetric
        (C.inducedMetric (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)))
        (boundaryOrientation
          (C.inducedMetric (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R))
          (C.orientation o)) =
      ∑ j, etaEven (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
        (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation ∧
    reducedEtaEven (inducedMetric
        (C.inducedMetric (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)))
        (boundaryOrientation
          (C.inducedMetric (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R))
          (C.orientation o)) =
      ∑ j, reducedEtaEven (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
        (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation ∧
    kernelDimEven (inducedMetric
        (C.inducedMetric (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)))
        (boundaryOrientation
          (C.inducedMetric (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R))
          (C.orientation o)) =
      ∑ j, kernelDimEven (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
        (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation :=
  etaEven_aleTruncationBoundary ρ hdet hfree R₀ hR₀ e p hsource hp g hK hzero o hpos hR0 hR hT hTR C
    fun _ => mellinConvergent_signedHeatTrace_evenSigEigenvalue _ _

end ALEBoundaryEtaUnconditional

section E06Unconditional

open IndexTheory.SpectralEta IndexTheory.DeRham DifferentialGeometry.Topology.SingularPair
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

private local instance : NormedAddCommGroup (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

variable {J : Type} [Fintype J] {Γ : J → Type} [∀ j, Group (Γ j)] [∀ j, Finite (Γ j)]
  (ρ : ∀ j, Γ j →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ j a, LinearMap.det (ρ j a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ j (a : Γ j) (x : Metric.sphere (0 : E4) 1), ρ j a (x : E4) = x → a = 1)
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

local notation "Ext" j => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi (R₀ j)))
  (isOpen_Ioi.preimage continuous_norm))

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **E06 reduction to the compact APS theorem, without the Mellin hypothesis.** -/
theorem aleSignatureFormula_of_compactAPS_unconditional [Nonempty J] (hK : IsCompact K)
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
    {C τ Rdecay : J → ℝ} (hC : ∀ j, 0 ≤ C j) (hτ : ∀ j, 0 < τ j)
    (hdecay : ∀ j (k : ℕ), k ≤ 2 → ∀ x : Ext j, Rdecay j ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen (Ext j) (orthogonalExteriorMetric (ρ j) (hdet j) (hfree j)
          (R₀ j) (hR₀ j) g (p j) (by rw [hsource j])) y -
            (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C j * ‖(x : E4)‖ ^ (-τ j - (k : ℝ)))
    (c : ∀ T : ℝ,
      (pair (TopCat.of (exteriorCollarTruncation e T)) (truncationBoundary e T)).homology
        (C := ModuleCat.{0} ℝ) (ModuleCat.of ℝ (ULift.{0} ℝ)) (2 * 2))
    (hc : ∀ (T T' : ℝ) (hT : 0 < T) (hT' : 0 < T'), c T' =
      SSetPair.homologyMap (pairIsoOfHomeomorph (truncationShift e hK.isClosed hzero hT hT')
        (truncationShift_image_boundary e hK.isClosed hzero hT hT')).hom
        (ModuleCat.of ℝ (ULift.{0} ℝ)) (2 * 2) (c T))
    (Cat : ∀ T : ℝ, Topology.SmoothBoundaryAtlas (𝓡 4) 4 (exteriorCollarTruncation e T))
    (hAPS : ∀ᶠ R in atTop,
      let _ : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
      let _ := (Cat (4 * R)).toChartedSpace
      let _ := (Cat (4 * R)).isManifold
      let _ : CompactSpace (exteriorCollarTruncation e (4 * R)) :=
        isCompact_iff_compactSpace.mp (isCompact_exteriorCollarTruncation hK e (4 * R))
      let _ : CompactSpace (BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e (4 * R))) :=
        isCompact_iff_compactSpace.mp
          (((𝓡∂ 4).isClosed_boundary (M := exteriorCollarTruncation e (4 * R)) (n := ∞)
            (by simp)).isCompact)
      (truncationSignature ρ hdet hfree e (4 * R) (c (4 * R)) : ℂ) =
        ((∫ x in exteriorCollarTruncation e (4 * R), metricSignatureDensity4
            (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) o x
            ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M)
              (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) : ℝ) : ℂ) -
          etaEven (inducedMetric ((Cat (4 * R)).inducedMetric
              (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)))
            (boundaryOrientation ((Cat (4 * R)).inducedMetric
              (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R))
              ((Cat (4 * R)).orientation o))) :
    let _ : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    ∀ T₀ : ℝ, 0 < T₀ →
      (truncationSignature ρ hdet hfree e T₀ (c T₀) : ℂ) +
          ∑ j, etaEven (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
            (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation =
        ((∫ x, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g : ℝ) : ℂ) :=
  aleSignatureFormula_of_compactAPS ρ hdet hfree R₀ hR₀ e p hsource hp g hK hzero o hpos hC hτ hdecay c
    hc Cat hAPS fun _ => mellinConvergent_signedHeatTrace_evenSigEigenvalue _ _

/-- **E06 with the canonical relative classes, without the Mellin hypothesis.** *The compact APS
signature theorem for the truncations remains the hypothesis `hAPS`.* -/
theorem aleSignatureFormula_of_compactAPS_canonical_unconditional [Nonempty J] (hK : IsCompact K)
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
    {C τ Rdecay : J → ℝ} (hC : ∀ j, 0 ≤ C j) (hτ : ∀ j, 0 < τ j)
    (hdecay : ∀ j (k : ℕ), k ≤ 2 → ∀ x : Ext j, Rdecay j ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen (Ext j) (orthogonalExteriorMetric (ρ j) (hdet j) (hfree j)
          (R₀ j) (hR₀ j) g (p j) (by rw [hsource j])) y -
            (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C j * ‖(x : E4)‖ ^ (-τ j - (k : ℝ)))
    (Cat : ∀ T : ℝ, Topology.SmoothBoundaryAtlas (𝓡 4) 4 (exteriorCollarTruncation e T))
    (hAPS : ∀ᶠ R in atTop,
      let _ : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
      let _ := (Cat (4 * R)).toChartedSpace
      let _ := (Cat (4 * R)).isManifold
      let _ : CompactSpace (exteriorCollarTruncation e (4 * R)) :=
        isCompact_iff_compactSpace.mp (isCompact_exteriorCollarTruncation hK e (4 * R))
      let _ : CompactSpace (BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e (4 * R))) :=
        isCompact_iff_compactSpace.mp
          (((𝓡∂ 4).isClosed_boundary (M := exteriorCollarTruncation e (4 * R)) (n := ∞)
            (by simp)).isCompact)
      (truncationSignature ρ hdet hfree e (4 * R)
          (canonicalTruncationClass ρ hdet hfree e hK o Cat (4 * R)) : ℂ) =
        ((∫ x in exteriorCollarTruncation e (4 * R), metricSignatureDensity4
            (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) o x
            ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M)
              (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) : ℝ) : ℂ) -
          etaEven (inducedMetric ((Cat (4 * R)).inducedMetric
              (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)))
            (boundaryOrientation ((Cat (4 * R)).inducedMetric
              (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R))
              ((Cat (4 * R)).orientation o))) :
    let _ : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    ∀ T₀ : ℝ, 0 < T₀ →
      (truncationSignature ρ hdet hfree e T₀
          (canonicalTruncationClass ρ hdet hfree e hK o Cat T₀) : ℂ) +
          ∑ j, etaEven (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
            (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation =
        ((∫ x, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g : ℝ) :
          ℂ) :=
  aleSignatureFormula_of_compactAPS_canonical ρ hdet hfree R₀ hR₀ e p hsource hp g hK hzero o hpos hC hτ
    hdecay Cat hAPS fun _ => mellinConvergent_signedHeatTrace_evenSigEigenvalue _ _

end E06Unconditional

end IndexTheory
