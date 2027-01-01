import IndexTheory.Geometry.ALESignatureFormulaUnconditional
import IndexTheory.Geometry.EtaEvenReal

/-!
# Small inputs for the ALE signature formula from the product-collar APS theorem

* `setIntegral_truncation_eq`: `∫_{K_T} L₁(ĝ_R) = ∫_{K_{4R}} L₁(ĝ_R)` for `T ≥ 4R`, since `L₁(ĝ_R) = 0`
  where `r > 2R`;
* `exists_sigmaRoundMetric`: a metric on `Σ_j S³/Γ_j` restricting to the round metrics;
* `etaEvenReal_sigmaRound`: its even eta invariant (union orientation) is `Σ_j η_ev(S³/Γ_j)`.
-/

noncomputable section

open Set Filter Bundle Manifold Module DifferentialGeometry
open MeasureTheory DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators Topology

namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)

namespace ALEInputs

open IndexTheory.SpectralEta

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

private local instance instMeasMA : MeasurableSpace M := borel M
private local instance instBorelMA : BorelSpace M := ⟨rfl⟩

/-- `∫_{K_T} L₁(ĝ_R) = ∫_{K_{4R}} L₁(ĝ_R)` for `T ≥ 4R`. -/
theorem setIntegral_truncation_eq [SigmaCompactSpace M] (hK : IsCompact K)
    (o : ManifoldOrientation (𝓡 4) M 4) {R T : ℝ} (hR0 : 0 < R) (hR : ∀ j, R₀ j < R)
    (hT : 4 * R ≤ T) :
    ∫ x in exteriorCollarTruncation e T, metricSignatureDensity4
        (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) o x
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M)
          (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) =
      ∫ x in exteriorCollarTruncation e (4 * R), metricSignatureDensity4
        (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) o x
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M)
          (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) := by
  have hTc : IsCompact (exteriorCollarTruncation e T) := isCompact_exteriorCollarTruncation hK e T
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hTc.isClosed.measurableSet
    (monotone_exteriorCollarTruncation e hT) ?_
  rintro y ⟨hyT, hy4⟩
  rcases hyT with hyK | ⟨⟨⟨j, z⟩, ⟨t, ht0⟩⟩, htT, rfl⟩
  · exact absurd (subset_exteriorCollarTruncation e (4 * R) hyK) hy4
  · have ht : 4 * R < t := by
      by_contra hle
      exact hy4 (Or.inr ⟨(⟨j, z⟩, ⟨t, ht0⟩), not_lt.mp hle, rfl⟩)
    have htpos : 0 < t := by linarith
    have hpy : p j (z, t) = (e (⟨j, z⟩, ⟨t, ht0⟩) : M) := hp j z t htpos
    have hsrc : (z, t) ∈ (p j).source := by rw [hsource]; exact ⟨mem_univ _, htpos⟩
    have hyE : (e (⟨j, z⟩, ⟨t, ht0⟩) : M) ∈ aleEnd ρ hdet hfree p j := by
      rw [← hpy]; exact (p j).map_source hsrc
    have hsym : (p j).symm (e (⟨j, z⟩, ⟨t, ht0⟩) : M) = (z, t) := by
      rw [← hpy]; exact (p j).left_inv hsrc
    refine metricSignatureDensity4_aleConformalCollarMetric_eq_zero ρ hdet hfree R₀ hR₀ e p hsource hp
      g hR0 hR o j hyE ?_
    rw [hsym]
    linarith [hR₀ j]

include hR₀ hp g in
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary in
/-- A metric on `Σ_j S³/Γ_j` restricting to the round metric on every component. -/
theorem exists_sigmaRoundMetric [Nonempty J] (hK : IsCompact K)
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
    {R : ℝ} (hR0 : 0 < R) (hR : ∀ j, R₀ j < R) :
    ∃ h : SmoothRiemannianMetric (𝓡 3)
        (Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier),
      ∀ j z v w, h.inner ⟨j, z⟩ v w =
        (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j)).inner z v w := by
  have hT : (0 : ℝ) < 4 * R := by linarith
  obtain ⟨-, -, C, -⟩ := aleTruncation_smoothBoundary ρ hdet hfree e p hsource hp hK hzero hT
  let _ := C.toChartedSpace
  let _ := C.isManifold
  obtain ⟨F, -, -, hmet⟩ := exists_aleBoundaryDiffeomorph_round ρ hdet hfree R₀ hR₀ e p hsource
    hp g hK hzero o hpos hR0 hR hT (fun j => by linarith [hR₀ j]) C
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3))
      (BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e (4 * R))) :=
    inferInstanceAs (ChartedSpace (HasSmoothBoundary.boundaryModelH (𝓡∂ 4)) _)
  let _ : IsManifold (𝓡 3) ∞ (BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e (4 * R))) :=
    inferInstanceAs (IsManifold (HasSmoothBoundary.boundaryModel (𝓡∂ 4)) ∞ _)
  let F' : (Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier)
      ≃ₘ⟮𝓡 3, 𝓡 3⟯ BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e (4 * R)) := F
  let gB : SmoothRiemannianMetric (𝓡 3)
      (BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e (4 * R))) :=
    inducedMetric (C.inducedMetric (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R))
  refine ⟨Diffeomorph.pullbackMetricCross gB F', fun j z v w => ?_⟩
  refine (Diffeomorph.pullbackMetricCross_inner gB F' ⟨j, z⟩ v w).trans ?_
  have e1 : ∀ u : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) (𝓡 3) F' ⟨j, z⟩ u =
      mfderiv (𝓡 3) (HasSmoothBoundary.boundaryModel (𝓡∂ 4)) (fun z' => F ⟨j, z'⟩) z u := by
    intro u
    have hc := mfderiv_comp_apply (I := 𝓡 3) (I' := 𝓡 3)
      (I'' := HasSmoothBoundary.boundaryModel (𝓡∂ 4)) z
      (F.contMDiff.mdifferentiableAt (by simp))
      ((Topology.isLocalDiffeomorph_sigmaMk (I := 𝓡 3) (n := ∞)
        (M := fun j => (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier)
          j).contMDiff.mdifferentiableAt (by simp)) u
    rw [mfderiv_sigmaMk_eq_id] at hc
    exact hc.symm
  rw [e1 v, e1 w]
  exact hmet j z v w

/-- The even eta invariant of `Σ_j S³/Γ_j` (round metrics, union orientation) is the sum over the
ends. -/
theorem etaEvenReal_sigmaRound
    (h : SmoothRiemannianMetric (𝓡 3)
      (Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier))
    (hg : ∀ j z v w, h.inner ⟨j, z⟩ v w =
      (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j)).inner z v w) :
    ((etaEvenReal h (Topology.manifoldOrientationUnion (by simp)
        (fun j => (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation)) : ℝ) : ℂ) =
      ∑ j, etaEven (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
        (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation := by
  classical
  rw [etaEvenReal_coe]
  exact (etaEven_sigma_unconditional h _ hg _ (by simp)).1

end ALEInputs

end IndexTheory
