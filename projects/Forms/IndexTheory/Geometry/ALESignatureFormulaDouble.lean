import IndexTheory.Geometry.ALEProductNeck
import IndexTheory.Geometry.ALEProductCollarInputs
import IndexTheory.Geometry.ALECanonicalBoundarySignature
import IndexTheory.Topology.SigmaCollarAssembly
import IndexTheory.Topology.ExteriorCollarFrontier
import IndexTheory.Geometry.ProductNeckAPSNoncompact

/-!
# The ALE signature formula (E06) from the compact product-neck APS theorem

For large `R`, the truncation `K_{8R}` (neck `aleNeck` at `T = 8R`, isometric for the conformal
collar metric `ĝ_R`) sits, with its neck, inside the interior of `K_{32R}`. The double of `K_{32R}`
(`NeckDouble.DoubleExists`) and the compact theorem `B08.ProductNeckAPS` give
`σ(K_{8R}) = ∫_{K_{8R}} L₁(ĝ_R) − η_ev(Σ_j S³/Γ_j)` (`productNeckAPS_of_double`). With the collar
shift `4R → 8R`, `L₁(ĝ_R) = 0` beyond `4R` and `η(∂K_{4R}) = Σ_j η(S³/Γ_j)`, this is the hypothesis
`hAPS` of `aleSignatureFormula_of_compactAPS_canonical_unconditional`, which yields E06.
-/

noncomputable section

open Set Filter Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)

section E06Double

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

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include hR₀ hsource hp in
/-- **The compact APS input of E06 at one radius**, from the compact product-neck theorem and the
double: `σ(K_{4R}) = ∫_{K_{4R}} L₁(ĝ_R) − η(∂K_{4R})`. -/
theorem aleAPS_of_productNeckAPS (hAPS : B08.ProductNeckAPS) (hD : NeckDouble.DoubleExists)
    [Nonempty J] (hK : IsCompact K)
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
    (Cat : ∀ T : ℝ, Topology.SmoothBoundaryAtlas (𝓡 4) 4 (exteriorCollarTruncation e T))
    {R : ℝ} (hR0 : 0 < R) (hR : ∀ j, R₀ j < R) :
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
            ((Cat (4 * R)).orientation o)) := by
  intro _ _ _ _ _
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  have : Nonempty (Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) :=
    ⟨⟨j₀, orthogonalSphereProjection (ρ j₀) (hdet j₀) (hfree j₀)
      ⟨EuclideanSpace.single 0 1, by simp⟩⟩⟩
  obtain ⟨P, hPS, hPmap, -, -⟩ := exists_partialDiffeomorph_sigma_collar e p hsource hp
  have hPe : ∀ x (t : ℝ) (ht : 0 < t), P (x, t) = (e (x, ⟨t, ht.le⟩) : M) := by
    rintro ⟨j, z⟩ t ht
    rw [hPmap, hp _ _ _ ht]
  obtain ⟨h, hh⟩ := ALEInputs.exists_sigmaRoundMetric ρ hdet hfree R₀ hR₀ e p hsource hp g hK
    hzero o hpos hR0 hR
  set oY := Topology.manifoldOrientationUnion (by simp)
    (fun j => (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation) with hoY
  set gR := aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R with hgR
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- the two necks
  have hb₁ : ∀ j, 0 < 32 * R + R₀ j := fun j => by linarith [hR₀ j]
  have hb : ∀ j, 0 < 8 * R + R₀ j := fun j => by linarith [hR₀ j]
  have hT₁ : ∀ j, R₀ j < 32 * R := fun j => by linarith [hR j]
  have hT : ∀ j, R₀ j < 8 * R := fun j => by linarith [hR j]
  have hK₁ := isCompact_exteriorCollarTruncation hK e (32 * R)
  have hK₈ := isCompact_exteriorCollarTruncation hK e (8 * R)
  obtain ⟨x₀⟩ := this
  have hne₁ : (exteriorCollarTruncation e (32 * R)).Nonempty :=
    ⟨e (x₀, ⟨0, mem_Ici.mpr le_rfl⟩), Or.inr ⟨(x₀, ⟨0, mem_Ici.mpr le_rfl⟩), by
      change (0 : ℝ) ≤ 32 * R
      linarith, rfl⟩⟩
  -- `K_{8R}` and its neck lie in the interior of `K_{32R}`
  have hint : interior (exteriorCollarTruncation e (32 * R)) =
      {x | exteriorCollarRadius e x < 32 * R} :=
    interior_exteriorCollarTruncation hK.isClosed e hzero (by linarith)
  have hsub : exteriorCollarTruncation e (8 * R) ⊆ interior (exteriorCollarTruncation e (32 * R)) := by
    rw [hint, exteriorCollarTruncation_eq_radius_sublevel e hzero (by linarith)]
    intro x hx
    change exteriorCollarRadius e x ≤ 8 * R at hx
    change exteriorCollarRadius e x < 32 * R
    linarith
  have hneck : ALENeck.aleNeck P R₀ (8 * R) hb '' (univ ×ˢ Ioo (-Real.log 2) (Real.log 2)) ⊆
      interior (exteriorCollarTruncation e (32 * R)) := by
    rintro _ ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩
    have hτ := ALENeck.collarTime_pos R₀ hR₀ hT x.1 hs
    rw [hint, ALENeck.aleNeck_apply, hPe _ _ hτ]
    change exteriorCollarRadius e (e (x, ⟨_, hτ.le⟩)) < 32 * R
    rw [exteriorCollarRadius_apply e hzero]
    change (8 * R + R₀ x.1) * Real.exp s - R₀ x.1 < 32 * R
    have he : Real.exp s < 2 := by
      have := Real.exp_lt_exp.mpr hs.2
      rwa [Real.exp_log two_pos] at this
    have := hR x.1
    nlinarith [hR₀ x.1, Real.exp_pos s]
  -- the product-neck APS theorem for `K_{8R}` in `M`
  have key := NeckDouble.productNeckAPS_of_double hAPS hD gR o h oY
    (ALENeck.aleNeck P R₀ (32 * R) hb₁) hl2 (ALENeck.source_aleNeck P R₀ hb₁ hR₀ hT₁ hPS)
    hK₁ hne₁
    (fun z t ht => ALENeck.aleNeck_mem_iff P R₀ hb₁ e hzero hPe hR₀ hT₁ z ht)
    (ALENeck.frontier_truncation_subset P R₀ hb₁ e hzero hPe hK.isClosed (by linarith))
    (fun z t ht => ALENeck.aleNeck_orientation P R₀ hb₁ p hsource hPmap hPS hR₀ hT₁ h o hpos z t ht)
    (ALENeck.aleNeck_isometry P R₀ hb₁ hR₀ e p hsource hp hPmap hPS hR0 hR (by linarith) hT₁ h hh g)
    (ALENeck.aleNeck P R₀ (8 * R) hb) hl2 (ALENeck.source_aleNeck P R₀ hb hR₀ hT hPS) hK₈
    (fun z t ht => ALENeck.aleNeck_mem_iff P R₀ hb e hzero hPe hR₀ hT z ht)
    (ALENeck.frontier_truncation_subset P R₀ hb e hzero hPe hK.isClosed (by linarith))
    (fun z t ht => ALENeck.aleNeck_orientation P R₀ hb p hsource hPmap hPS hR₀ hT h o hpos z t ht)
    (ALENeck.aleNeck_isometry P R₀ hb hR₀ e p hsource hp hPmap hPS hR0 hR le_rfl hT h hh g)
    hsub hneck (Cat (8 * R))
  simp only at key
  -- assemble
  have hshift := canonicalTruncationClass_shift ρ hdet hfree e p hsource hp hK hzero o hpos Cat
    (T := 4 * R) (T' := 8 * R) (by linarith) (by linarith)
  have hsig : truncationSignature ρ hdet hfree e (4 * R)
      (canonicalTruncationClass ρ hdet hfree e hK o Cat (4 * R)) =
      truncationSignature ρ hdet hfree e (8 * R)
        (canonicalTruncationClass ρ hdet hfree e hK o Cat (8 * R)) := by
    rw [hshift, truncationSignature_shift ρ hdet hfree e hK.isClosed hzero]
  have hcan := truncationSignature_canonical_eq ρ hdet hfree e hK o Cat (8 * R)
  simp only at hcan
  have hI := ALEInputs.setIntegral_truncation_eq ρ hdet hfree R₀ hR₀ e p hsource hp g hK o hR0 hR
    (T := 8 * R) (by linarith)
  have hη := ALEInputs.etaEvenReal_sigmaRound ρ hdet hfree h hh
  have hηb := (etaEven_aleTruncationBoundary_unconditional ρ hdet hfree R₀ hR₀ e p hsource hp g hK
    hzero o hpos hR0 hR (T := 4 * R) (by linarith) (fun j => by linarith [hR₀ j]) (Cat (4 * R))).1
  rw [hsig, hcan, hηb, ← hη, ← hI]
  have key' := congrArg (fun r : ℝ => (r : ℂ)) key
  push_cast at key' ⊢
  exact key'

local notation "Ext" j => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi (R₀ j)))
  (isOpen_Ioi.preimage continuous_norm))

include hR₀ hsource hp in
/-- **E06: the ALE signature formula**, from the compact product-neck APS theorem
(`B08.ProductNeckAPS`) and the double (`NeckDouble.DoubleExists`):
`σ(K_{T₀}) + Σ_j η_ev(S³/Γ_j) = ∫_M L₁(g)` for the canonical relative classes. -/
theorem aleSignatureFormula_of_productNeckAPS (hAPS : B08.ProductNeckAPS)
    (hD : NeckDouble.DoubleExists) [Nonempty J] (hK : IsCompact K)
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
    (Cat : ∀ T : ℝ, Topology.SmoothBoundaryAtlas (𝓡 4) 4 (exteriorCollarTruncation e T)) :
    let _ : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    ∀ T₀ : ℝ, 0 < T₀ →
      (truncationSignature ρ hdet hfree e T₀
          (canonicalTruncationClass ρ hdet hfree e hK o Cat T₀) : ℂ) +
          ∑ j, etaEven (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
            (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation =
        ((∫ x, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g : ℝ) :
          ℂ) := by
  refine aleSignatureFormula_of_compactAPS_canonical_unconditional ρ hdet hfree R₀ hR₀ e p hsource
    hp g hK hzero o hpos hC hτ hdecay Cat ?_
  refine eventually_atTop.mpr ⟨(∑ j, |R₀ j|) + 1, fun R hR => ?_⟩
  have hRj : ∀ j, R₀ j < R := fun j => by
    have h1 : R₀ j ≤ |R₀ j| := le_abs_self _
    have h2 : |R₀ j| ≤ ∑ i, |R₀ i| :=
      Finset.single_le_sum (f := fun i => |R₀ i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    linarith
  have hR0 : 0 < R := by
    have : 0 ≤ ∑ i, |R₀ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  exact aleAPS_of_productNeckAPS ρ hdet hfree R₀ hR₀ e p hsource hp g hAPS hD hK hzero o hpos Cat
    hR0 hRj

end E06Double

end IndexTheory
