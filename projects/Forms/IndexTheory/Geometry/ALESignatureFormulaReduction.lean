import IndexTheory.Geometry.ALEBoundaryEta
import IndexTheory.Geometry.ALETruncationSignatureIntegral
import IndexTheory.Topology.ImageCupPairingSignatureInvariance

/-!
# The ALE signature formula, assuming the compact APS theorem (reduction for E06)

**This file does not prove the APS index theorem.** The compact Atiyah–Patodi–Singer
signature theorem for the truncations `K_T` is an explicit *hypothesis* (`hAPS`) of
`aleSignatureFormula_of_compactAPS`. From it, together with

* collar-shift invariance of the signature of the image cup pairing of `(K_T, ∂K_T)` (for a
  relative class family `c_T` assumed compatible with the collar shift),
* `η_even(∂K_T) = Σ_j η_even(S³/Γ_j)` for the conformal collar metric (assuming the Mellin
  integral defining `η_even` converges on each end), and
* `∫_{K_{4R}} L₁(ĝ_R) dV_{ĝ_R} → ∫_M L₁(g) dV_g`,

uniqueness of limits gives `sig(K_{T₀}, c_{T₀}) + Σ_j η_even(S³/Γ_j) = ∫_M L₁(g) dV_g` for every
`T₀ > 0`. For amphichiral ends (e.g. `ℝP³`) the eta terms vanish and no Mellin hypothesis is
needed.
-/

noncomputable section

open Set Filter Bundle Manifold Module DifferentialGeometry
open MeasureTheory DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators Topology

namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)

section E06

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

/-- The signature `sigPos − sigNeg` of the image cup pairing of `(K_T, ∂K_T)` evaluated on a real
relative class `c ∈ H₄(K_T, ∂K_T)`. -/
def truncationSignature (T : ℝ)
    (c : (pair (TopCat.of (exteriorCollarTruncation e T)) (truncationBoundary e T)).homology
      (C := ModuleCat.{0} ℝ) (ModuleCat.of ℝ (ULift.{0} ℝ)) (2 * 2)) : ℤ :=
  (sigPos (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing
      (pair (TopCat.of (exteriorCollarTruncation e T)) (truncationBoundary e T)) 2 c)) : ℤ) -
    sigNeg (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing
      (pair (TopCat.of (exteriorCollarTruncation e T)) (truncationBoundary e T)) 2 c))

omit [Fintype J] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- **Collar-shift invariance of the truncation signature** for a class family compatible with
the collar shift. -/
theorem truncationSignature_shift (hK : IsClosed K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T')
    (c : (pair (TopCat.of (exteriorCollarTruncation e T)) (truncationBoundary e T)).homology
      (C := ModuleCat.{0} ℝ) (ModuleCat.of ℝ (ULift.{0} ℝ)) (2 * 2)) :
    truncationSignature ρ hdet hfree e T'
        (SSetPair.homologyMap (pairIsoOfHomeomorph (truncationShift e hK hzero hT hT')
          (truncationShift_image_boundary e hK hzero hT hT')).hom
          (ModuleCat.of ℝ (ULift.{0} ℝ)) (2 * 2) c) =
      truncationSignature ρ hdet hfree e T c := by
  unfold truncationSignature
  rw [sigPos_truncation_shift e hK hzero hT hT' 2 c, sigNeg_truncation_shift e hK hzero hT hT' 2 c]

/-- **E06 as a reduction to the compact APS theorem: `aleSignatureFormula_of_compactAPS`.**
*The compact Atiyah–Patodi–Singer signature theorem for the truncations is a hypothesis
(`hAPS`), not a theorem proved here.* Assume:
* (a) a family of real relative classes `c T ∈ H₄(K_T, ∂K_T)` compatible with the collar shift
  (`hc`; to be supplied by the normalized relative fundamental class);
* (b) `hAPS`: for all large `R`, with `T = 4R`,
  `sig(K_T, c_T) = ∫_{K_T} L₁(ĝ_R) dV_{ĝ_R} − η_even(∂K_T)` for the conformal collar metric `ĝ_R`,
  the boundary carrying the induced metric and the outward-first orientation of the atlas `C T`;
* (c) `hm`: the Mellin integral defining `η_even(S³/Γ_j)` converges for each end;
* the usual ALE decay hypotheses.
Then for every `T₀ > 0`: `sig(K_{T₀}, c_{T₀}) + Σ_j η_even(S³/Γ_j) = ∫_M L₁(g) dV_g`. -/
theorem aleSignatureFormula_of_compactAPS [Nonempty J] (hK : IsCompact K)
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
              ((Cat (4 * R)).orientation o)))
    (hm : ∀ j, MellinConvergent (signedHeatTrace (evenSigEigenvalue
      (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
      (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation)) ((0 + 1) / 2)) :
    let _ : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    ∀ T₀ : ℝ, 0 < T₀ →
      (truncationSignature ρ hdet hfree e T₀ (c T₀) : ℂ) +
          ∑ j, etaEven (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
            (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation =
        ((∫ x, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g : ℝ) : ℂ) := by
  intro _ T₀ hT₀
  have hlim := tendsto_setIntegral_signatureDensity_aleConformalCollarMetric_truncation ρ hdet
    hfree R₀ hR₀ e p hsource hp g hK o hC hτ hdecay
  have hlimC := (Complex.continuous_ofReal.tendsto _).comp hlim
  have hev : ∀ᶠ R in atTop,
      (Complex.ofReal ∘ fun R => ∫ x in exteriorCollarTruncation e (4 * R), metricSignatureDensity4
        (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) o x
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M)
          (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)) R =
      (truncationSignature ρ hdet hfree e T₀ (c T₀) : ℂ) +
          ∑ j, etaEven (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
            (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation := by
    filter_upwards [hAPS, eventually_gt_atTop (1 + ∑ j, |R₀ j|)] with R hR hRbig
    have hsum : ∀ j, R₀ j ≤ ∑ j, |R₀ j| := fun j =>
      (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (R₀ i)) (Finset.mem_univ j))
    have hnn : 0 ≤ ∑ j, |R₀ j| := Finset.sum_nonneg (fun i _ => abs_nonneg (R₀ i))
    have hR0 : 0 < R := by linarith
    have hRj : ∀ j, R₀ j < R := fun j => by linarith [hsum j]
    have h4R : 0 < 4 * R := by linarith
    obtain ⟨h1, -, -⟩ := etaEven_aleTruncationBoundary ρ hdet hfree R₀ hR₀ e p hsource hp g hK
      hzero o hpos hR0 hRj h4R (fun j => by linarith [hR₀ j]) (Cat (4 * R)) hm
    have hs : truncationSignature ρ hdet hfree e (4 * R) (c (4 * R)) =
        truncationSignature ρ hdet hfree e T₀ (c T₀) := by
      rw [hc T₀ (4 * R) hT₀ h4R]
      exact truncationSignature_shift ρ hdet hfree e hK.isClosed hzero hT₀ h4R (c T₀)
    dsimp only at hR h1
    rw [hs] at hR
    rw [Function.comp_apply, ← h1]
    rw [hR]
    ring
  exact tendsto_nhds_unique tendsto_const_nhds (hlimC.congr' hev)

/-- **Amphichiral ends, still assuming the compact APS theorem.** If every end is amphichiral
(e.g. `ℝP³`), the eta terms vanish and no Mellin hypothesis is needed:
`sig(K_{T₀}, c_{T₀}) = ∫_M L₁(g) dV_g`, *under the compact APS hypothesis `hAPS`*. -/
theorem aleSignatureFormula_of_compactAPS_amphichiral [Nonempty J] (hK : IsCompact K)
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
              ((Cat (4 * R)).orientation o)))
    (Rj : J → E4 ≃ₗᵢ[ℝ] E4)
    (hRj : ∀ j a, ∃ b, ∀ x : E4, Rj j (ρ j a x) = ρ j b (Rj j x))
    (hRj' : ∀ j b, ∃ a, ∀ x : E4, Rj j (ρ j a x) = ρ j b (Rj j x))
    (hRdet : ∀ j, LinearMap.det ((Rj j).toLinearEquiv : E4 →ₗ[ℝ] E4) = -1) :
    let _ : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    ∀ T₀ : ℝ, 0 < T₀ →
      (truncationSignature ρ hdet hfree e T₀ (c T₀) : ℝ) =
        ∫ x, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g := by
  intro _ T₀ hT₀
  have h := aleSignatureFormula_of_compactAPS ρ hdet hfree R₀ hR₀ e p hsource hp g hK hzero o hpos
    hC hτ hdecay c hc Cat hAPS (fun j => mellinConvergent_orthogonalSphereQuotient (ρ j) (hdet j)
      (hfree j) (Rj j) (hRj j) (hRj' j) (hRdet j) _) T₀ hT₀
  rw [Finset.sum_eq_zero (fun j _ => etaEven_orthogonalSphereQuotient_eq_zero (ρ j) (hdet j)
    (hfree j) (Rj j) (hRj j) (hRj' j) (hRdet j)), add_zero] at h
  exact_mod_cast h

end E06

end IndexTheory
