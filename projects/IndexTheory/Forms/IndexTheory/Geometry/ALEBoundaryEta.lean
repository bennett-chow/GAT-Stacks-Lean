import IndexTheory.Geometry.EtaEvenNaturality3
import IndexTheory.Geometry.ALETruncationBoundaryRound
import IndexTheory.Geometry.EtaEvenSpaceForms3

/-!
# The eta invariant of the boundary of an ALE truncation

For the conformal collar metric `ĝ_R` and a truncation `K_T` with `4R ≤ T + R₀ j` on every end,
the boundary `∂K_T` (induced metric, outward-first orientation, any smooth boundary atlas) has
`η_even(∂K_T) = Σ_j η_even(S³/Γ_j)`, and likewise for the reduced invariant, provided the Mellin
integral defining `η_even` converges on each round space form; the kernel dimension is always
`Σ_j 1 = #ends`. A symmetric spectrum has identically vanishing signed heat trace, so the
convergence hypothesis holds for amphichiral space forms, and when every end is amphichiral
(e.g. `ℝP³` ends) `η_even(∂K_T) = 0` and `η̄_even(∂K_T) = #ends / 2` unconditionally.
-/

noncomputable section

open Set Bundle Manifold Module DifferentialGeometry
open MeasureTheory DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Topology

namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ### Symmetric spectra: the Mellin integral converges trivially -/

section Symmetric

open IndexTheory.SpectralEta

/-- A spectrum symmetric under `λ ↦ -λ` (with multiplicities) has identically vanishing signed
heat trace. -/
theorem signedHeatTrace_eq_zero_of_symm {ι : Type*} (lam : ι → ℝ) (e : ι ≃ ι)
    (he : ∀ i, lam (e i) = -lam i) (t : ℝ) : signedHeatTrace lam t = 0 := by
  have h : lam ∘ e = -lam := funext he
  have h2 := congrFun (signedHeatTrace_comp_equiv lam e) t
  rw [h, signedHeatTrace_neg] at h2
  exact CharZero.eq_neg_self_iff.mp h2.symm

/-- **The Mellin integral of a symmetric spectrum converges** (its integrand is `0`). -/
theorem mellinConvergent_of_symm {ι : Type*} (lam : ι → ℝ) (e : ι ≃ ι)
    (he : ∀ i, lam (e i) = -lam i) (s : ℂ) : MellinConvergent (signedHeatTrace lam) s := by
  have h0 : signedHeatTrace lam = 0 := funext (signedHeatTrace_eq_zero_of_symm lam e he)
  rw [h0]
  unfold MellinConvergent
  simp only [Pi.zero_apply, smul_zero]
  exact integrableOn_zero

variable {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : Metric.sphere (0 : E4) 1, ρ a (x : E4) = x → a = 1)

/-- **The Mellin hypothesis holds on amphichiral space forms.** If an orientation-reversing
linear isometry `R` normalizes `ρ(Γ)`, the Mellin integral defining `η_even(S³/Γ)` converges. -/
theorem mellinConvergent_orthogonalSphereQuotient (R : E4 ≃ₗᵢ[ℝ] E4)
    (hR : ∀ a, ∃ b, ∀ x : E4, R (ρ a x) = ρ b (R x))
    (hR' : ∀ b, ∃ a, ∀ x : E4, R (ρ a x) = ρ b (R x))
    (hRdet : LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = -1) (s : ℂ) :
    MellinConvergent (signedHeatTrace (evenSigEigenvalue
      (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation)) s := by
  obtain ⟨e, he⟩ := exists_equiv_neg_evenSigEigenvalue_of_reversing_isometry _ _
    (orthogonalSphereQuotientDiffeo ρ hdet hfree R hR hR')
    (orthogonalSphereQuotientDiffeo_isometry ρ hdet hfree R hR hR')
    (orthogonalSphereQuotientDiffeo_reverses ρ hdet hfree R hR hR' hRdet)
  exact mellinConvergent_of_symm _ e he s

end Symmetric

/-! ### The eta invariant of the boundary of the ALE truncation -/

section ALEBoundaryEta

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

/-- **`η(∂K_T) = Σ_j η(S³/Γ_j)`.** For the conformal collar metric `ĝ_R` and a truncation `K_T`
with `4R ≤ T + R₀ j` on every end, and for every smooth boundary atlas `C` of `K_T`, the boundary
`∂K_T` with the induced metric of `ĝ_R` and the outward-first boundary orientation is a closed
oriented Riemannian three-manifold whose even eta invariant, reduced eta invariant and kernel
dimension are the sums over the ends of those of `(S³/Γ_j, g_round)` with the quotient
orientation. The two eta statements assume the Mellin integral defining `etaEven` converges on each
`S³/Γ_j` (the kernel statement needs no assumption). -/
theorem etaEven_aleTruncationBoundary [Nonempty J] (hK : IsCompact K)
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
    (C : Topology.SmoothBoundaryAtlas (𝓡 4) 4 (exteriorCollarTruncation e T))
    (hm : ∀ j, MellinConvergent (signedHeatTrace (evenSigEigenvalue
      (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
      (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation)) ((0 + 1) / 2)) :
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
        (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation := by
  classical
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace (exteriorCollarTruncation e T) :=
    isCompact_iff_compactSpace.mp (isCompact_exteriorCollarTruncation hK e T)
  let _ : CompactSpace (BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e T)) :=
    isCompact_iff_compactSpace.mp
      (((𝓡∂ 4).isClosed_boundary (M := exteriorCollarTruncation e T) (n := ∞) (by simp)).isCompact)
  dsimp only
  obtain ⟨F, hF, hFo, hmet⟩ := exists_aleBoundaryDiffeomorph_round ρ hdet hfree R₀ hR₀ e p hsource
    hp g hK hzero o hpos hR0 hR hT hTR C
  let _ : ChartedSpace E3 (BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e T)) :=
    inferInstanceAs (ChartedSpace (HasSmoothBoundary.boundaryModelH (𝓡∂ 4)) _)
  let _ : IsManifold (𝓡 3) ∞ (BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e T)) :=
    inferInstanceAs (IsManifold (HasSmoothBoundary.boundaryModel (𝓡∂ 4)) ∞ _)
  let F' : (Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier)
      ≃ₘ⟮𝓡 3, 𝓡 3⟯ BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e T) := F
  let gB : SmoothRiemannianMetric (𝓡 3) (BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e T)) :=
    inducedMetric (C.inducedMetric (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R))
  let oB : ManifoldOrientation (𝓡 3) (BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e T)) 3 :=
    boundaryOrientation
      (C.inducedMetric (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R))
      (C.orientation o)
  let gL := Diffeomorph.pullbackMetricCross gB F'
  let oQ (j : J) := (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation
  let gQ (j : J) := orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j)
  have hdim : Module.finrank ℝ E3 = 3 := by simp
  have h1 := etaEven_eq_of_isometry gL gB (Topology.manifoldOrientationUnion hdim oQ) oB F'
    (fun x v w => (Diffeomorph.pullbackMetricCross_inner gB F' x v w).symm) hFo
  have hg : ∀ j z v w, gL.inner ⟨j, z⟩ v w = (gQ j).inner z v w := by
    intro j z v w
    refine (Diffeomorph.pullbackMetricCross_inner gB F' ⟨j, z⟩ v w).trans ?_
    have e : ∀ u : E3, mfderiv (𝓡 3) (𝓡 3) F' ⟨j, z⟩ u =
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
    rw [e v, e w]
    exact hmet j z v w
  have h2 := etaEven_sigma gL gQ hg oQ hdim hm
  have h3 := kernelDimEven_sigma gL gQ hg oQ hdim
  exact ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2, h1.2.2.symm.trans h3⟩


/-- **Unconditional boundary eta for amphichiral ends.** If every end `S³/Γ_j` is amphichiral
(an orientation-reversing linear isometry `R_j` normalizes `ρ_j(Γ_j)`, e.g. `ℝP³`), then
`η_even(∂K_T) = 0`, `η̄_even(∂K_T) = #ends / 2` and `dim ker B_{∂K_T} = #ends`. -/
theorem etaEven_aleTruncationBoundary_amphichiral [Nonempty J] (hK : IsCompact K)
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
    (C : Topology.SmoothBoundaryAtlas (𝓡 4) 4 (exteriorCollarTruncation e T))
    (Rj : J → E4 ≃ₗᵢ[ℝ] E4)
    (hRj : ∀ j a, ∃ b, ∀ x : E4, Rj j (ρ j a x) = ρ j b (Rj j x))
    (hRj' : ∀ j b, ∃ a, ∀ x : E4, Rj j (ρ j a x) = ρ j b (Rj j x))
    (hRdet : ∀ j, LinearMap.det ((Rj j).toLinearEquiv : E4 →ₗ[ℝ] E4) = -1) :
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
          (C.orientation o)) = 0 ∧
    reducedEtaEven (inducedMetric
        (C.inducedMetric (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)))
        (boundaryOrientation
          (C.inducedMetric (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R))
          (C.orientation o)) = (Fintype.card J : ℂ) / 2 ∧
    kernelDimEven (inducedMetric
        (C.inducedMetric (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)))
        (boundaryOrientation
          (C.inducedMetric (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R))
          (C.orientation o)) = Fintype.card J := by
  intro _ _ _ _
  obtain ⟨h1, h2, h3⟩ := etaEven_aleTruncationBoundary ρ hdet hfree R₀ hR₀ e p hsource hp g hK
    hzero o hpos hR0 hR hT hTR C (fun j => mellinConvergent_orthogonalSphereQuotient (ρ j)
      (hdet j) (hfree j) (Rj j) (hRj j) (hRj' j) (hRdet j) _)
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    exact Finset.sum_eq_zero (fun j _ => etaEven_orthogonalSphereQuotient_eq_zero (ρ j) (hdet j)
      (hfree j) (Rj j) (hRj j) (hRj' j) (hRdet j))
  · rw [h2]
    simp_rw [fun j => reducedEtaEven_orthogonalSphereQuotient_eq_half (ρ j) (hdet j) (hfree j)
      (Rj j) (hRj j) (hRj' j) (hRdet j)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  · rw [h3]
    simp_rw [fun j => kernelDimEven_orthogonalSphereQuotient (ρ j) (hdet j) (hfree j)]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

end ALEBoundaryEta

end IndexTheory
