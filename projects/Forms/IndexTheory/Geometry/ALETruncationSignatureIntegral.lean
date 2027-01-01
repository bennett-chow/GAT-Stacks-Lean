import IndexTheory.Geometry.EtaEvenNaturality3
import IndexTheory.Geometry.ALETruncationBoundaryRound
import IndexTheory.Geometry.EtaEvenSpaceForms3

/-!
# Kernel dimension and signature integral of ALE truncations

The odd signature operator on the boundary of a truncation `K_T` (with the conformal collar
metric) has kernel of dimension equal to the number of ends. The signature density of `ĝ_R`
vanishes off `K_T` when `T + R₀ j ≥ 4R` on every end, so its integral over `K_T` equals its
integral over `M` (also as an oriented integral of `p₁/3`), and with `T = 4R` these integrals
converge to `∫_M L₁(g) dV_g` as `R → ∞`.
-/
/-!
# The ALE truncation: kernel dimension of the boundary and the signature integral

For the conformal collar metric `ĝ_R` and a truncation `K_T` with `4R ≤ T + R₀ j` on every end:
the kernel of the odd signature operator of the boundary `∂K_T` has dimension `#ends`
(no analytic hypothesis), and the signature integral over `K_T` equals the integral over `M`
(the signature density of `ĝ_R` vanishes off `K_T`), hence tends to `∫_M L₁(g) dV_g` as
`R → ∞` with `T = 4R`; equivalently `∫_{K_T} p₁(ĝ_R) = 3 ∫_M L₁(ĝ_R) dV_{ĝ_R}`.
-/

noncomputable section

open Set Bundle Manifold Module DifferentialGeometry
open MeasureTheory DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Topology

namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)

section ALEBoundaryKernel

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

/-- **`dim ker B_{∂K_T} = #ends`**, unconditionally: each round space form `S³/Γ_j` has
`dim ker B = 1`, the kernel dimension is additive over disjoint unions and isometry
invariant. -/
theorem kernelDimEven_aleTruncationBoundary_eq_card [Nonempty J] (hK : IsCompact K)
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
    kernelDimEven (inducedMetric
        (C.inducedMetric (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)))
        (boundaryOrientation
          (C.inducedMetric (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R))
          (C.orientation o)) = Fintype.card J := by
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
  have h3 := kernelDimEven_sigma gL gQ hg oQ hdim
  rw [← h1.2.2, h3]
  simp_rw [gQ, oQ, fun j => kernelDimEven_orthogonalSphereQuotient (ρ j) (hdet j) (hfree j)]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

end ALEBoundaryKernel

/-! ### The signature integral over the truncation -/

section ALETruncationIntegral

open Filter IndexTheory.Analysis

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

/-- `L₁(ĝ_R)` vanishes off the truncation `K_T` when `4R ≤ T + R₀ j` on every end. -/
theorem metricSignatureDensity4_aleConformalCollarMetric_eq_zero_of_not_mem_truncation
    (o : ManifoldOrientation (𝓡 4) M 4) {R T : ℝ} (hR0 : 0 < R) (hR : ∀ j, R₀ j < R)
    (hT : 0 ≤ T) (hTR : ∀ j, 4 * R ≤ T + R₀ j) {x : M}
    (hx : x ∉ exteriorCollarTruncation e T) :
    metricSignatureDensity4 (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)
      o x = 0 := by
  have hxK : x ∉ K := fun h => hx (subset_exteriorCollarTruncation e T h)
  have hi : x ∈ (interior K)ᶜ := fun h => hxK (interior_subset h)
  obtain ⟨⟨⟨j, z⟩, t⟩, hq⟩ : ∃ q, e q = ⟨x, hi⟩ := ⟨_, e.apply_symm_apply _⟩
  have htT : T < t.val := by
    by_contra h
    exact hx (Or.inr ⟨(⟨j, z⟩, t), not_lt.mp h, congrArg Subtype.val hq⟩)
  have ht0 : 0 < t.val := lt_of_le_of_lt hT htT
  have hpx : p j (z, t.val) = x := (hp j z t.val ht0).trans (congrArg Subtype.val hq)
  have hsrc : ((z, t.val) : _ × ℝ) ∈ (p j).source := by
    rw [hsource j]; exact ⟨mem_univ _, ht0⟩
  rw [← hpx]
  have hl : (p j).symm.toPartialEquiv ((p j).toPartialEquiv (z, t.val)) = (z, t.val) :=
    (p j).left_inv hsrc
  refine metricSignatureDensity4_aleConformalCollarMetric_eq_zero ρ hdet hfree R₀ hR₀ e p hsource
    hp g hR0 hR o j ((p j).map_source hsrc) ?_
  have h2 : ((p j).symm (p j (z, t.val))).2 = t.val := congrArg Prod.snd hl
  rw [h2]
  linarith [hTR j]

/-- **The signature integral over the truncation is the whole integral.** -/
theorem setIntegral_signatureDensity_aleConformalCollarMetric_truncation [SigmaCompactSpace M]
    (o : ManifoldOrientation (𝓡 4) M 4) {R T : ℝ} (hR0 : 0 < R) (hR : ∀ j, R₀ j < R)
    (hT : 0 ≤ T) (hTR : ∀ j, 4 * R ≤ T + R₀ j) :
    ∫ x in exteriorCollarTruncation e T,
        metricSignatureDensity4 (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)
          o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M)
            (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) =
      ∫ x, metricSignatureDensity4
          (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) o x
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M)
          (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx =>
    metricSignatureDensity4_aleConformalCollarMetric_eq_zero_of_not_mem_truncation ρ hdet hfree
      R₀ hR₀ e p hsource hp g o hR0 hR hT hTR hx

/-- **As a top-form integral:** `∫_{K_T} p₁(ĝ_R) = 3 ∫_M L₁(ĝ_R) dV_{ĝ_R}`. -/
theorem integralTopFormOn_pontryaginForm_aleConformalCollarMetric_truncation
    [SigmaCompactSpace M]
    (o : ManifoldOrientation (𝓡 4) M 4) {R T : ℝ} (hR0 : 0 < R) (hR : ∀ j, R₀ j < R)
    (hT : 0 ≤ T) (hTR : ∀ j, 4 * R ≤ T + R₀ j) :
    integralTopFormOn (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) o
        (pontryaginForm (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) o)
        (exteriorCollarTruncation e T) =
      3 * ∫ x, metricSignatureDensity4
          (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) o x
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M)
          (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) := by
  set gh := aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R
  have hd : ∀ x, topFormDensity gh o (pontryaginForm gh o) x = 3 * metricSignatureDensity4 gh o x :=
    fun x => topFormDensity_eq_of_eq_smul gh o _ x _ (by
      rw [pontryaginForm_apply, pontryaginFormAt_eq_smul_metricVolumeFormAt gh o x])
  unfold integralTopFormOn
  simp_rw [hd]
  rw [integral_const_mul, setIntegral_signatureDensity_aleConformalCollarMetric_truncation ρ hdet
    hfree R₀ hR₀ e p hsource hp g o hR0 hR hT hTR]

/-- **The truncated signature integral converges:** with `T = 4R`,
`∫_{K_{4R}} L₁(ĝ_R) dV_{ĝ_R} → ∫_M L₁(g) dV_g` as `R → ∞`. -/
theorem tendsto_setIntegral_signatureDensity_aleConformalCollarMetric_truncation
    (hK : IsCompact K)
    (o : ManifoldOrientation (𝓡 4) M 4) {C τ Rdecay : J → ℝ} (hC : ∀ j, 0 ≤ C j)
    (hτ : ∀ j, 0 < τ j)
    (hdecay : ∀ j (k : ℕ), k ≤ 2 → ∀ x : Ext j, Rdecay j ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen (Ext j) (orthogonalExteriorMetric (ρ j) (hdet j) (hfree j)
          (R₀ j) (hR₀ j) g (p j) (by rw [hsource j])) y -
            (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C j * ‖(x : E4)‖ ^ (-τ j - (k : ℝ))) :
    let _ : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    Tendsto (fun R => ∫ x in exteriorCollarTruncation e (4 * R), metricSignatureDensity4
        (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) o x
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M)
          (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)) atTop
      (𝓝 (∫ x, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g)) := by
  intro _
  have hlim := tendsto_integral_signatureDensity_aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p
    hsource hp g hK o hC hτ hdecay
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [Filter.eventually_gt_atTop (1 + ∑ j, |R₀ j|)] with R hRbig
  have hsum : ∀ j, R₀ j ≤ ∑ j, |R₀ j| := fun j =>
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (R₀ i)) (Finset.mem_univ j))
  have hnn : 0 ≤ ∑ j, |R₀ j| := Finset.sum_nonneg (fun i _ => abs_nonneg (R₀ i))
  have hR0 : 0 < R := by linarith
  have hR : ∀ j, R₀ j < R := fun j => by linarith [hsum j]
  exact (setIntegral_signatureDensity_aleConformalCollarMetric_truncation ρ hdet hfree R₀ hR₀ e p
    hsource hp g o hR0 hR (by linarith) (fun j => by linarith [hR₀ j])).symm

end ALETruncationIntegral

end IndexTheory
