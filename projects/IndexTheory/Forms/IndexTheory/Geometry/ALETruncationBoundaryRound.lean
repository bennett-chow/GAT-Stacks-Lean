import IndexTheory.Geometry.ALETruncationProductCollar
import IndexTheory.Topology.ExteriorCollarOrientation
import IndexTheory.Topology.SigmaCollarOrientation
import IndexTheory.Topology.SigmaCollarAssembly
import IndexTheory.Topology.BoundaryCylinderDiffeomorph

/-!
# The boundary of ALE truncations is the union of round space forms

For the conformal collar metric `ĝ_R` and any smooth boundary atlas of the truncation `K_T`
(with `T + R₀ j ≥ 4R` on every end), there is a diffeomorphism from `⊔_j S³/Γ_j` onto the
boundary manifold of `K_T`, sending `z` to the end point at collar parameter `T`, that carries
the quotient orientations to the outward-first boundary orientation and each round metric
`g_round` isometrically to the induced boundary metric.
-/
/-!
# The induced boundary metric and orientation of the ALE truncation

For every smooth boundary atlas `C` of the truncation `K_T` (for instance the one from
`aleTruncation_smoothBoundary`), the boundary manifold `∂K_T` is diffeomorphic to
`⊔_j S³/Γ_j` by `F⟨j, z⟩ = p_j(z, T)`. This diffeomorphism carries the quotient orientations to
the outward-first boundary orientation of `(C.inducedMetric ĝ_R, C.orientation o)`, and on every
component it is an isometry from `g_round` to the induced boundary metric of `ĝ_R`.
-/

noncomputable section

open Set Filter Manifold Module Metric DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ### The induced boundary metric and orientation (any boundary atlas) -/

section ALEBoundaryRound

open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

variable {J : Type} [Fintype J] {Γ : J → Type} [∀ j, Group (Γ j)] [∀ j, Finite (Γ j)]
  (ρ : ∀ j, Γ j →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ j a, LinearMap.det (ρ j a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ j (a : Γ j) (x : sphere (0 : E4) 1), ρ j a (x : E4) = x → a = 1)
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

/-- **The boundary of `(K_T, ĝ_R)` is `⊔_j (S³/Γ_j, g_round)` with the quotient orientation.**
For every smooth boundary atlas `C` of `K_T` (e.g. the one of `aleTruncation_smoothBoundary`)
there is a diffeomorphism `F : ⊔_j S³/Γ_j ≃ ∂K_T` with `F⟨j, z⟩ = ι_j(z)`, which
1. carries the union of the quotient orientations to the outward-first boundary orientation
   `boundaryOrientation (C.inducedMetric ĝ_R) (C.orientation o)`, and
2. is an isometry on each component from `g_round` to the induced boundary metric
   `inducedMetric (C.inducedMetric ĝ_R)`, provided `4R ≤ T + R₀ j` on every end. -/
theorem exists_aleBoundaryDiffeomorph_round [Nonempty J] (hK : IsCompact K)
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
    ∃ F : (Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier)
        ≃ₘ⟮𝓡 3, HasSmoothBoundary.boundaryModel (𝓡∂ 4)⟯
        BoundaryManifold (𝓡∂ 4) (exteriorCollarTruncation e T),
      (∀ j z, (F ⟨j, z⟩).val.val = aleBoundaryEmbedding ρ hdet hfree p T j z) ∧
      F.preservesOrientation
        (Topology.manifoldOrientationUnion (by simp)
          (fun j => (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation))
        (boundaryOrientation
          (C.inducedMetric (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R))
          (C.orientation o)) ∧
      ∀ j z (v w : EuclideanSpace ℝ (Fin 3)),
        (inducedMetric
          (C.inducedMetric (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R))).inner
          (F ⟨j, z⟩)
          (mfderiv (𝓡 3) (HasSmoothBoundary.boundaryModel (𝓡∂ 4)) (fun z' => F ⟨j, z'⟩) z v)
          (mfderiv (𝓡 3) (HasSmoothBoundary.boundaryModel (𝓡∂ 4)) (fun z' => F ⟨j, z'⟩) z w) =
        (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j)).inner z v w := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  have : Nonempty (Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) := by
    obtain ⟨j⟩ := ‹Nonempty J›
    exact ⟨⟨j, Classical.choice (inferInstance : Nonempty
      (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier)⟩⟩
  obtain ⟨P, hPS, hmap, _, _⟩ := exists_partialDiffeomorph_sigma_collar e p hsource hp
  have hpP (z : Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier)
      (t : ℝ) (ht : 0 < t) : P (z, t) = (e (z, ⟨t, ht.le⟩) : M) := by
    rcases z with ⟨j, z⟩
    exact (hmap j z t).trans (hp j z t ht)
  have hs (z : Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) :
      (z, T) ∈ P.source := by rw [hPS]; exact ⟨mem_univ _, hT⟩
  have hc := isClosed_exteriorCollarTruncation hK.isClosed e hzero hT.le
  have hfrontier : frontier (exteriorCollarTruncation e T) =
      range (fun z : (Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) =>
        P (z, T)) := by
    rw [frontier_exteriorCollarTruncation hK.isClosed e hzero hT]
    congr 1
    funext z
    exact (hpP z T hT).symm
  set gh := aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R
  let F₀ := C.boundaryDiffeomorphOfCylinder hc P T hs hfrontier
  let gL := Diffeomorph.pullbackMetricCross (inducedMetric (C.inducedMetric gh)) F₀
  let gQ (j : J) := orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j)
  let oQ (j : J) := (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation
  have hposP := sigma_collar_preserves_timeFirstOrientation P p hPS hsource hmap gL gQ oQ o hpos
  obtain ⟨F, hF, _, hFo⟩ := exists_oriented_boundaryDiffeomorph_exteriorCollarTruncation
    hK.isClosed e hzero P (by rw [hPS]) hpP hT C gh o gL
    (Topology.manifoldOrientationUnion (by simp) oQ) (fun z => hposP z T hT)
  have hFj : ∀ j z, (F ⟨j, z⟩).val.val = aleBoundaryEmbedding ρ hdet hfree p T j z :=
    fun j z => (hF ⟨j, z⟩).trans (hmap j z T)
  refine ⟨F, hFj, hFo, ?_⟩
  intro j z v w
  have hTj : 0 < T + R₀ j := by linarith [hR₀ j]
  set c := Real.log (T + R₀ j)
  have hmk := (Topology.isLocalDiffeomorph_sigmaMk
      (M := fun j => (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier)
      (I := 𝓡 3) (n := ∞) j).contMDiff
  have hGd : MDifferentiableAt (𝓡 3) (HasSmoothBoundary.boundaryModel (𝓡∂ 4))
      (fun z' => F ⟨j, z'⟩) z :=
    (F.contMDiff.comp hmk).contMDiffAt.mdifferentiableAt (by simp)
  have hincl : MDifferentiableAt (HasSmoothBoundary.boundaryModel (𝓡∂ 4)) (𝓡∂ 4)
      (boundaryInclusion (𝓡∂ 4) (exteriorCollarTruncation e T)) (F ⟨j, z⟩) :=
    boundaryInclusion_contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡∂ 4) (𝓡 4) (Subtype.val : exteriorCollarTruncation e T → M)
      (F ⟨j, z⟩).val :=
    C.contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (by simp)
  have hΞ : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (aleEndLogChart ρ hdet hfree R₀ p j) (z, c) :=
    (aleEndLogChart_isLocalDiffeomorphAt ρ hdet hfree R₀ p hsource j
      (by rw [Real.exp_log hTj]; linarith [hR j, hTR j])).mdifferentiableAt (by simp)
  have hemb : MDifferentiableAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ))
      (fun z' : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier => (z', c)) z :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hembd : ∀ u : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) ((𝓡 3).prod 𝓘(ℝ))
      (fun z' : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier => (z', c))
        z u = (u, 0) := by
    intro u
    have h := ((hasMFDerivAt_id (I := 𝓡 3) z).prodMk
      (hasMFDerivAt_const (I := 𝓡 3) (I' := 𝓘(ℝ)) c z)).mfderiv
    exact (congrArg (fun L => L u) h).trans rfl
  have hfun : ((Subtype.val : exteriorCollarTruncation e T → M) ∘
      boundaryInclusion (𝓡∂ 4) (exteriorCollarTruncation e T)) ∘ (fun z' => F ⟨j, z'⟩) =
      aleEndLogChart ρ hdet hfree R₀ p j ∘
        (fun z' : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier => (z', c)) := by
    funext z'
    exact (hFj j z').trans (aleEndLogChart_log ρ hdet hfree R₀ p j hTj z').symm
  have hkey : ∀ u : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : exteriorCollarTruncation e T → M) (F ⟨j, z⟩).val
        (boundaryInclusionMfderiv (F ⟨j, z⟩)
          (mfderiv (𝓡 3) (HasSmoothBoundary.boundaryModel (𝓡∂ 4)) (fun z' => F ⟨j, z'⟩) z u)) =
      mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (aleEndLogChart ρ hdet hfree R₀ p j) (z, c) (u, 0) := by
    intro u
    have h1 := mfderiv_comp_apply z (hval.comp _ hincl) hGd u
    have h2 := mfderiv_comp_apply (F ⟨j, z⟩) hval hincl
      (mfderiv (𝓡 3) (HasSmoothBoundary.boundaryModel (𝓡∂ 4)) (fun z' => F ⟨j, z'⟩) z u)
    have h3 := mfderiv_comp_apply z hΞ hemb u
    have hfd : mfderiv (𝓡 3) (𝓡 4) (((Subtype.val : exteriorCollarTruncation e T → M) ∘
        boundaryInclusion (𝓡∂ 4) (exteriorCollarTruncation e T)) ∘ (fun z' => F ⟨j, z'⟩)) z =
        mfderiv (𝓡 3) (𝓡 4) (aleEndLogChart ρ hdet hfree R₀ p j ∘
          (fun z' : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier =>
            (z', c))) z := by
      rw [hfun]
    exact h2.symm.trans (h1.symm.trans ((congrArg (fun L => L u) hfd).trans
      (h3.trans (by rw [hembd]))))
  rw [inducedMetric_inner_apply]
  have hK' := C.inducedMetric_inner gh (F ⟨j, z⟩).val
  dsimp only at hK'
  rw [hK', hkey, hkey]
  have hpt : ((F ⟨j, z⟩).val.val : M) = aleEndLogChart ρ hdet hfree R₀ p j (z, c) :=
    (hFj j z).trans (aleEndLogChart_log ρ hdet hfree R₀ p j hTj z).symm
  have hiso := aleEndLogChart_isometry ρ hdet hfree R₀ hR₀ e p hsource hp g hR0 hR j
    (w := (z, c)) (by rw [Real.exp_log hTj]; exact hTR j) (v, 0) (w, 0)
  have hmove : ∀ a : M, a = aleEndLogChart ρ hdet hfree R₀ p j (z, c) →
      gh.inner a (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (aleEndLogChart ρ hdet hfree R₀ p j) (z, c) (v, 0))
        (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (aleEndLogChart ρ hdet hfree R₀ p j) (z, c) (w, 0)) =
      gh.inner (aleEndLogChart ρ hdet hfree R₀ p j (z, c))
        (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (aleEndLogChart ρ hdet hfree R₀ p j) (z, c) (v, 0))
        (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (aleEndLogChart ρ hdet hfree R₀ p j) (z, c) (w, 0)) := by
    rintro a rfl
    rfl
  rw [hmove _ hpt, hiso]
  refine (SmoothRiemannianMetric.prod_inner _ _ _ _ _).trans ?_
  have h0 : ∀ L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ, L 0 0 = 0 := fun L => by simp
  exact (congrArg (HAdd.hAdd _) (h0 _)).trans (add_zero _)

end ALEBoundaryRound

end IndexTheory
