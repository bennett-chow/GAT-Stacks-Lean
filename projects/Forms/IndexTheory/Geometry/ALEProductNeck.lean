import IndexTheory.Geometry.ALEConformalCollarMetric
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.ConnectedComponents
import IndexTheory.Topology.SigmaCylinderLogReparam
import IndexTheory.Geometry.EtaEvenNaturality3
import IndexTheory.Geometry.CollarProductMetric

/-!
# The product neck of an ALE truncation

For the ALE collar `e`, an assembled collar chart `P : (Σ_j S³/Γ_j) × (0, ∞) → M` and `T > R₀ j`,
the neck `c = P ∘ logReparam` (`c(x, s) = P(x, (T + R₀ j) eˢ − R₀ j)`) bounds the truncation `K_T`:
`c(x, s) ∈ K_T ↔ s ≤ 0` on `|s| < log 2`, the frontier of `K_T` is `c(· , 0)`, and the boundary
points of any smooth boundary atlas of `K_T` are `c(·, 0)`.
-/

noncomputable section

open Set Filter Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace ALENeck

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "IR" => (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ))

variable {J : Type} {Γ : J → Type} [∀ j, Group (Γ j)] [∀ j, Finite (Γ j)]
  {ρ : ∀ j, Γ j →* (E4 ≃ₗᵢ[ℝ] E4)}
  {hdet : ∀ j a, LinearMap.det (ρ j a).toLinearEquiv.toLinearMap = 1}
  {hfree : ∀ j (a : Γ j) (x : Metric.sphere (0 : E4) 1), ρ j a (x : E4) = x → a = 1}
  {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {K : Set M}

/-- The ALE neck `c(x, s) = P(x, (T + R₀ j) eˢ − R₀ j)`. -/
def aleNeck (P : PartialDiffeomorph IR (𝓡 4)
      ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) × ℝ) M ∞)
    (R₀ : J → ℝ) (T : ℝ) (hb : ∀ j, 0 < T + R₀ j) :
    PartialDiffeomorph IR (𝓡 4)
      ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) × ℝ) M ∞ :=
  (SigmaCylinder.logReparam T R₀ hb).trans P

variable (P : PartialDiffeomorph IR (𝓡 4)
      ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) × ℝ) M ∞)
  (R₀ : J → ℝ) {T : ℝ} (hb : ∀ j, 0 < T + R₀ j)

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
theorem aleNeck_apply (q) :
    aleNeck P R₀ T hb q = P (q.1, (T + R₀ q.1.1) * Real.exp q.2 - R₀ q.1.1) := rfl

theorem collarTime_pos (hR₀ : ∀ j, 0 ≤ R₀ j) (hT : ∀ j, R₀ j < T) (j : J) {s : ℝ}
    (hs : s ∈ Ioo (-Real.log 2) (Real.log 2)) : 0 < (T + R₀ j) * Real.exp s - R₀ j := by
  have h1 : (1 / 2 : ℝ) < Real.exp s := by
    have := Real.exp_lt_exp.mpr hs.1
    rwa [Real.exp_neg, Real.exp_log two_pos, ← one_div] at this
  have h2 := hT j
  have h3 := hR₀ j
  nlinarith

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
theorem source_aleNeck (hR₀ : ∀ j, 0 ≤ R₀ j) (hT : ∀ j, R₀ j < T)
    (hPS : P.source = univ ×ˢ Ioi (0 : ℝ)) :
    univ ×ˢ Ioo (-Real.log 2) (Real.log 2) ⊆ (aleNeck P R₀ T hb).source := by
  intro q hq
  refine ⟨mem_univ _, ?_⟩
  change (SigmaCylinder.logReparam T R₀ hb q) ∈ P.source
  rw [hPS, SigmaCylinder.logReparam_apply]
  exact ⟨mem_univ _, collarTime_pos R₀ hR₀ hT q.1.1 hq.2⟩

section Truncation

variable (e : ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) × Ici (0 : ℝ))
    ≃ₜ ↥((interior K)ᶜ))
  (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)

include hzero in
omit [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- A collar point with positive collar time `t` lies in `K_T` iff `t ≤ T`. -/
theorem mem_truncation_iff {S : ℝ} (x) {t : ℝ} (ht : 0 < t) :
    (e (x, ⟨t, ht.le⟩) : M) ∈ exteriorCollarTruncation e S ↔ t ≤ S := by
  constructor
  · rintro (hK | ⟨q, hq, hqe⟩)
    · have h := hzero (e (x, ⟨t, ht.le⟩)) hK
      rw [e.symm_apply_apply] at h
      exact absurd h ht.ne'
    · have := e.injective (Subtype.ext hqe)
      rw [this] at hq
      exact hq
  · intro h
    exact Or.inr ⟨(x, ⟨t, ht.le⟩), h, rfl⟩

variable (hPe : ∀ x (t : ℝ) (ht : 0 < t), P (x, t) = (e (x, ⟨t, ht.le⟩) : M))

include hzero hPe in
omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- **The neck bounds `K_T`**: `c(x, s) ∈ K_T ↔ s ≤ 0` on `|s| < log 2`. -/
theorem aleNeck_mem_iff (hR₀ : ∀ j, 0 ≤ R₀ j) (hT : ∀ j, R₀ j < T) (x) {s : ℝ}
    (hs : s ∈ Ioo (-Real.log 2) (Real.log 2)) :
    aleNeck P R₀ T hb (x, s) ∈ exteriorCollarTruncation e T ↔ s ≤ 0 := by
  have hpos := collarTime_pos R₀ hR₀ hT x.1 hs
  rw [aleNeck_apply, hPe _ _ hpos, mem_truncation_iff e hzero x hpos]
  have hb' := hb x.1
  constructor
  · intro h
    by_contra hs0
    have : 1 < Real.exp s := Real.one_lt_exp_iff.mpr (lt_of_not_ge hs0)
    nlinarith
  · intro h
    have : Real.exp s ≤ 1 := Real.exp_le_one_iff.mpr h
    nlinarith

include hPe in
omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
theorem aleNeck_zero (hTpos : 0 < T) (x) :
    aleNeck P R₀ T hb (x, 0) = (e (x, ⟨T, hTpos.le⟩) : M) := by
  rw [aleNeck_apply]
  simp only [Real.exp_zero, mul_one, add_sub_cancel_right]
  exact hPe x T hTpos

include hzero hPe in
omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
theorem frontier_truncation_eq (hK : IsClosed K) (hTpos : 0 < T) :
    frontier (exteriorCollarTruncation e T) = range (fun x => aleNeck P R₀ T hb (x, 0)) := by
  rw [frontier_exteriorCollarTruncation hK e hzero hTpos]
  congr 1
  funext x
  exact (aleNeck_zero P R₀ hb e hPe hTpos x).symm

include hzero hPe in
omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
theorem frontier_truncation_subset (hK : IsClosed K) (hTpos : 0 < T) :
    frontier (exteriorCollarTruncation e T) ⊆
      aleNeck P R₀ T hb '' (univ ×ˢ Ioo (-Real.log 2) (Real.log 2)) := by
  rw [frontier_truncation_eq P R₀ hb e hzero hPe hK hTpos]
  rintro _ ⟨x, rfl⟩
  exact ⟨(x, 0), ⟨mem_univ _, by
    have := Real.log_pos one_lt_two
    exact ⟨by linarith, this⟩⟩, rfl⟩

include hzero hPe in
omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
theorem ambientChart_iff (hK : IsClosed K) (hTpos : 0 < T)
    (C : DifferentialGeometry.Topology.SmoothBoundaryAtlas (𝓡 4) 4 (exteriorCollarTruncation e T))
    (x : exteriorCollarTruncation e T) :
    C.ambientChart x x.val 0 = 0 ↔ x.val ∈ range (fun z => aleNeck P R₀ T hb (z, 0)) := by
  rw [C.ambientChart_eq_zero_iff_mem_frontier x, frontier_truncation_eq P R₀ hb e hzero hPe hK hTpos]

end Truncation

section Iso

variable [Fintype J] (hR₀ : ∀ j, 0 ≤ R₀ j)
  (e : ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) × Ici (0 : ℝ))
    ≃ₜ ↥((interior K)ᶜ))
  (p : ∀ j, PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4)
    ((orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ) M ∞)
  (hsource : ∀ j, (p j).source = univ ×ˢ Ioi (0 : ℝ))
  (hp : ∀ j z t (ht : 0 < t), p j (z, t) = (e (⟨j, z⟩, ⟨t, ht.le⟩) : M))
  (hPmap : ∀ j z t, P (⟨j, z⟩, t) = p j (z, t)) (hPS : P.source = univ ×ˢ Ioi (0 : ℝ))

omit [Fintype J] [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- The inclusion of a component cylinder has the identity differential. -/
theorem mfderiv_sigmaInc (j : J) (q : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ) :
    mfderiv IR IR (fun q' : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ =>
      ((⟨j, q'.1⟩ : Σ i, (orthogonalSphereQuotientManifold (ρ i) (hdet i) (hfree i)).Carrier), q'.2)) q =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) := by
  change mfderiv IR IR (Prod.map (Sigma.mk (β := fun i =>
    (orthogonalSphereQuotientManifold (ρ i) (hdet i) (hfree i)).Carrier) j) (id : ℝ → ℝ)) q = _
  rw [mfderiv_prodMap
    ((Topology.isLocalDiffeomorph_sigmaMk (I := 𝓡 3) (n := ∞) j).contMDiff.mdifferentiableAt
      (by simp)) mdifferentiableAt_id, mfderiv_sigmaMk_eq_id, mfderiv_id]
  ext v <;> rfl

include hR₀ hsource hp hPmap hPS in
/-- **The neck is an isometry** from `h + ds²` to the conformal collar metric `ĝ_R`, for `T ≥ 8R`. -/
theorem aleNeck_isometry {R : ℝ} (hR0 : 0 < R) (hR : ∀ j, R₀ j < R) (h8 : 8 * R ≤ T)
    (hT : ∀ j, R₀ j < T)
    (h : SmoothRiemannianMetric (𝓡 3)
      (Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier))
    (hg : ∀ j z v w, h.inner ⟨j, z⟩ v w =
      (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j)).inner z v w)
    (g : SmoothRiemannianMetric (𝓡 4) M) :
    ∀ q ∈ (univ ×ˢ Ioo (-Real.log 2) (Real.log 2) : Set (_ × ℝ)),
      ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) q,
      (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R).inner (aleNeck P R₀ T hb q)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) (aleNeck P R₀ T hb) q v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) (aleNeck P R₀ T hb) q w) =
        (Collar.productMetric h).inner q v w := by
  rintro ⟨⟨j, z⟩, s⟩ hq v w
  set c := aleNeck P R₀ T hb with hc_def
  set a := T + R₀ j with ha
  have hpos : ∀ s' ∈ Ioo (-Real.log 2) (Real.log 2), 0 < a * Real.exp s' - R₀ j :=
    fun s' hs' => collarTime_pos R₀ hR₀ hT j hs'
  have hτ := hpos s hq.2
  have hcq : ∀ (z' : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) s',
      c (⟨j, z'⟩, s') = p j (z', a * Real.exp s' - R₀ j) := fun z' s' => by
    rw [hc_def, aleNeck_apply, hPmap]
  have hsrcj : ∀ (z' : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) s',
      s' ∈ Ioo (-Real.log 2) (Real.log 2) → (z', a * Real.exp s' - R₀ j) ∈ (p j).source :=
    fun z' s' hs' => by rw [hsource]; exact ⟨mem_univ _, hpos s' hs'⟩
  have hy : c (⟨j, z⟩, s) ∈ aleEnd ρ hdet hfree p j := by
    rw [hcq]; exact (p j).map_source (hsrcj z s hq.2)
  have hsymm : (p j).symm (c (⟨j, z⟩, s)) = (z, a * Real.exp s - R₀ j) := by
    rw [hcq]; exact (p j).left_inv (hsrcj z s hq.2)
  have hexp : (1 / 2 : ℝ) < Real.exp s := by
    have := Real.exp_lt_exp.mpr hq.2.1
    rwa [Real.exp_neg, Real.exp_log two_pos, ← one_div] at this
  have hr : 4 * R ≤ ((p j).symm (c (⟨j, z⟩, s))).2 + R₀ j := by
    rw [hsymm]
    have := hR₀ j
    simp only [sub_add_cancel]
    nlinarith
  have key := aleConformalCollarMetric_eq_product ρ hdet hfree R₀ hR₀ e p hsource hp g hR0 hR j hy hr
    (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c (⟨j, z⟩, s) v)
    (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) c (⟨j, z⟩, s) w)
  rw [key]
  -- the log coordinates of the neck point and the differential of `L ∘ c`
  set L := aleEndLogCoordinates ρ hdet hfree R₀ p j with hL
  have hLc : ∀ (z' : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) s',
      s' ∈ Ioo (-Real.log 2) (Real.log 2) → L (c (⟨j, z'⟩, s')) = (z', Real.log a + s') := by
    intro z' s' hs'
    rw [hL, aleEndLogCoordinates, hcq,
      show (p j).symm.toPartialEquiv = (p j).toPartialEquiv.symm from rfl,
      (p j).left_inv (hsrcj z' s' hs'), logShiftPartialDiffeomorph_apply]
    simp only [sub_add_cancel]
    rw [Real.log_mul (hb j).ne' (Real.exp_pos _).ne', Real.log_exp]
  have hqS : (((⟨j, z⟩ : Σ i, (orthogonalSphereQuotientManifold (ρ i) (hdet i) (hfree i)).Carrier),
      s) : _ × ℝ) ∈ c.source :=
    source_aleNeck P R₀ hb hR₀ hT hPS ⟨mem_univ _, hq.2⟩
  -- differentiability
  have hmem : (p j).symm (c (⟨j, z⟩, s)) ∈
      (logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j)).source := by
    rw [hsymm]
    refine ⟨mem_univ _, ?_⟩
    change -R₀ j < _
    linarith [hR₀ j]
  have hLd : MDifferentiableAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) L (c (⟨j, z⟩, s)) := by
    have h1 : MDifferentiableAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) (p j).symm (c (⟨j, z⟩, s)) :=
      ((p j).symm.contMDiffOn_toFun.contMDiffAt ((p j).open_target.mem_nhds hy)).mdifferentiableAt
        (by simp)
    have h2 : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ))
        (logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j))
        ((p j).symm (c (⟨j, z⟩, s))) :=
      ((logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j)).contMDiffOn_toFun.contMDiffAt
        ((logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j)).open_source.mem_nhds
          hmem)).mdifferentiableAt (by simp)
    exact h2.comp _ h1
  have hcd : MDifferentiableAt IR (𝓡 4) c (⟨j, z⟩, s) := c.mdifferentiableAt (by simp) hqS
  set ι : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ →
      (Σ i, (orthogonalSphereQuotientManifold (ρ i) (hdet i) (hfree i)).Carrier) × ℝ :=
    fun q' => (⟨j, q'.1⟩, q'.2) with hι_def
  have hιd : MDifferentiableAt IR IR ι (z, s) :=
    (((Topology.isLocalDiffeomorph_sigmaMk (I := 𝓡 3) (n := ∞) j).contMDiff.mdifferentiableAt
      (by simp)).comp (z, s) mdifferentiableAt_fst).prodMk mdifferentiableAt_snd
  have hι := mfderiv_sigmaInc j (z, s)
  -- `L ∘ c ∘ ι` is the shift `(z', s') ↦ (z', log a + s')` near `(z, s)`
  have hFG : (L ∘ c ∘ ι) =ᶠ[𝓝 (z, s)] fun q' => (q'.1, Real.log a + q'.2) := by
    filter_upwards [prod_mem_nhds univ_mem (isOpen_Ioo.mem_nhds hq.2)] with q' hq'
    exact hLc q'.1 q'.2 hq'.2
  have hGd : mfderiv IR IR (fun q' : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier
      × ℝ => (q'.1, Real.log a + q'.2)) (z, s) = ContinuousLinearMap.id ℝ _ := by
    have hadd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => Real.log a + t) s :=
      ((contDiff_const.add contDiff_id : ContDiff ℝ ∞ fun t : ℝ => Real.log a + t)).contMDiff.mdifferentiableAt
        (by simp)
    change mfderiv IR IR (Prod.map id (fun t : ℝ => Real.log a + t)) (z, s) = _
    rw [mfderiv_prodMap mdifferentiableAt_id hadd, mfderiv_id, mfderiv_eq_fderiv,
      fderiv_const_add, fderiv_fun_id]
    ext u <;> rfl
  have hD : ∀ u : TangentSpace IR (((⟨j, z⟩ : Σ i,
      (orthogonalSphereQuotientManifold (ρ i) (hdet i) (hfree i)).Carrier), s) : _ × ℝ),
      mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) L (c (⟨j, z⟩, s))
        (mfderiv IR (𝓡 4) c (⟨j, z⟩, s) u) = u := by
    intro u
    have hcomp : mfderiv IR IR (L ∘ c ∘ ι) (z, s) =
        (mfderiv (𝓡 4) IR L (c (ι (z, s)))).comp
          ((mfderiv IR (𝓡 4) c (ι (z, s))).comp (mfderiv IR IR ι (z, s))) := by
      rw [mfderiv_comp (z, s) hLd (hcd.comp (z, s) hιd), mfderiv_comp (z, s) hcd hιd]
      rfl
    have h1 := congrArg (fun A => A u) hcomp
    rw [hFG.mfderiv_eq, hGd, hι] at h1
    exact h1.symm
  rw [hD v, hD w]
  refine (SmoothRiemannianMetric.prod_inner (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
    (euclideanMetric (E := ℝ)) (L (c (⟨j, z⟩, s))) v w).trans ?_
  rw [Collar.productMetric_inner]
  have hLy := hLc z s hq.2
  have e1 : ∀ y' : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ,
      y' = (z, Real.log a + s) →
      (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j)).inner y'.1 v.1 w.1 =
        (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j)).inner z v.1 w.1 := by
    rintro _ rfl
    rfl
  refine congrArg₂ (· + ·) ((e1 _ hLy).trans (hg j z v.1 w.1).symm) ?_
  change @inner ℝ ℝ _ v.2 w.2 = v.2 * w.2
  simp [mul_comm]

end Iso

section Orient

/-- The differential of the logarithmic reparametrization: `(u, σ) ↦ (u, (T + R₀ j) eˢ σ)`. -/
theorem mfderiv_logReparam (j : J)
    (z : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) (s : ℝ) :
    mfderiv IR IR (SigmaCylinder.logReparam (X := fun i =>
      (orthogonalSphereQuotientManifold (ρ i) (hdet i) (hfree i)).Carrier) T R₀ hb) (⟨j, z⟩, s) =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prodMap
        (((T + R₀ j) * Real.exp s) • ContinuousLinearMap.id ℝ ℝ) := by
  set Φ := SigmaCylinder.logReparam (X := fun i =>
      (orthogonalSphereQuotientManifold (ρ i) (hdet i) (hfree i)).Carrier) T R₀ hb with hΦ
  set f : ℝ → ℝ := fun t => (T + R₀ j) * Real.exp t - R₀ j with hf
  set ι : (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ →
      (Σ i, (orthogonalSphereQuotientManifold (ρ i) (hdet i) (hfree i)).Carrier) × ℝ :=
    fun q' => (⟨j, q'.1⟩, q'.2) with hι_def
  have hιd : ∀ q', MDifferentiableAt IR IR ι q' := fun q' =>
    (((Topology.isLocalDiffeomorph_sigmaMk (I := 𝓡 3) (n := ∞) j).contMDiff.mdifferentiableAt
      (by simp)).comp q' mdifferentiableAt_fst).prodMk mdifferentiableAt_snd
  have hfd : HasDerivAt f ((T + R₀ j) * Real.exp s) s := by
    have := ((Real.hasDerivAt_exp s).const_mul (T + R₀ j)).sub_const (R₀ j)
    simpa [hf] using this
  have hfm : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) f s :=
    hfd.differentiableAt.mdifferentiableAt
  have hGd : MDifferentiableAt IR IR (Prod.map id f) (z, s) :=
    mdifferentiableAt_id.prodMap hfm
  have hΦd : MDifferentiableAt IR IR Φ (⟨j, z⟩, s) :=
    Φ.mdifferentiableAt (by simp) (mem_univ _)
  have heq : Φ ∘ ι = ι ∘ Prod.map id f := by
    funext q'
    rfl
  have h1 := mfderiv_comp (z, s) hΦd (hιd (z, s))
  have h2 := mfderiv_comp (z, s) (hιd (Prod.map id f (z, s))) hGd
  rw [heq] at h1
  rw [h1] at h2
  have hιid : ∀ q', mfderiv IR IR ι q' = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    fun q' => mfderiv_sigmaInc j q'
  rw [hιid, hιid] at h2
  erw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at h2
  refine h2.trans ?_
  rw [mfderiv_prodMap mdifferentiableAt_id hfm, mfderiv_id, mfderiv_eq_fderiv,
    hfd.hasFDerivAt.fderiv]
  ext u
  · rfl
  · have key : ∀ r : ℝ, r • ((T + R₀ j) * Real.exp s) = ((T + R₀ j) * Real.exp s) • r :=
      fun r => by rw [smul_eq_mul, smul_eq_mul, mul_comm]
    exact key u.2

variable (p : ∀ j, PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4)
    ((orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ) M ∞)
  (hsource : ∀ j, (p j).source = univ ×ˢ Ioi (0 : ℝ))
  (hPmap : ∀ j z t, P (⟨j, z⟩, t) = p j (z, t)) (hPS : P.source = univ ×ˢ Ioi (0 : ℝ))

include hsource hPmap hPS in
omit [T2Space M] in
/-- **The neck carries the time-first orientation of `(Σ_j S³/Γ_j) × ℝ` to `o`** on its inner half. -/
theorem aleNeck_orientation (hR₀ : ∀ j, 0 ≤ R₀ j) (hT : ∀ j, R₀ j < T)
    (h : SmoothRiemannianMetric (𝓡 3)
      (Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier))
    (o : ManifoldOrientation (𝓡 4) M 4)
    (hpos : ∀ j z t (ht : 0 < t), Orientation.map (Fin 4)
      (((p j).isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (by rw [hsource]; exact ⟨mem_univ _, ht⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
          (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation).orientation
            (z, t)) =
          o.orientation (p j (z, t)))
    (x : Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) (s : ℝ)
    (hs : s ∈ Ioo (-Real.log 2) 0) :
    Orientation.map (Fin 4)
      (((aleNeck P R₀ T hb).isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (source_aleNeck P R₀ hb hR₀ hT hPS
          ⟨mem_univ x, hs.1, hs.2.trans (Real.log_pos one_lt_two)⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
      ((timeFirstOrientation h (Topology.manifoldOrientationUnion (by simp)
        (fun j => (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation))).orientation
          (x, s)) = o.orientation (aleNeck P R₀ T hb (x, s)) := by
  set Φ := SigmaCylinder.logReparam (X := fun i =>
      (orthogonalSphereQuotientManifold (ρ i) (hdet i) (hfree i)).Carrier) T R₀ hb with hΦ
  set τ := (T + R₀ x.1) * Real.exp s - R₀ x.1 with hτ_def
  have hτ : 0 < τ := collarTime_pos R₀ hR₀ hT x.1 ⟨hs.1, hs.2.trans (Real.log_pos one_lt_two)⟩
  have hPsrc : Φ (x, s) ∈ P.source := by rw [hPS]; exact ⟨mem_univ _, hτ⟩
  have hP := sigma_collar_preserves_timeFirstOrientation P p hPS hsource hPmap h
    (fun j => orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
    (fun j => (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation) o hpos
    x τ hτ
  set eΦ := (Φ.isLocalDiffeomorphAt IR IR ∞ (mem_univ (x, s))).mfderivToContinuousLinearEquiv
      (by simp) with heΦ
  set eP := (P.isLocalDiffeomorphAt IR (𝓡 4) ∞ hPsrc).mfderivToContinuousLinearEquiv (by simp) with heP
  have hcomp : (((aleNeck P R₀ T hb).isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (source_aleNeck P R₀ hb hR₀ hT hPS
          ⟨mem_univ x, hs.1, hs.2.trans (Real.log_pos one_lt_two)⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv = eΦ.toLinearEquiv.trans eP.toLinearEquiv := by
    ext u
    have hPd : MDifferentiableAt IR (𝓡 4) P (Φ (x, s)) := P.mdifferentiableAt (by simp) hPsrc
    have hΦd : MDifferentiableAt IR IR Φ (x, s) := Φ.mdifferentiableAt (by simp) (mem_univ _)
    exact congrArg (fun A => A u) (mfderiv_comp (x, s) hPd hΦd)
  rw [hcomp]
  refine (orientation_map_trans_fin (m := 4) eΦ.toLinearEquiv eP.toLinearEquiv _).trans ?_
  have e0 := timeFirstOrientation_orientation_eq_of_eq h h
    (Topology.manifoldOrientationUnion (by simp)
      (fun j => (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation))
    (Topology.manifoldOrientationUnion (by simp)
      (fun j => (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation))
    x x s τ rfl
  have hmap : Orientation.map (Fin 4) eΦ.toLinearEquiv
      ((timeFirstOrientation h (Topology.manifoldOrientationUnion (by simp)
        (fun j => (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation))).orientation
          (x, s)) =
      (timeFirstOrientation h (Topology.manifoldOrientationUnion (by simp)
        (fun j => (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation))).orientation
          (x, s) := by
    let e' : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ) := eΦ.toLinearEquiv
    have hd : (e' : (EuclideanSpace ℝ (Fin 3) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ)) =
        (((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prodMap
          (((T + R₀ x.1) * Real.exp s) • ContinuousLinearMap.id ℝ ℝ)) :
            (EuclideanSpace ℝ (Fin 3) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ)) := by
      refine LinearMap.ext fun u => ?_
      exact congrArg (fun A => A u) (mfderiv_logReparam R₀ hb x.1 x.2 s)
    have hdet' : 0 < LinearMap.det (e' : (EuclideanSpace ℝ (Fin 3) × ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 3) × ℝ)) := by
      rw [hd, ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap, ContinuousLinearMap.coe_id,
        LinearMap.det_id, one_mul, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
        LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_self, pow_one]
      exact mul_pos (hb x.1) (Real.exp_pos s)
    exact (Orientation.map_eq_iff_det_pos (M := EuclideanSpace ℝ (Fin 3) × ℝ) _ e' (by simp)).mpr hdet'
  rw [hmap, e0]
  exact hP

end Orient

end ALENeck

end IndexTheory
