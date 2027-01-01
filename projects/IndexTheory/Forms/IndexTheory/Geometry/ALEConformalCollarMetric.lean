import IndexTheory.Geometry.ALEFlatCutoffMetric
import IndexTheory.Geometry.ConformalRoundCollar
import IndexTheory.Topology.SigmaCollarAssembly
import IndexTheory.Topology.ExteriorCollarSmoothTruncation
import IndexTheory.Topology.ExteriorCollarTruncation

/-!
# The conformal round collar metric on an ALE manifold

The conformal exponent `u_{2R}` descends from the ends to a smooth function on `M` that vanishes
off the far parts. The metric `ĝ_R = e^{2u_{2R}} g_R` equals `g` off `{r ≥ R}`, is exactly the
product `dt² + g_round` in the log coordinates `t = log r` on every end where `r ≥ 4R` (with the
time-first orientation at the lift level), has vanishing signature density where `r > 2R`, and
`∫_M L₁(ĝ_R) dV = ∫_M L₁(g_R) dV → ∫_M L₁(g) dV` as `R → ∞`. The collar truncations are compact
with a smooth boundary atlas whose boundary is the slice `⊔_j S³/Γ_j × {T}`.
-/
noncomputable section
open Set Filter Manifold DifferentialGeometry Metric
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)

private local instance : NormedAddCommGroup (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace



/-! ### The conformal round collar on the ALE manifold (E04)

`ĝ_R = e^{2 u_{2R}} g_R`, where `g_R` is the flat cutoff metric (exactly flat for `r > 2R`) and
`u_S` is the descended radial conformal exponent of `IndexTheory.Geometry.ConformalRoundCollar`
(`0` for `r ≤ S`, `-log r` for `r ≥ 2S`). With `S = 2R` the conformal change happens only where
`g_R` is flat, and for `r ≥ 4R` every end is an exact round product `g_round + dt²` in the
coordinates `(z, log r)`. -/

/-! Local copy of the (private) metric locality of the curvature tensor. -/

section ConfLocality

open TopologicalSpace

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem confRm04StdLocal
    (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      g₁.inner y v w = g₂.inner y v w)
    (X Y Z W : TangentSpace I x) :
    metricRm04StandardAt g₁ x X Y Z W = metricRm04StandardAt g₂ x X Y Z W := by
  obtain ⟨s, hsg, hs, hxs⟩ := mem_nhds_iff.mp hmetric
  let U : Opens M :=
    ⟨s ∩ (chartAt H x).source, hs.inter (chartAt H x).open_source⟩
  let xu : U := ⟨x, hxs, mem_chart_source H x⟩
  let _ : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : SecondCountableTopology H := I.secondCountableTopology
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let e : U ≃ₜ ((chartAt H x) '' (U : Set M)) :=
    (chartAt H x).homeomorphOfImageSubsetSource (fun _ hy => hy.2) rfl
  let _ : SecondCountableTopology U := e.secondCountableTopology
  let _ : SigmaCompactSpace U := inferInstance
  let toU (v : TangentSpace I x) : TangentSpace I xu :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) xu).symm
      (tangentSpaceModelContinuousLinearEquiv (I := I) x v)
  have htoU (v : TangentSpace I x) :
      mfderiv I I (Subtype.val : U → M) xu (toU v) = v := by
    rw [mfderiv_subtype_val_apply]
    apply (tangentSpaceModelContinuousLinearEquiv (I := I) x).injective
    change (tangentSpaceModelContinuousLinearEquiv (I := I) x)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) xu).symm
          (tangentSpaceModelContinuousLinearEquiv (I := I) x v)) =
      tangentSpaceModelContinuousLinearEquiv (I := I) x v
    rw [tangentSpaceModelContinuousLinearEquiv_symm_apply]
    exact tangentSpaceModelContinuousLinearEquiv_apply (I := I) x v
  have hrestrict : g₁.restrictOpen U = g₂.restrictOpen U := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    exact hsg y.property.1 v w
  have h₁ := metricRm04StandardAt_restrictOpen g₁ U xu (toU X) (toU Y) (toU Z) (toU W)
  have h₂ := metricRm04StandardAt_restrictOpen g₂ U xu (toU X) (toU Y) (toU Z) (toU W)
  rw [htoU, htoU, htoU, htoU] at h₁ h₂
  exact h₁.symm.trans ((congrArg
    (fun g => metricRm04StandardAt g xu (toU X) (toU Y) (toU Z) (toU W))
      hrestrict).trans h₂)

private theorem confRm04AtLocal
    (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      g₁.inner y v w = g₂.inner y v w) :
    metricRm04At g₁ x = metricRm04At g₂ x := by
  ext v
  have hv : vec4 (v 0) (v 1) (v 2) (v 3) = v := by
    ext i
    fin_cases i <;> rfl
  simpa only [metricRm04StandardAt_apply, hv] using
    confRm04StdLocal g₁ g₂ x hmetric
      (v 0) (v 1) (v 2) (v 3)


end ConfLocality

section ALEConformal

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

local notation "Ext" j => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi (R₀ j)))
  (isOpen_Ioi.preimage continuous_norm))

include hp hsource in
omit [Fintype J] [IsManifold (𝓡 4) ∞ M] [T2Space M] in
private theorem endRadius_lt_of_not_mem_far (R : ℝ) (j : J) (y : aleEnd ρ hdet hfree p j)
    (hy : (y : M) ∉ aleEndFar ρ hdet hfree R₀ e R j) :
    ((p j).symm (y : M)).2 + R₀ j < R := by
  have hs : (p j).symm y ∈ univ ×ˢ Ioi (0 : ℝ) := hsource j ▸ (p j).map_target y.property
  by_contra hge
  apply hy
  have hy' := (hp j ((p j).symm y).1 ((p j).symm y).2 hs.2).symm.trans
    ((p j).right_inv y.property)
  exact ⟨_, ⟨_, ⟨⟨_, rfl⟩, by simp only; linarith⟩, rfl⟩, hy'⟩

/-- The radial profile `r ↦ -ψ((r - S)/S) log r` of the conformal collar exponent:
`collarConformalExponent S x = collarRadialExponent S ‖x‖`. -/
def collarRadialExponent (S r : ℝ) : ℝ :=
  -(Real.smoothTransition ((r - S) / S) * Real.log r)

private theorem collarRadialExponent_of_le {S r : ℝ} (hS : 0 < S) (hr : r ≤ S) :
    collarRadialExponent S r = 0 := by
  rw [collarRadialExponent, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hS.le), zero_mul, neg_zero]

private theorem contDiffAt_collarRadialExponent (S : ℝ) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ ∞ (collarRadialExponent S) r :=
  ((Real.smoothTransition.contDiffAt.comp r
    ((contDiffAt_id.sub contDiffAt_const).div_const S)).mul
    (Real.contDiffAt_log.mpr hr.ne')).neg

omit [Fintype J] [IsManifold (𝓡 4) ∞ M] [T2Space M] in
private theorem contMDiffAt_endRadius (j : J) {y : M} (hy : y ∈ (p j).target) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ (fun y => ((p j).symm y).2 + R₀ j) y :=
  (contMDiff_snd.contMDiffAt.comp y
    ((p j).symm.contMDiffOn_toFun.contMDiffAt ((p j).open_target.mem_nhds hy))).add
    contMDiffAt_const

/-- The descended exponent as a plain function: on the end `j` the radial profile of the end
radius `r = t + R₀ j`, and `0` off the ends. -/
private def aleCollarExponentFun (S : ℝ) (y : M) : ℝ :=
  ∑ j, (aleEnd ρ hdet hfree p j : Set M).indicator
    (fun y => collarRadialExponent S (((p j).symm y).2 + R₀ j)) y

include hR₀ hsource hp in
omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
private theorem contMDiff_aleCollarExponentFun {S : ℝ} (hS : 0 < S) (hSR : ∀ j, R₀ j < S) :
    ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (aleCollarExponentFun ρ hdet hfree R₀ p S) := by
  unfold aleCollarExponentFun
  refine contMDiff_finsetSum (fun j _ => ?_)
  intro x
  by_cases hx : x ∈ (aleEnd ρ hdet hfree p j : Set M)
  · have hev : (aleEnd ρ hdet hfree p j : Set M).indicator
          (fun y => collarRadialExponent S (((p j).symm y).2 + R₀ j)) =ᶠ[𝓝 x]
        (fun y => collarRadialExponent S (((p j).symm y).2 + R₀ j)) := by
      filter_upwards [(aleEnd ρ hdet hfree p j).isOpen.mem_nhds hx] with y hy
      exact Set.indicator_of_mem hy _
    have hs : (p j).symm x ∈ univ ×ˢ Ioi (0 : ℝ) := hsource j ▸ (p j).map_target hx
    have hr : 0 < ((p j).symm x).2 + R₀ j := by
      have h1 : 0 < ((p j).symm x).2 := hs.2
      linarith [hR₀ j]
    have hc0 := (contDiffAt_collarRadialExponent S hr).contMDiffAt.comp x
        (contMDiffAt_endRadius ρ hdet hfree R₀ p j hx)
    have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞
        (fun y => collarRadialExponent S (((p j).symm y).2 + R₀ j)) x := hc0
    exact hc.congr_of_eventuallyEq hev
  · have hnf : x ∉ aleEndFar ρ hdet hfree R₀ e S j :=
      fun h => hx (aleEndFar_subset ρ hdet hfree R₀ e p hsource hp S hSR j h)
    have hev : (aleEnd ρ hdet hfree p j : Set M).indicator
          (fun y => collarRadialExponent S (((p j).symm y).2 + R₀ j)) =ᶠ[𝓝 x]
        fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_aleEndFar ρ hdet hfree R₀ e S j).isOpen_compl.mem_nhds hnf]
        with y hy
      by_cases hyj : y ∈ (aleEnd ρ hdet hfree p j : Set M)
      · rw [Set.indicator_of_mem hyj]
        exact collarRadialExponent_of_le hS
          (endRadius_lt_of_not_mem_far ρ hdet hfree R₀ e p hsource hp S j ⟨y, hyj⟩ hy).le
      · exact Set.indicator_of_notMem hyj _
    exact contMDiffAt_const.congr_of_eventuallyEq hev

open Classical in
/-- **The conformal collar exponent `u_S` on `M`.** On the end `j` it is the radial exponent
`-ψ((r - S)/S) log r` of the end radius `r = t + R₀ j`; it vanishes on `r ≤ S` and therefore
extends by `0` over the core. (It is the zero function if `S ≤ 0` or `S ≤ R₀ j` for some `j`,
where the construction is not used.) -/
def aleCollarExponent (S : ℝ) : C^∞⟮𝓡 4, M; ℝ⟯ :=
  if h : 0 < S ∧ ∀ j, R₀ j < S then
    ⟨aleCollarExponentFun ρ hdet hfree R₀ p S,
      contMDiff_aleCollarExponentFun ρ hdet hfree R₀ hR₀ e p hsource hp h.1 h.2⟩
  else 0

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- **The descended exponent lifts to the Euclidean collar exponent** on every end. -/
theorem aleCollarExponent_endCover {S : ℝ} (hS : 0 < S) (hSR : ∀ j, R₀ j < S) (j : J)
    (x : Ext j) :
    aleCollarExponent ρ hdet hfree R₀ hR₀ e p hsource hp S
        (orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) x) =
      collarConformalExponent S (x : E4) := by
  have hmem : (orthogonalExteriorEndCover (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j)
      (hsource j) x : M) ∈ (aleEnd ρ hdet hfree p j : Set M) :=
    (orthogonalExteriorEndCover (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) (hsource j) x).property
  unfold aleCollarExponent
  simp only [hS, hSR, implies_true, and_self, ↓reduceDIte]
  change aleCollarExponentFun ρ hdet hfree R₀ p S
    (orthogonalExteriorEndCover (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) (hsource j) x : M) = _
  unfold aleCollarExponentFun
  rw [Finset.sum_eq_single j]
  · rw [Set.indicator_of_mem hmem, orthogonalExteriorEndCover_radius]
    rfl
  · intro i _ hij
    exact Set.indicator_of_notMem (fun hi => Set.disjoint_left.mp
      (aleEnd_pairwise_disjoint ρ hdet hfree e p hsource hp hij) hi hmem) _
  · intro h
    exact absurd (Finset.mem_univ j) h

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- `u_S` vanishes off the far parts `{r ≥ S}` of the ends (in particular on the core). -/
theorem aleCollarExponent_of_not_mem {S : ℝ} (hS : 0 < S) (hSR : ∀ j, R₀ j < S) (y : M)
    (hy : ∀ j, y ∉ aleEndFar ρ hdet hfree R₀ e S j) :
    aleCollarExponent ρ hdet hfree R₀ hR₀ e p hsource hp S y = 0 := by
  unfold aleCollarExponent
  simp only [hS, hSR, implies_true, and_self, ↓reduceDIte]
  change aleCollarExponentFun ρ hdet hfree R₀ p S y = 0
  unfold aleCollarExponentFun
  refine Finset.sum_eq_zero (fun j _ => ?_)
  by_cases hyj : y ∈ (aleEnd ρ hdet hfree p j : Set M)
  · rw [Set.indicator_of_mem hyj]
    exact collarRadialExponent_of_le hS
      (endRadius_lt_of_not_mem_far ρ hdet hfree R₀ e p hsource hp S j ⟨y, hyj⟩ (hy j)).le
  · exact Set.indicator_of_notMem hyj _

/-- **The conformal round collar metric** `ĝ_R = e^{2u_{2R}} g_R` on `M`. -/
def aleConformalCollarMetric (R : ℝ) : SmoothRiemannianMetric (𝓡 4) M :=
  conformalMetric (aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)
    (aleCollarExponent ρ hdet hfree R₀ hR₀ e p hsource hp (2 * R))

/-- `ĝ_R = g` away from the far parts `{r ≥ R}` of the ends. -/
theorem aleConformalCollarMetric_inner_of_not_mem {R : ℝ} (hR0 : 0 < R) (hR : ∀ j, R₀ j < R)
    (x : M) (hx : ∀ j, x ∉ aleEndFar ρ hdet hfree R₀ e R j) (v w : TangentSpace (𝓡 4) x) :
    (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R).inner x v w =
      g.inner x v w := by
  have hS : 0 < 2 * R := by positivity
  have hSR : ∀ j, R₀ j < 2 * R := fun i => by linarith [hR i, hR₀ i]
  have hu := aleCollarExponent_of_not_mem ρ hdet hfree R₀ hR₀ e p hsource hp hS hSR x
    (fun j hj => hx j (by
      obtain ⟨_, ⟨q, ⟨hq1, hq2⟩, rfl⟩, rfl⟩ := hj
      exact ⟨_, ⟨q, ⟨hq1, by linarith⟩, rfl⟩, rfl⟩))
  rw [aleConformalCollarMetric, conformalMetric_inner, hu, mul_zero, Real.exp_zero, one_mul,
    aleFlatCutoffMetric_inner_of_not_mem ρ hdet hfree R₀ hR₀ e p hsource hp g hR x hx]

/-- **The lift of `ĝ_R` over each end** is `e^{2 u_{2R}} ` times the flat cutoff of the lifted
end metric, with `u_{2R}` the Euclidean collar exponent. -/
theorem aleConformalCollarMetric_pull {R : ℝ} (hR0 : 0 < R) (hR : ∀ j, R₀ j < R) (j : J)
    (x : Ext j) (v w : E4) :
    (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R).inner
        (orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) x)
        (mfderiv (𝓡 4) (𝓡 4) (orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j)
          (p j)) x v)
        (mfderiv (𝓡 4) (𝓡 4) (orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j)
          (p j)) x w) =
      Real.exp (2 * collarConformalExponent (2 * R) (x : E4)) *
        (flatCutoffMetric (Ext j) (orthogonalExteriorMetric (ρ j) (hdet j) (hfree j) (R₀ j)
          (hR₀ j) g (p j) (by rw [hsource j])) R).inner x v w := by
  have hS : 0 < 2 * R := by positivity
  have hSR : ∀ j, R₀ j < 2 * R := fun i => by linarith [hR i, hR₀ i]
  have hu := aleCollarExponent_endCover ρ hdet hfree R₀ hR₀ e p hsource hp hS hSR j x
  have h1 := orthogonalExteriorMetric_inner (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j)
    (aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) (p j) (by rw [hsource j]) x v w
  have h2 := orthogonalExteriorMetric_eq_localPullMetric_end (ρ j) (hdet j) (hfree j) (R₀ j)
    (hR₀ j) (aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) (p j) (hsource j)
  have h3 : localPullMetric ((aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R).restrictOpen
        ⟨(p j).target, (p j).open_target⟩)
      (orthogonalExteriorEndCover (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) (hsource j))
      (orthogonalExteriorEndCover_isLocalDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j)
        (p j) (hsource j)) =
      flatCutoffMetric _ (orthogonalExteriorMetric (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) g (p j)
        (by rw [hsource j])) R :=
    localPullMetric_aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g hR j
  rw [h2, h3] at h1
  rw [aleConformalCollarMetric, conformalMetric_inner, hu, ← h1]

/-- **Exact round product end (lift level).** For `‖x‖ ≥ 4R` the lift of `ĝ_R` is carried by
the logarithmic coordinates `x ↦ ([x/‖x‖], log ‖x‖)` isometrically onto `g_round + dt²` on
`(S³/Γ_j) × ℝ`. -/
theorem aleConformalCollarMetric_pull_eq_product {R : ℝ} (hR0 : 0 < R) (hR : ∀ j, R₀ j < R)
    (j : J) (x : Ext j) (hx : 4 * R ≤ ‖(x : E4)‖) (v w : E4) :
    (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R).inner
        (orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) x)
        (mfderiv (𝓡 4) (𝓡 4) (orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j)
          (p j)) x v)
        (mfderiv (𝓡 4) (𝓡 4) (orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j)
          (p j)) x w) =
      ((orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j)).prod
          (euclideanMetric (E := ℝ))).inner
        (logExteriorCoordinates (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) x)
        (mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ))
          (logExteriorCoordinates (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j)) x v)
        (mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ))
          (logExteriorCoordinates (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j)) x w) := by
  have hS : 0 < 2 * R := by positivity
  rw [aleConformalCollarMetric_pull ρ hdet hfree R₀ hR₀ e p hsource hp g hR0 hR j x v w,
    flatCutoffMetric_inner_of_ge _ _ hR0 x (by linarith) v w]
  have hx' : 2 * (2 * R) ≤ ‖(x : E4)‖ := by linarith
  have hpos : 0 < ‖(x : E4)‖ := by linarith
  refine Eq.trans ?_ (collarConformalMetric_eq_product (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j)
    (2 * R) hS x hx' v w)
  rw [collarConformalMetric_inner_of_two_mul_le (2 * R) hS hx',
    collarConformalExponent_of_two_mul_le (2 * R) hS hx',
    show (2 : ℝ) * -Real.log ‖(x : E4)‖ = -Real.log (‖(x : E4)‖ ^ 2) by
      rw [Real.log_pow]; push_cast; ring,
    Real.exp_neg, Real.exp_log (pow_pos hpos 2)]

/-- **`g_R` is flat on the far end** `r > 2R` (the curvature tensor vanishes there). -/
theorem metricRm04At_aleFlatCutoffMetric_eq_zero {R : ℝ} (hR0 : 0 < R) (hR : ∀ j, R₀ j < R)
    (j : J) (x : Ext j) (hx : 2 * R < ‖(x : E4)‖) :
    metricRm04At (aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)
      (orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) x) = 0 := by
  set gR := aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R
  let q := orthogonalExteriorEndCover (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) (hsource j)
  have hq := orthogonalExteriorEndCover_isLocalDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j)
    (hR₀ j) (p j) (hsource j)
  have heu : metricRm04At ((euclideanMetric (E := E4)).restrictOpen (Ext j)) x = 0 := by
    have h0 : riemannNormSq ((euclideanMetric (E := E4)).restrictOpen (Ext j)) x = 0 := by
      rw [riemannNormSq_restrictOpen]
      unfold riemannNormSq
      rw [metricRm04At_euclideanMetric_four]
      exact (Tensor0SBundle.normSq0S_eq_zero_iff _ _ _ _).mpr rfl
    exact (Tensor0SBundle.normSq0S_eq_zero_iff _ _ _ _).mp h0
  have hflat : metricRm04At (flatCutoffMetric (Ext j) (orthogonalExteriorMetric (ρ j) (hdet j)
      (hfree j) (R₀ j) (hR₀ j) g (p j) (by rw [hsource j])) R) x = 0 := by
    rw [confRm04AtLocal _ ((euclideanMetric (E := E4)).restrictOpen (Ext j)) x ?_]
    · exact heu
    · filter_upwards [(isOpen_lt continuous_const
        (continuous_norm.comp continuous_subtype_val)).mem_nhds hx] with y hy v w
      exact flatCutoffMetric_inner_of_ge _ _ hR0 y hy.le v w
  have hpull : metricRm04At (localPullMetric (gR.restrictOpen (aleEnd ρ hdet hfree p j)) q hq)
      x = 0 := by
    rw [localPullMetric_aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g hR j]
    exact hflat
  have h' : riemannNormSq (gR.restrictOpen (aleEnd ρ hdet hfree p j)) (q x) = 0 := by
    have h3 := normSq0S_metricRm04At_localPullMetric (gR.restrictOpen (aleEnd ρ hdet hfree p j))
      q hq x
    unfold riemannNormSq
    rw [← h3, hpull]
    exact (Tensor0SBundle.normSq0S_eq_zero_iff _ _ _ _).mpr rfl
  have hn := (riemannNormSq_restrictOpen gR (aleEnd ρ hdet hfree p j) (q x)).symm.trans h'
  exact (Tensor0SBundle.normSq0S_eq_zero_iff _ _ _ _).mp hn

/-- **`L₁(ĝ_R) = 0` on the far ends** `r > 2R`, in particular on the product ends `r ≥ 4R`
(`ĝ_R` is conformal to a flat metric there). -/
theorem metricSignatureDensity4_aleConformalCollarMetric_eq_zero {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ j, R₀ j < R) (o : ManifoldOrientation (𝓡 4) M 4) (j : J) {y : M}
    (hy : y ∈ aleEnd ρ hdet hfree p j) (hr : 2 * R < ((p j).symm y).2 + R₀ j) :
    metricSignatureDensity4 (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)
      o y = 0 := by
  obtain ⟨x, hx⟩ := orthogonalExteriorEndCover_surjective (ρ j) (hdet j) (hfree j) (R₀ j)
    (hR₀ j) (p j) (hsource j) ⟨y, hy⟩
  have hrad := orthogonalExteriorEndCover_radius (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j)
    (hsource j) x
  rw [hx] at hrad
  have hxy : orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) x = y :=
    congrArg Subtype.val hx
  rw [← hxy]
  exact metricSignatureDensity4_conformalMetric_eq_zero_of_flat _ _ o _
    (metricRm04At_aleFlatCutoffMetric_eq_zero ρ hdet hfree R₀ hR₀ e p hsource hp g hR0 hR j x
      (by rw [← hrad]; exact hr))

/-- **Logarithmic end coordinates on `M`**: `y = p_j(z, t) ↦ (z, log (t + R₀ j))`, i.e.
`(z, log r)`. -/
def aleEndLogCoordinates (j : J) (y : M) :
    (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ :=
  logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j) ((p j).symm y)

include hsource in
omit [Fintype J] [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- The end log coordinates composed with the end lift are the Euclidean log coordinates. -/
theorem aleEndLogCoordinates_comp (j : J) (x : Ext j) :
    aleEndLogCoordinates ρ hdet hfree R₀ p j
        (orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) x) =
      logExteriorCoordinates (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) x := by
  have hs : orthogonalExteriorCoordinates (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) x ∈
      (p j).source := by
    rw [hsource j]
    refine ⟨mem_univ _, ?_⟩
    change 0 < ‖x.val‖ - R₀ j
    exact sub_pos.mpr x.property
  have hl := (p j).left_inv hs
  rw [logExteriorCoordinates_eq_comp]
  unfold aleEndLogCoordinates
  change logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j)
      ((p j).symm ((p j) (orthogonalExteriorCoordinates (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j)
        x))) = _
  exact congrArg (⇑(logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j))) hl

/-- **Exact round product ends on `M`.** On the end `j`, where `r ≥ 4R`, the end log
coordinates `y ↦ (z, log r)` are a local isometry from `(M, ĝ_R)` to
`((S³/Γ_j) × ℝ, g_round + dt²)`. -/
theorem aleConformalCollarMetric_eq_product {R : ℝ} (hR0 : 0 < R) (hR : ∀ j, R₀ j < R) (j : J)
    {y : M} (hy : y ∈ aleEnd ρ hdet hfree p j) (hr : 4 * R ≤ ((p j).symm y).2 + R₀ j)
    (v w : TangentSpace (𝓡 4) y) :
    (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R).inner y v w =
      ((orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j)).prod
          (euclideanMetric (E := ℝ))).inner
        (aleEndLogCoordinates ρ hdet hfree R₀ p j y)
        (mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) (aleEndLogCoordinates ρ hdet hfree R₀ p j) y v)
        (mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) (aleEndLogCoordinates ρ hdet hfree R₀ p j) y w) := by
  obtain ⟨x, hx⟩ := orthogonalExteriorEndCover_surjective (ρ j) (hdet j) (hfree j) (R₀ j)
    (hR₀ j) (p j) (hsource j) ⟨y, hy⟩
  have hrad := orthogonalExteriorEndCover_radius (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j)
    (hsource j) x
  rw [hx] at hrad
  have hxn : 4 * R ≤ ‖(x : E4)‖ := by rw [← hrad]; exact hr
  have hxy : orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) x = y :=
    congrArg Subtype.val hx
  subst hxy
  have hf := orthogonalExteriorMap_isLocalDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j)
    (p j) (by rw [hsource j])
  have hsurj : ∀ u : E4, ∃ u' : E4, mfderiv (𝓡 4) (𝓡 4)
      (orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j)) x u' = u :=
    fun u => ⟨(hf.mfderivToContinuousLinearEquiv infty_ne_zero x).symm u, by
      rw [← hf.mfderivToContinuousLinearEquiv_coe infty_ne_zero x]
      exact (hf.mfderivToContinuousLinearEquiv infty_ne_zero x).apply_symm_apply u⟩
  obtain ⟨v', rfl⟩ := hsurj v
  obtain ⟨w', rfl⟩ := hsurj w
  have hs : (p j).symm (orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) x) ∈
      univ ×ˢ Ioi (0 : ℝ) := hsource j ▸ (p j).map_target hy
  have h1 : MDifferentiableAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) (p j).symm
      (orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) x) :=
    ((p j).symm.contMDiffOn_toFun.contMDiffAt ((p j).open_target.mem_nhds hy)).mdifferentiableAt
      (by simp)
  have hmem : (p j).symm (orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) x)
      ∈ (logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j)).source := by
    refine ⟨mem_univ _, ?_⟩
    have h0 : 0 < ((p j).symm
      (orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) x)).2 := hs.2
    change -R₀ j < _
    linarith [hR₀ j]
  have h2 : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ))
      (logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j))
      ((p j).symm (orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) x)) :=
    ((logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j)).contMDiffOn_toFun.contMDiffAt
      ((logShiftPartialDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j)).open_source.mem_nhds
        hmem)).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) (aleEndLogCoordinates ρ hdet hfree R₀ p j)
      (orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) x) :=
    h2.comp _ h1
  have hcomp : aleEndLogCoordinates ρ hdet hfree R₀ p j ∘
      orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) =
      logExteriorCoordinates (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) :=
    funext (aleEndLogCoordinates_comp ρ hdet hfree R₀ hR₀ p hsource j)
  have hd : ∀ u : E4, mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) (aleEndLogCoordinates ρ hdet hfree R₀ p j)
      (orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) x)
      (mfderiv (𝓡 4) (𝓡 4) (orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j))
        x u) =
      mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ))
        (logExteriorCoordinates (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j)) x u := fun u => by
    rw [← hcomp]
    exact (mfderiv_comp_apply x hF (hf.mdifferentiable (by simp) x) u).symm
  rw [hd, hd, aleEndLogCoordinates_comp ρ hdet hfree R₀ hR₀ p hsource j x]
  exact aleConformalCollarMetric_pull_eq_product ρ hdet hfree R₀ hR₀ e p hsource hp g hR0 hR j x
    hxn v' w'

omit [Fintype J] [T2Space M] in
/-- **Orientation compatibility of the product ends (lift level).** If every end chart carries
the time-first product orientation to `o` (the hypothesis of the ALE Chern–Gauss–Bonnet
theorem), then the change of coordinates from the end lift to the log coordinates,
`D(log) ∘ D(lift)⁻¹`, carries `o` to the time-first (outward-normal-first) orientation of
`(S³/Γ_j) × ℝ`. -/
theorem orientation_aleEndLogCoordinates (o : ManifoldOrientation (𝓡 4) M 4)
    (hpos : ∀ j z t (ht : 0 < t), Orientation.map (Fin 4)
      (((p j).isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞
        (by rw [hsource]; exact ⟨mem_univ _, ht⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
          (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation).orientation
            (z, t)) =
          o.orientation (p j (z, t)))
    (j : J) (x : Ext j) :
    Orientation.map (Fin 4)
      (((orthogonalExteriorMap_isLocalDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j)
        (by rw [hsource j])).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.symm.trans
        ((logExteriorCoordinates_isLocalDiffeomorph (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j)
          x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv)
      (o.orientation (orthogonalExteriorMap (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j) x)) =
      (timeFirstOrientation (orientedOrthogonalSphereRoundMetric (ρ j) (hdet j) (hfree j))
        (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).orientation).orientation
        (logExteriorCoordinates (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) x) := by
  rw [← orthogonalExteriorMap_positive (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) (p j)
    (by rw [hsource j]) o (hpos j) x, ← orientation_map_trans_fin]
  rw [← logExteriorCoordinates_positive (ρ j) (hdet j) (hfree j) (R₀ j) (hR₀ j) x]
  congr 1
  congr 1
  apply LinearEquiv.ext
  intro v
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

include p hsource hp in
/-- **Item 4: smooth compact truncations.** For `T > 0`, `K_T = K ∪ {t ≤ T}` (the collar
parameter is `t = r - R₀ j` on the end `j`) is compact, its frontier is the slice
`⊔_j S³/Γ_j × {T}`, and it carries a smooth boundary atlas whose boundary points are exactly
that slice. -/
theorem aleTruncation_smoothBoundary [Nonempty J] (hK : IsCompact K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0) {T : ℝ} (hT : 0 < T) :
    IsCompact (exteriorCollarTruncation e T) ∧
      frontier (exteriorCollarTruncation e T) = range (fun z => (e (z, ⟨T, hT.le⟩) : M)) ∧
      ∃ C : Topology.SmoothBoundaryAtlas (𝓡 4) 4 (exteriorCollarTruncation e T),
        ∀ x : exteriorCollarTruncation e T,
          C.ambientChart x x.val 0 = 0 ↔ x.val ∈ range (fun z => (e (z, ⟨T, hT.le⟩) : M)) := by
  have : Nonempty (Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) := by
    obtain ⟨j⟩ := ‹Nonempty J›
    exact ⟨⟨j, Classical.choice (inferInstance : Nonempty
      (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier)⟩⟩
  obtain ⟨P, hPS, hmap, _, _⟩ := exists_partialDiffeomorph_sigma_collar e p hsource hp
  have hPs : univ ×ˢ Ioi (0 : ℝ) ⊆ P.source := by rw [hPS]
  have hP (z : Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier)
      (t : ℝ) (ht : 0 < t) : P (z, t) = (e (z, ⟨t, ht.le⟩) : M) := by
    rcases z with ⟨j, z⟩
    rw [hmap]
    exact hp j z t ht
  exact ⟨isCompact_exteriorCollarTruncation hK e T,
    frontier_exteriorCollarTruncation hK.isClosed e hzero hT,
    exists_smoothBoundaryAtlas_exteriorCollarTruncation hK.isClosed e hzero P hPs hP hT⟩

end ALEConformal


section ALEConformalIntegral

open MeasureTheory DifferentialGeometry.Integral.Measure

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

local notation "Ext" j => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi (R₀ j)))
  (isOpen_Ioi.preimage continuous_norm))

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Conformal invariance:** `∫_M L₁(ĝ_R) dV_{ĝ_R} = ∫_M L₁(g_R) dV_{g_R}`. -/
theorem integral_signatureDensity_aleConformalCollarMetric [SigmaCompactSpace M]
    (o : ManifoldOrientation (𝓡 4) M 4) (R : ℝ) :
    ∫ x, metricSignatureDensity4 (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)
        o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M)
          (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) =
      ∫ x, metricSignatureDensity4 (aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)
        o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M)
          (aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) := by
  have h := setIntegral_metricSignatureDensity4_conformalMetric
    (aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)
    (aleCollarExponent ρ hdet hfree R₀ hR₀ e p hsource hp (2 * R)) o MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at h
  exact h

/-- **Main limit (E04).** `∫_M L₁(ĝ_R) dV_{ĝ_R} → ∫_M L₁(g) dV_g` as `R → ∞`. -/
theorem tendsto_integral_signatureDensity_aleConformalCollarMetric (hK : IsCompact K)
    (o : ManifoldOrientation (𝓡 4) M 4) {C τ Rdecay : J → ℝ} (hC : ∀ j, 0 ≤ C j)
    (hτ : ∀ j, 0 < τ j)
    (hdecay : ∀ j (k : ℕ), k ≤ 2 → ∀ x : Ext j, Rdecay j ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen (Ext j) (orthogonalExteriorMetric (ρ j) (hdet j) (hfree j)
          (R₀ j) (hR₀ j) g (p j) (by rw [hsource j])) y -
            (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C j * ‖(x : E4)‖ ^ (-τ j - (k : ℝ))) :
    let _ : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    Tendsto (fun R => ∫ x, metricSignatureDensity4
        (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R) o x
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M)
          (aleConformalCollarMetric ρ hdet hfree R₀ hR₀ e p hsource hp g R)) atTop
      (𝓝 (∫ x, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g)) := by
  intro _
  refine Tendsto.congr (fun R => (integral_signatureDensity_aleConformalCollarMetric ρ hdet hfree
    R₀ hR₀ e p hsource hp g o R).symm) ?_
  exact tendsto_integral_signatureDensity_aleFlatCutoffMetric ρ hdet hfree R₀ hR₀ e p hsource hp g
    hK o hC hτ hdecay

end ALEConformalIntegral

end IndexTheory
