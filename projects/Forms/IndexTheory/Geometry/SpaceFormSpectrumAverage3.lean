import IndexTheory.Geometry.EtaEvenNaturality3
import IndexTheory.Geometry.EtaEvenSpaceForms3

/-!
# Descent of differential forms along a surjective local diffeomorphism

For a surjective smooth local diffeomorphism `pr : M → N`, pullback of `k`-forms is injective,
and a `k`-form `α` on `M` is a pullback `pr^* β` as soon as its "push-forward values"
`α(x) ∘ (dpr_x)⁻¹` agree on each fibre of `pr`. For a deck family `σ_γ` (with `pr ∘ σ_γ = pr` and
fibres equal to orbits) this holds for every `σ`-invariant form.

Consequently, for an orientation-preserving local isometry `pr` with deck family `σ`, the
`μ`-eigenspace of the odd signature operator `B` downstairs is isomorphic (by pullback) to the
`σ`-invariant part of the `μ`-eigenspace upstairs. For a round space form `S³/Γ` this says that
the multiplicity of `μ` in the canonical spectrum of `B` on `S³/Γ` is the dimension of the
`ρ(Γ)`-invariant `μ`-eigenforms of `B` on the round `S³`.
-/

noncomputable section

open Set Bundle Manifold Module DifferentialGeometry Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace IndexTheory

section CoveringDescent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {pr : M → N} {k : ℕ}

/-- The inverse of the differential of a local diffeomorphism at `x`. -/
def coverDerivInv (hpr : IsLocalDiffeomorph I I ∞ pr) (x : M) :
    TangentSpace I (pr x) →L[ℝ] TangentSpace I x :=
  ((hpr.mfderivToContinuousLinearEquiv (by simp) x).symm :
    TangentSpace I (pr x) →L[ℝ] TangentSpace I x)

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
theorem mfderiv_coverDerivInv (hpr : IsLocalDiffeomorph I I ∞ pr) (x : M)
    (v : TangentSpace I (pr x)) : mfderiv I I pr x (coverDerivInv hpr x v) = v := by
  have h := (hpr.mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply v
  rwa [← ContinuousLinearEquiv.coe_coe,
    IsLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe] at h

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
theorem coverDerivInv_eq_of_mfderiv (hpr : IsLocalDiffeomorph I I ∞ pr) (x : M)
    (v : TangentSpace I (pr x)) (w : TangentSpace I x) (h : mfderiv I I pr x w = v) :
    coverDerivInv hpr x v = w := by
  have h' := (hpr.mfderivToContinuousLinearEquiv (by simp) x).symm_apply_apply w
  rw [← ContinuousLinearEquiv.coe_coe (hpr.mfderivToContinuousLinearEquiv (by simp) x),
    IsLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe, h] at h'
  exact h'

/-- The value at `pr x` that a form `α` on `M` would induce from the point `x`:
`α(x) ∘ (dpr_x)⁻¹`. -/
def coverPushVal (hpr : IsLocalDiffeomorph I I ∞ pr) (α : DifferentialForm I M k) (x : M) :
    E [⋀^Fin k]→L[ℝ] ℝ :=
  (α x).compContinuousLinearMap (coverDerivInv hpr x)

/-- A form whose push-forward values agree along each fibre of `pr`. -/
def IsCoverCompatible (hpr : IsLocalDiffeomorph I I ∞ pr) (α : DifferentialForm I M k) : Prop :=
  ∀ x x', pr x = pr x' → coverPushVal hpr α x = coverPushVal hpr α x'

theorem coverPushVal_pullback (hpr : IsLocalDiffeomorph I I ∞ pr) (β : DifferentialForm I N k)
    (x : M) : coverPushVal hpr (DifferentialForm.pullback pr hpr.contMDiff β) x = β (pr x) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  change β (pr x) (fun i => mfderiv I I pr x (coverDerivInv hpr x (v i))) = β (pr x) v
  congr 1
  funext i
  exact mfderiv_coverDerivInv hpr x (v i)

/-- **Pullback along a surjective local diffeomorphism is injective.** -/
theorem pullback_injective_of_surjective (hpr : IsLocalDiffeomorph I I ∞ pr)
    (hs : Function.Surjective pr) :
    Function.Injective (DifferentialForm.pullback (k := k) pr hpr.contMDiff) := by
  intro u v huv
  apply ContMDiffSection.ext
  intro y
  obtain ⟨x, rfl⟩ := hs y
  have := congrArg (fun w => coverPushVal hpr w x) huv
  simp only [coverPushVal_pullback] at this
  exact this

/-- Pullbacks are compatible. -/
theorem isCoverCompatible_pullback (hpr : IsLocalDiffeomorph I I ∞ pr)
    (β : DifferentialForm I N k) :
    IsCoverCompatible hpr (DifferentialForm.pullback pr hpr.contMDiff β) := by
  intro x x' h
  rw [coverPushVal_pullback, coverPushVal_pullback, h]

/-- The raw family of values on `N` induced by a form on `M`, through chosen preimages. -/
def coverDescentFun (hpr : IsLocalDiffeomorph I I ∞ pr) (hs : Function.Surjective pr)
    (α : DifferentialForm I M k) (y : N) : E [⋀^Fin k]→L[ℝ] ℝ :=
  coverPushVal hpr α (hs y).choose

omit [IsManifold I ∞ N] in
theorem coverDescentFun_apply (hpr : IsLocalDiffeomorph I I ∞ pr) (hs : Function.Surjective pr)
    {α : DifferentialForm I M k} (hα : IsCoverCompatible hpr α) (x : M) :
    coverDescentFun hpr hs α (pr x) = coverPushVal hpr α x :=
  hα _ _ (hs (pr x)).choose_spec

private theorem coverDescent_smooth (hpr : IsLocalDiffeomorph I I ∞ pr)
    (hs : Function.Surjective pr) {α : DifferentialForm I M k} (hα : IsCoverCompatible hpr α)
    (y : N) :
    ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞
      (DeRham.formCoord I y (coverDescentFun hpr hs α)) y := by
  obtain ⟨x₀, rfl⟩ := hs y
  set L := (hpr x₀).localInverse with hL
  let W : Opens N := ⟨L.source, (hpr x₀).localInverse_open_source⟩
  have hy₀ : pr x₀ ∈ W := (hpr x₀).localInverse_mem_source
  have hsm : ContMDiff I I ∞ (fun p : W => L p.1) := by
    intro p
    exact (((hpr x₀).contMDiffOn_localInverse p.1 p.2).contMDiffAt
      (W.isOpen.mem_nhds p.2)).comp p contMDiff_subtype_val.contMDiffAt
  let P := DifferentialForm.pullback (fun p : W => L p.1) hsm α
  have hval : ∀ q : W, coverDescentFun hpr hs α q = P q := by
    intro q
    have hq : pr (L q.1) = q.1 := (hpr x₀).localInverse_right_inv q.2
    have hdL : MDifferentiableAt I I L q.1 :=
      (((hpr x₀).contMDiffOn_localInverse q.1 q.2).contMDiffAt
        (W.isOpen.mem_nhds q.2)).mdifferentiableAt (by simp)
    have hcomp : mfderiv I I (fun p : W => L p.1) q = mfderiv I I L q.1 := by
      have h := mfderiv_comp (I' := I) q hdL
        ((hasMFDerivAt_subtype_val (I := I) W q).mdifferentiableAt)
      rw [mfderiv_subtype_val (I := I) W q] at h
      exact h
    have hid : ∀ v : TangentSpace I q.1, mfderiv I I pr (L q.1) (mfderiv I I L q.1 v) = v := by
      have hev : pr ∘ L =ᶠ[𝓝 q.1] id :=
        Filter.eventuallyEq_of_mem (W.isOpen.mem_nhds q.2) ((hpr x₀).localInverse_eqOn_right)
      have h1 := mfderiv_comp (I' := I) q.1
        ((hpr.mdifferentiable (by simp)) (L q.1)) hdL
      rw [hev.mfderiv_eq, mfderiv_id] at h1
      intro v
      have := congrArg (fun T : TangentSpace I q.1 →L[ℝ] TangentSpace I q.1 => T v) h1
      exact this.symm
    have e1 : coverDescentFun hpr hs α q = coverPushVal hpr α (L q.1) := by
      have := coverDescentFun_apply hpr hs hα (L q.1)
      rw [hq] at this
      exact this
    rw [e1]
    refine ContinuousAlternatingMap.ext fun v => ?_
    change α (L q.1) (fun i => coverDerivInv hpr (L q.1) (v i)) =
      α (L q.1) (fun i => mfderiv I I (fun p : W => L p.1) q (v i))
    rw [hcomp]
    congr 1
    funext i
    exact coverDerivInv_eq_of_mfderiv hpr (L q.1) _ _ (hid (v i))
  refine (DeRham.contMDiffAt_opens_section_iff I W _ ⟨pr x₀, hy₀⟩).mp ?_
  have h := P.contMDiff_toFun ⟨pr x₀, hy₀⟩
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  exact congrArg (TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) q) (hval q)

/-- The descended form. -/
def coverDescent (hpr : IsLocalDiffeomorph I I ∞ pr) (hs : Function.Surjective pr)
    (α : DifferentialForm I M k) (hα : IsCoverCompatible hpr α) : DifferentialForm I N k :=
  DeRham.formOfCoord I (coverDescentFun hpr hs α) (coverDescent_smooth hpr hs hα)

/-- **Descent.** A compatible form is the pullback of its descended form. -/
theorem pullback_coverDescent (hpr : IsLocalDiffeomorph I I ∞ pr) (hs : Function.Surjective pr)
    (α : DifferentialForm I M k) (hα : IsCoverCompatible hpr α) :
    DifferentialForm.pullback pr hpr.contMDiff (coverDescent hpr hs α hα) = α := by
  apply ContMDiffSection.ext
  intro x
  rw [DifferentialForm.pullback_apply]
  change (coverDescentFun hpr hs α (pr x)).compContinuousLinearMap (mfderiv I I pr x) = α x
  rw [coverDescentFun_apply hpr hs hα x]
  refine ContinuousAlternatingMap.ext fun v => ?_
  change α x (fun i => coverDerivInv hpr x (mfderiv I I pr x (v i))) = α x v
  congr 1
  funext i
  exact coverDerivInv_eq_of_mfderiv hpr x _ _ rfl

/-- The pullbacks along `pr` are exactly the compatible forms. -/
theorem exists_pullback_eq_iff (hpr : IsLocalDiffeomorph I I ∞ pr) (hs : Function.Surjective pr)
    (α : DifferentialForm I M k) :
    (∃ β, DifferentialForm.pullback pr hpr.contMDiff β = α) ↔ IsCoverCompatible hpr α := by
  constructor
  · rintro ⟨β, rfl⟩
    exact isCoverCompatible_pullback hpr β
  · intro hα
    exact ⟨coverDescent hpr hs α hα, pullback_coverDescent hpr hs α hα⟩

omit [IsManifold I ∞ N] in
/-- **Deck-invariant forms are compatible.** If `pr ∘ σ γ = pr` for a family of smooth maps whose
orbits are the fibres of `pr`, every `σ`-invariant form is compatible. -/
theorem isCoverCompatible_of_invariant (hpr : IsLocalDiffeomorph I I ∞ pr) {Γ : Type*}
    (σ : Γ → M → M) (hσ : ∀ γ, ContMDiff I I ∞ (σ γ)) (hprσ : ∀ γ, pr ∘ σ γ = pr)
    (horb : ∀ x x', pr x = pr x' → ∃ γ, σ γ x = x') (α : DifferentialForm I M k)
    (hα : ∀ γ, DifferentialForm.pullback (σ γ) (hσ γ) α = α) : IsCoverCompatible hpr α := by
  intro x x' hxx'
  obtain ⟨γ, rfl⟩ := horb x x' hxx'
  have hd : ∀ w : TangentSpace I x,
      mfderiv I I pr (σ γ x) (mfderiv I I (σ γ) x w) = mfderiv I I pr x w := by
    have h1 := mfderiv_comp (I' := I) x ((hpr.mdifferentiable (by simp)) (σ γ x))
      (((hσ γ) x).mdifferentiableAt (by simp))
    rw [hprσ γ] at h1
    intro w
    exact (congrArg (fun T : TangentSpace I x →L[ℝ] TangentSpace I (pr x) => T w) h1).symm
  have hαx : α x = (α (σ γ x)).compContinuousLinearMap (mfderiv I I (σ γ) x) := by
    have := congrArg (fun w : DifferentialForm I M k => w x) (hα γ)
    simp only [DifferentialForm.pullback_apply] at this
    exact this.symm
  refine ContinuousAlternatingMap.ext fun v => ?_
  change α x (fun i => coverDerivInv hpr x (v i)) = α (σ γ x) (fun i => coverDerivInv hpr (σ γ x) (v i))
  rw [hαx]
  change α (σ γ x) (fun i => mfderiv I I (σ γ) x (coverDerivInv hpr x (v i))) = _
  congr 1
  funext i
  refine (coverDerivInv_eq_of_mfderiv hpr (σ γ x) _ _ ?_).symm
  rw [hd]
  exact mfderiv_coverDerivInv hpr x (v i)

/-- Pullbacks along `pr` are invariant under any `σ` with `pr ∘ σ = pr`. -/
theorem pullback_pullback_of_comp_eq (hpr : IsLocalDiffeomorph I I ∞ pr) {σ : M → M}
    (hσ : ContMDiff I I ∞ σ) (hprσ : pr ∘ σ = pr) (β : DifferentialForm I N k) :
    DifferentialForm.pullback σ hσ (DifferentialForm.pullback pr hpr.contMDiff β) =
      DifferentialForm.pullback pr hpr.contMDiff β := by
  rw [← DifferentialForm.pullback_comp]
  apply ContMDiffSection.ext
  intro x
  simp only [DifferentialForm.pullback_apply, hprσ]

end CoveringDescent

/-! ### Eigenspaces of `B` along a covering -/

section EvenCovering
open DifferentialGeometry.DifferentialForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- Pullback of even forms, `(f, w) ↦ (φ^* f, φ^* w)`. -/
def evenPullback {φ : M → N} (hφ : ContMDiff I I ∞ φ) :
    (DifferentialForm I N 0 × DifferentialForm I N 2) →ₗ[ℝ]
      (DifferentialForm I M 0 × DifferentialForm I M 2) :=
  LinearMap.prodMap (pullbackLinearMap φ hφ 0) (pullbackLinearMap φ hφ 2)

omit [FiniteDimensional ℝ E] in
theorem evenPullback_apply {φ : M → N} (hφ : ContMDiff I I ∞ φ)
    (u : DifferentialForm I N 0 × DifferentialForm I N 2) :
    evenPullback hφ u = (pullback φ hφ u.1, pullback φ hφ u.2) := rfl

/-- The even forms invariant under a family of smooth self-maps. -/
def evenInvariant {Γ : Type*} (σ : Γ → M → M) (hσ : ∀ γ, ContMDiff I I ∞ (σ γ)) :
    Submodule ℝ (DifferentialForm I M 0 × DifferentialForm I M 2) :=
  ⨅ γ, LinearMap.ker (evenPullback (hσ γ) - LinearMap.id)

omit [FiniteDimensional ℝ E] in
theorem mem_evenInvariant {Γ : Type*} (σ : Γ → M → M) (hσ : ∀ γ, ContMDiff I I ∞ (σ γ))
    (u : DifferentialForm I M 0 × DifferentialForm I M 2) :
    u ∈ evenInvariant σ hσ ↔ ∀ γ, evenPullback (hσ γ) u = u := by
  simp only [evenInvariant, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]

variable [BoundarylessManifold I M] [BoundarylessManifold I N]

/-- **Eigenforms downstairs are the invariant eigenforms upstairs.** For an orientation-preserving
local isometry `pr : M → N` which is surjective, with a deck family `σ` (`pr ∘ σ γ = pr`, fibres
are orbits), pullback identifies `ker (B_N - μ)` with the `σ`-invariant part of
`ker (B_M - μ)`; in particular their dimensions agree. -/
theorem finrank_ker_evenSignatureOperator3_eq_of_cover
    (gM : SmoothRiemannianMetric I M) (gN : SmoothRiemannianMetric I N)
    (oM : ManifoldOrientation I M 3) (oN : ManifoldOrientation I N 3)
    {pr : M → N} (hpr : IsLocalDiffeomorph I I ∞ pr) (hs : Function.Surjective pr)
    (hiso : ∀ x v w, gN.inner (pr x) (mfderiv I I pr x v) (mfderiv I I pr x w) = gM.inner x v w)
    (hor : ∀ x, Orientation.map (Fin 3)
      ((hpr x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv (oM.orientation x) =
        oN.orientation (pr x))
    {Γ : Type*} (σ : Γ → M → M) (hσ : ∀ γ, ContMDiff I I ∞ (σ γ)) (hprσ : ∀ γ, pr ∘ σ γ = pr)
    (horb : ∀ x x', pr x = pr x' → ∃ γ, σ γ x = x') (μ : ℝ) :
    finrank ℝ (LinearMap.ker (evenSignatureOperator3 gN oN - μ • LinearMap.id)) =
      finrank ℝ ↥(LinearMap.ker (evenSignatureOperator3 gM oM - μ • LinearMap.id) ⊓
        evenInvariant σ hσ) := by
  set P := evenPullback (I := I) hpr.contMDiff with hP
  have hinj : Function.Injective P := by
    intro u v huv
    have h1 := congrArg Prod.fst huv
    have h2 := congrArg Prod.snd huv
    exact Prod.ext (pullback_injective_of_surjective hpr hs h1)
      (pullback_injective_of_surjective hpr hs h2)
  have hcomm : ∀ u, evenSignatureOperator3 gM oM (P u) = P (evenSignatureOperator3 gN oN u) :=
    fun u => evenSignatureOperator3_pullback gM gN oM oN hpr.contMDiff hpr hiso hor u
  have hmap : Submodule.map P (LinearMap.ker (evenSignatureOperator3 gN oN - μ • LinearMap.id)) =
      LinearMap.ker (evenSignatureOperator3 gM oM - μ • LinearMap.id) ⊓ evenInvariant σ hσ := by
    ext u
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Submodule.mem_inf, mem_evenInvariant, sub_eq_zero]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨by rw [hcomm, hv, _root_.map_smul], fun γ => ?_⟩
      rw [hP, evenPullback_apply, evenPullback_apply]
      exact Prod.ext (pullback_pullback_of_comp_eq hpr (hσ γ) (hprσ γ) v.1)
        (pullback_pullback_of_comp_eq hpr (hσ γ) (hprσ γ) v.2)
    · rintro ⟨hker, hinv⟩
      have hc1 : IsCoverCompatible hpr u.1 :=
        isCoverCompatible_of_invariant hpr σ hσ hprσ horb u.1
          (fun γ => congrArg Prod.fst (hinv γ))
      have hc2 : IsCoverCompatible hpr u.2 :=
        isCoverCompatible_of_invariant hpr σ hσ hprσ horb u.2
          (fun γ => congrArg Prod.snd (hinv γ))
      let v : DifferentialForm I N 0 × DifferentialForm I N 2 :=
        (coverDescent hpr hs u.1 hc1, coverDescent hpr hs u.2 hc2)
      have hPv : P v = u := by
        rw [hP, evenPullback_apply]
        exact Prod.ext (pullback_coverDescent hpr hs u.1 hc1) (pullback_coverDescent hpr hs u.2 hc2)
      refine ⟨v, ?_, hPv⟩
      apply hinj
      rw [← hcomm, hPv, hker, _root_.map_smul, hPv]
  rw [← hmap]
  exact (Submodule.equivMapOfInjective P hinj _).finrank_eq

variable [T2Space N] [CompactSpace N] [I.Boundaryless]

/-- **Multiplicities of the canonical spectrum downstairs.** The multiplicity of `μ` in the
canonical spectrum of `B_N` is the dimension of the `σ`-invariant `μ`-eigenforms of `B_M`. -/
theorem card_evenSigEigenvalue_eq_finrank_invariant
    (gM : SmoothRiemannianMetric I M) (gN : SmoothRiemannianMetric I N)
    (oM : ManifoldOrientation I M 3) (oN : ManifoldOrientation I N 3)
    {pr : M → N} (hpr : IsLocalDiffeomorph I I ∞ pr) (hs : Function.Surjective pr)
    (hiso : ∀ x v w, gN.inner (pr x) (mfderiv I I pr x v) (mfderiv I I pr x w) = gM.inner x v w)
    (hor : ∀ x, Orientation.map (Fin 3)
      ((hpr x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv (oM.orientation x) =
        oN.orientation (pr x))
    {Γ : Type*} (σ : Γ → M → M) (hσ : ∀ γ, ContMDiff I I ∞ (σ γ)) (hprσ : ∀ γ, pr ∘ σ γ = pr)
    (horb : ∀ x x', pr x = pr x' → ∃ γ, σ γ x = x') (μ : ℝ) :
    Nat.card {i | evenSigEigenvalue gN oN i = μ} =
      finrank ℝ ↥(LinearMap.ker (evenSignatureOperator3 gM oM - μ • LinearMap.id) ⊓
        evenInvariant σ hσ) := by
  rw [← finrank_ker_evenSignatureOperator3_eq_of_cover gM gN oM oN hpr hs hiso hor σ hσ hprσ
    horb μ]
  exact ((finrank_eigen_eq_card (evenFormToL2 gN) (evenFormToL2_injective gN)
    (evenSignatureOperator3 gN oN)
    (fun u v => by
      rw [inner_evenFormToL2, inner_evenFormToL2]
      exact evenSignatureOperator3_symmetric gN oN u v)
    (evenSigBasis gN oN) (evenSigForm gN oN) (evenSigEigenvalue gN oN)
    (evenSigEigenvalue_spec gN oN).1 (evenSigEigenvalue_spec gN oN).2.1 μ
    (evenSigEigenvalue_fiber_finite gN oN μ)).2).symm

end EvenCovering

/-! ### Round spherical space forms -/

section SphereQuotientSpectrum
open Metric DifferentialGeometry.Geometry DifferentialGeometry.Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance etaCovFact : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

variable {Γ : Type*} [Group Γ] [Finite Γ]
variable (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1)

omit [Finite Γ] in
private theorem rho_inv_rho (γ : Γ) (x : E4) : ρ γ⁻¹ (ρ γ x) = x := by
  rw [← Function.comp_apply (f := ρ γ⁻¹), ← LinearIsometryEquiv.coe_mul, ← map_mul,
    inv_mul_cancel, map_one, LinearIsometryEquiv.coe_one, id]

/-- **The spectrum of `B` on a round space form from `S³`.** The multiplicity of `μ` in the
canonical spectrum of `B` on `S³/Γ` (descended round metric, quotient orientation) equals the
dimension of the space of `ρ(Γ)`-invariant smooth even forms `u` on the round `S³` (outward
orientation) with `B u = μ u`. -/
theorem card_evenSigEigenvalue_orthogonalSphereQuotient (μ : ℝ) :
    Nat.card {i | evenSigEigenvalue (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation i = μ} =
      finrank ℝ ↥(LinearMap.ker (evenSignatureOperator3 (roundMetric (E := E4) (n := 3))
          (sphereOrientation 3 (by decide)) - μ • LinearMap.id) ⊓
        evenInvariant (fun γ => (sphereDiffeo (n := 3) (ρ γ) : S3 → S3))
          (fun γ => (sphereDiffeo (n := 3) (ρ γ)).contMDiff)) := by
  refine card_evenSigEigenvalue_eq_finrank_invariant _ _ _ _
    (orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree)
    (orthogonalSphereProjection_surjective ρ hdet hfree) (fun x v w => ?_)
    (fun x => orthogonalSphereProjection_positive ρ hdet hfree x) _ _ (fun γ => ?_)
    (fun x x' h => ?_) μ
  · rw [← localPullMetric_inner (hf := orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree),
      localPullMetric_orientedOrthogonalSphereRoundMetric]
  · funext x
    refine (orthogonalSphereProjection_eq_iff ρ hdet hfree _ _).mpr ⟨γ, ?_⟩
    simp only [sphereDiffeo_coe]
  · obtain ⟨a, ha⟩ := (orthogonalSphereProjection_eq_iff ρ hdet hfree x x').mp h
    refine ⟨a⁻¹, Subtype.ext ?_⟩
    rw [sphereDiffeo_coe, ← ha, rho_inv_rho]


include hdet hfree in
/-- A deck transformation `x ↦ ρ(γ) x` of `S³` preserves the outward orientation (it covers the
identity of the oriented quotient). -/
theorem sphereDiffeo_rho_orientation (γ : Γ) (x : S3) :
    Orientation.map (Fin 3)
      (((sphereDiffeo (n := 3) (ρ γ)).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv ((sphereOrientation 3 (by decide)).orientation x) =
      (sphereOrientation 3 (by decide)).orientation (sphereDiffeo (n := 3) (ρ γ) x) := by
  have hp := orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree
  set σ := sphereDiffeo (n := 3) (ρ γ)
  have hcomp : orthogonalSphereProjection ρ hdet hfree ∘ σ = orthogonalSphereProjection ρ hdet hfree := by
    funext y
    refine (orthogonalSphereProjection_eq_iff ρ hdet hfree _ _).mpr ⟨γ, ?_⟩
    simp only [σ, sphereDiffeo_coe]
  let Lσ := ((σ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  let Lp := (hp.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  let Lp' := (hp.mfderivToContinuousLinearEquiv (by simp) (σ x)).toLinearEquiv
  have hlin : Lσ.trans Lp' = Lp := by
    apply LinearEquiv.ext
    intro v
    have h1 := mfderiv_comp (I' := 𝓡 3) x ((hp.mdifferentiable (by simp)) (σ x))
      ((σ.contMDiff x).mdifferentiableAt (by simp))
    rw [hcomp] at h1
    exact (congrArg (fun T : TangentSpace (𝓡 3) x →L[ℝ] _ => T v) h1).symm
  apply (Orientation.map (Fin 3) Lp').injective
  change Orientation.map (Fin 3) Lp' (Orientation.map (Fin 3) Lσ _) = _
  erw [DifferentialGeometry.VectorBundle.map_orientation_trans_between, hlin]
  refine (orthogonalSphereProjection_positive ρ hdet hfree x).trans
    (Eq.trans ?_ (orthogonalSphereProjection_positive ρ hdet hfree (σ x)).symm)
  exact congrArg _ (congrFun hcomp x).symm

omit [Finite Γ] in
private theorem pullback_congr_fun' {k : ℕ} {f g : S3 → S3} (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g) (h : f = g) (α : DifferentialForm (𝓡 3) S3 k) :
    DifferentialForm.pullback f hf α = DifferentialForm.pullback g hg α := by
  subst h
  rfl

/-- The `μ`-eigenspace of `B` on the round `S³` (outward orientation). -/
def sphereEvenEigenspace (μ : ℝ) :
    Submodule ℝ (DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) :=
  LinearMap.ker (evenSignatureOperator3 (roundMetric (E := E4) (n := 3))
    (sphereOrientation 3 (by decide)) - μ • LinearMap.id)

include hdet hfree in
theorem pullback_mem_sphereEvenEigenspace (γ : Γ) (μ : ℝ) {u}
    (hu : u ∈ sphereEvenEigenspace μ) :
    evenPullback (sphereDiffeo (n := 3) (ρ γ)).contMDiff u ∈ sphereEvenEigenspace μ := by
  simp only [sphereEvenEigenspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero] at hu ⊢
  have h := evenSignatureOperator3_pullback (roundMetric (E := E4) (n := 3))
    (roundMetric (E := E4) (n := 3)) (sphereOrientation 3 (by decide))
    (sphereOrientation 3 (by decide)) (sphereDiffeo (n := 3) (ρ γ)).contMDiff
    (sphereDiffeo (n := 3) (ρ γ)).isLocalDiffeomorph
    (sphereDiffeo_roundMetric_isometry (ρ γ)) (sphereDiffeo_rho_orientation ρ hdet hfree γ) u
  rw [evenPullback_apply, h, hu]
  rfl

include hdet hfree in
/-- The pullback by `ρ(γ)` on the `μ`-eigenspace of `B` on `S³`. -/
def sphereEigenPull (γ : Γ) (μ : ℝ) : sphereEvenEigenspace μ →ₗ[ℝ] sphereEvenEigenspace μ :=
  (evenPullback (sphereDiffeo (n := 3) (ρ γ)).contMDiff).restrict
    (fun _ hu => pullback_mem_sphereEvenEigenspace ρ hdet hfree γ μ hu)

omit [Finite Γ] in
private theorem sphereDiffeo_rho_comp (a b : Γ) :
    (sphereDiffeo (n := 3) (ρ b) : S3 → S3) ∘ sphereDiffeo (n := 3) (ρ a) =
      sphereDiffeo (n := 3) (ρ (b * a)) := by
  funext x
  apply Subtype.ext
  simp only [Function.comp_apply, sphereDiffeo_coe, map_mul, LinearIsometryEquiv.coe_mul]

omit [Finite Γ] in
private theorem sphereDiffeo_rho_one : (sphereDiffeo (n := 3) (ρ 1) : S3 → S3) = id := by
  funext x
  apply Subtype.ext
  simp only [sphereDiffeo_coe, map_one, LinearIsometryEquiv.coe_one, id]

include hdet hfree in
/-- The representation of `Γ` on the `μ`-eigenspace of `B` on `S³`, `γ ↦ (ρ(γ)⁻¹)^*`. -/
def sphereEigenRep (μ : ℝ) : Representation ℝ Γ (sphereEvenEigenspace μ) where
  toFun γ := sphereEigenPull ρ hdet hfree γ⁻¹ μ
  map_one' := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    change evenPullback _ u.1 = u.1
    rw [evenPullback_apply, inv_one,
      pullback_congr_fun' _ contMDiff_id (sphereDiffeo_rho_one ρ),
      pullback_congr_fun' _ contMDiff_id (sphereDiffeo_rho_one ρ),
      DifferentialForm.pullback_id, DifferentialForm.pullback_id]
  map_mul' a b := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    change evenPullback _ u.1 = evenPullback _ (evenPullback _ u.1)
    rw [evenPullback_apply, evenPullback_apply, evenPullback_apply, mul_inv_rev,
      ← DifferentialForm.pullback_comp, ← DifferentialForm.pullback_comp]
    exact Prod.ext
      (pullback_congr_fun' (sphereDiffeo (n := 3) (ρ (b⁻¹ * a⁻¹))).contMDiff
        ((sphereDiffeo (n := 3) (ρ b⁻¹)).contMDiff.comp (sphereDiffeo (n := 3) (ρ a⁻¹)).contMDiff)
        (sphereDiffeo_rho_comp ρ a⁻¹ b⁻¹).symm _)
      (pullback_congr_fun' (sphereDiffeo (n := 3) (ρ (b⁻¹ * a⁻¹))).contMDiff
        ((sphereDiffeo (n := 3) (ρ b⁻¹)).contMDiff.comp (sphereDiffeo (n := 3) (ρ a⁻¹)).contMDiff)
        (sphereDiffeo_rho_comp ρ a⁻¹ b⁻¹).symm _)

theorem sphereEigenRep_apply_val (μ : ℝ) (γ : Γ) (u : sphereEvenEigenspace μ) :
    (sphereEigenRep ρ hdet hfree μ γ u : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) =
      evenPullback (sphereDiffeo (n := 3) (ρ γ⁻¹)).contMDiff u.1 := rfl

theorem finiteDimensional_sphereEvenEigenspace (μ : ℝ) :
    FiniteDimensional ℝ (sphereEvenEigenspace μ) :=
  (finrank_eigen_eq_card (evenFormToL2 (roundMetric (E := E4) (n := 3)))
    (evenFormToL2_injective _) (evenSignatureOperator3 (roundMetric (E := E4) (n := 3))
      (sphereOrientation 3 (by decide)))
    (fun u v => by
      rw [inner_evenFormToL2, inner_evenFormToL2]
      exact evenSignatureOperator3_symmetric _ _ u v)
    (evenSigBasis _ _) (evenSigForm _ _) (evenSigEigenvalue _ _)
    (evenSigEigenvalue_spec _ _).1 (evenSigEigenvalue_spec _ _).2.1 μ
    (evenSigEigenvalue_fiber_finite _ _ μ)).1

/-- **The Γ-sum formula for the spectrum of a round space form.** The multiplicity of `μ` in the
canonical spectrum of `B` on `S³/Γ` is the average over `γ ∈ Γ` of the traces of the pullbacks
`ρ(γ)^*` on the `μ`-eigenspace of `B` on the round `S³`:
`mult_{S³/Γ}(μ) = (1/|Γ|) Σ_γ tr(ρ(γ)^* | E_μ(S³))`. -/
theorem card_evenSigEigenvalue_orthogonalSphereQuotient_eq_average [Fintype Γ] (μ : ℝ) :
    (Nat.card {i | evenSigEigenvalue (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation i = μ} : ℝ) =
      (Fintype.card Γ : ℝ)⁻¹ *
        ∑ γ, LinearMap.trace ℝ (sphereEvenEigenspace μ) (sphereEigenPull ρ hdet hfree γ μ) := by
  have := finiteDimensional_sphereEvenEigenspace μ
  have : Invertible (Nat.card Γ : ℝ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hchar := (sphereEigenRep ρ hdet hfree μ).card_inv_mul_sum_char_eq_finrank
  have hsum : ∑ g : Γ, (sphereEigenRep ρ hdet hfree μ).character g =
      ∑ γ, LinearMap.trace ℝ (sphereEvenEigenspace μ) (sphereEigenPull ρ hdet hfree γ μ) :=
    Fintype.sum_equiv (Equiv.inv Γ) _ _ (fun g => rfl)
  have hmap : Submodule.map (sphereEvenEigenspace μ).subtype
      (sphereEigenRep ρ hdet hfree μ).invariants =
      sphereEvenEigenspace μ ⊓ evenInvariant (fun γ => (sphereDiffeo (n := 3) (ρ γ) : S3 → S3))
        (fun γ => (sphereDiffeo (n := 3) (ρ γ)).contMDiff) := by
    ext u
    simp only [Submodule.mem_map, Submodule.mem_inf, mem_evenInvariant,
      Representation.mem_invariants, Submodule.subtype_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v.2, fun γ => ?_⟩
      have h := congrArg Subtype.val (hv γ⁻¹)
      rw [sphereEigenRep_apply_val] at h
      simp only [inv_inv] at h
      exact h
    · rintro ⟨hu, hinv⟩
      exact ⟨⟨u, hu⟩, fun γ => Subtype.ext (hinv γ⁻¹), rfl⟩
  rw [card_evenSigEigenvalue_orthogonalSphereQuotient ρ hdet hfree μ, ← Nat.card_eq_fintype_card,
    ← hsum, hchar]
  change ((finrank ℝ ↥(sphereEvenEigenspace μ ⊓ evenInvariant
    (fun γ => (sphereDiffeo (n := 3) (ρ γ) : S3 → S3))
    (fun γ => (sphereDiffeo (n := 3) (ρ γ)).contMDiff)) : ℕ) : ℝ) = _
  rw [← hmap]
  exact_mod_cast ((Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq).symm

end SphereQuotientSpectrum

end IndexTheory
