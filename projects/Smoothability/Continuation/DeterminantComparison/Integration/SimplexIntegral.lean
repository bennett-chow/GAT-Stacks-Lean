import Continuation.DeterminantComparison.Integration.SimplexPullback
import Continuation.DeterminantComparison.Integration.SimplexFubini
import Continuation.DeterminantComparison.Integration.SimplexStokes
import Continuation.DeterminantComparison.Topology.DeRhamToSmooth
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Integration over smooth singular simplices and Stokes' theorem

A smooth singular simplex `σ : SmoothSimplex I M k` (a map `Δ^k → M` that extends smoothly to
an open neighbourhood of `Δ^k`, in the sense of Lee) is integrated against a `k`-form `α` on `M`
by pulling `α` back along a chosen smooth extension: `integralSimplex α σ`. The integral does
not depend on the extension (`integralStd_pullbackModel_eq_integralSimplex`): two extensions
agree on the interior of `Δ^k`, and the frontier of the convex set `Δ^k` is Lebesgue-null.

Stokes' theorem holds, `∫_σ dα = ∑ᵢ (-1)^i ∫_{σ.face i} α`; consequently integration is a
cochain map `deRhamCochainMap` from forms to smooth singular cochains and induces the de Rham
homomorphism `deRhamHom k : H^k_dR(M) →ₗ[ℝ] H^k_smooth(M; ℝ)`.

The local (`ContMDiffOn` on an open set) versions of the pullback lemmas of
`IndexTheory.DeRham.SimplexPullback` are proved by reducing to the global ones: near a point of
an open set `W ⊆ ℝ^m` the identity agrees with a smooth map `ℝ^m → W`.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm Filter
open scoped Manifold ContDiff Topology
open MeasureTheory Set

namespace IndexTheory.DeRham

/-! ### Localization -/

/-- Near any point of an open set `W ⊆ ℝ^m`, the identity agrees with a smooth map of `ℝ^m`
into `W`. -/
theorem exists_contDiff_mem_eventuallyEq_id {m : ℕ} {W : Set (Fin m → ℝ)} (hW : IsOpen W)
    {x : Fin m → ℝ} (hx : x ∈ W) :
    ∃ φ : (Fin m → ℝ) → (Fin m → ℝ), ContDiff ℝ ∞ φ ∧ (∀ y, φ y ∈ W) ∧ φ =ᶠ[𝓝 x] id := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW x hx
  let b : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hb0 : ∀ t : ℝ, ε / 2 ≤ |t| → b t = 0 := fun t ht =>
    b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact ht)
  have hb1 : ∀ t : ℝ, |t| ≤ ε / 4 → b t = 1 := fun t ht =>
    b.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact ht)
  have hbound : ∀ t : ℝ, |t * b t| ≤ ε / 2 := fun t => by
    rcases le_or_gt (ε / 2) |t| with h | h
    · rw [hb0 t h, mul_zero, abs_zero]
      positivity
    · rw [abs_mul, abs_of_nonneg b.nonneg]
      calc |t| * b t ≤ |t| * 1 := mul_le_mul_of_nonneg_left b.le_one (abs_nonneg t)
        _ ≤ ε / 2 := by linarith
  refine ⟨fun y i => x i + (y i - x i) * b (y i - x i), ?_, fun y => hball ?_, ?_⟩
  · refine contDiff_pi.2 fun i => ?_
    have h1 : ContDiff ℝ ∞ (fun y : Fin m → ℝ => y i - x i) :=
      (contDiff_apply ℝ (fun _ : Fin m => ℝ) i).sub contDiff_const
    exact contDiff_const.add (h1.mul (b.contDiff.comp h1))
  · rw [Metric.mem_ball]
    have hle : dist (fun i => x i + (y i - x i) * b (y i - x i)) x ≤ ε / 2 :=
      (dist_pi_le_iff (by positivity)).2 fun i => by
        rw [Real.dist_eq, add_sub_cancel_left]
        exact hbound _
    linarith
  · filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < ε / 4)] with y hy
    funext i
    have hyi : |y i - x i| ≤ ε / 4 := by
      have h := (dist_le_pi_dist y x i).trans (Metric.mem_ball.mp hy).le
      rwa [Real.dist_eq] at h
    rw [hb1 _ hyi, mul_one, add_sub_cancel]
    rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {m m' k : ℕ}

omit [IsManifold I ∞ M] in
/-- Near any point of an open set `W ⊆ ℝ^m`, a map smooth on `W` agrees with a globally
smooth map. -/
theorem exists_contMDiff_eventuallyEq {σ : (Fin m → ℝ) → M} {W : Set (Fin m → ℝ)}
    (hW : IsOpen W) (hσ : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) I ∞ σ W) {x : Fin m → ℝ} (hx : x ∈ W) :
    ∃ σ₀ : (Fin m → ℝ) → M, ContMDiff 𝓘(ℝ, Fin m → ℝ) I ∞ σ₀ ∧ σ₀ =ᶠ[𝓝 x] σ := by
  obtain ⟨φ, hφ, hφW, hφx⟩ := exists_contDiff_mem_eventuallyEq_id hW hx
  refine ⟨σ ∘ φ, hσ.comp_contMDiff hφ.contMDiff hφW, ?_⟩
  filter_upwards [hφx] with y hy
  exact congrArg σ hy

/-! ### Local versions of the pullback lemmas -/

/-- The pullback of a form along `σ` near `x` only depends on `σ` near `x`. -/
theorem pullbackModel_eventuallyEq (α : DifferentialForm I M k) {σ₁ σ₂ : (Fin m → ℝ) → M}
    {x : Fin m → ℝ} (h : σ₁ =ᶠ[𝓝 x] σ₂) : pullbackModel α σ₁ =ᶠ[𝓝 x] pullbackModel α σ₂ := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  have h1 : σ₁ y = σ₂ y := hy.eq_of_nhds
  change (α (σ₁ y)).compContinuousLinearMap (mfderiv 𝓘(ℝ, Fin m → ℝ) I σ₁ y) =
    (α (σ₂ y)).compContinuousLinearMap (mfderiv 𝓘(ℝ, Fin m → ℝ) I σ₂ y)
  rw [hy.mfderiv_eq]
  ext v
  change α (σ₁ y) (fun i => mfderiv 𝓘(ℝ, Fin m → ℝ) I σ₂ y (v i)) =
    α (σ₂ y) (fun i => mfderiv 𝓘(ℝ, Fin m → ℝ) I σ₂ y (v i))
  rw [h1]

theorem pullbackModel_comp_of_mdifferentiableAt (α : DifferentialForm I M k)
    {σ : (Fin m → ℝ) → M} {τ : (Fin m' → ℝ) → (Fin m → ℝ)} {y : Fin m' → ℝ}
    (hσ : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ) I σ (τ y)) (hτ : DifferentiableAt ℝ τ y) :
    pullbackModel α (σ ∘ τ) y =
      (pullbackModel α σ (τ y)).compContinuousLinearMap (fderiv ℝ τ y) := by
  have hτ' : MDifferentiableAt 𝓘(ℝ, Fin m' → ℝ) 𝓘(ℝ, Fin m → ℝ) τ y :=
    mdifferentiableAt_iff_differentiableAt.mpr hτ
  have hd := mfderiv_comp y hσ hτ'
  rw [mfderiv_eq_fderiv] at hd
  change (α (σ (τ y))).compContinuousLinearMap (mfderiv 𝓘(ℝ, Fin m' → ℝ) I (σ ∘ τ) y) = _
  rw [hd]
  ext v
  rfl

theorem contDiffOn_pullbackModel (α : DifferentialForm I M k) {σ : (Fin m → ℝ) → M}
    {W : Set (Fin m → ℝ)} (hW : IsOpen W) (hσ : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) I ∞ σ W) :
    ContDiffOn ℝ ∞ (pullbackModel α σ) W := by
  intro x hx
  obtain ⟨σ₀, hσ₀, heq⟩ := exists_contMDiff_eventuallyEq hW hσ hx
  exact ((contDiff_pullbackModel α hσ₀).contDiffAt.congr_of_eventuallyEq
    (pullbackModel_eventuallyEq α heq).symm).contDiffWithinAt

theorem extDeriv_pullbackModel_of_contMDiffOn [BoundarylessManifold I M]
    (α : DifferentialForm I M k) {σ : (Fin m → ℝ) → M} {W : Set (Fin m → ℝ)} (hW : IsOpen W)
    (hσ : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) I ∞ σ W) {x : Fin m → ℝ} (hx : x ∈ W) :
    extDeriv (pullbackModel α σ) x = pullbackModel (exteriorDerivative α) σ x := by
  obtain ⟨σ₀, hσ₀, heq⟩ := exists_contMDiff_eventuallyEq hW hσ hx
  rw [(pullbackModel_eventuallyEq α heq).symm.extDeriv_eq, extDeriv_pullbackModel α hσ₀]
  exact (pullbackModel_eventuallyEq (exteriorDerivative α) heq).self_of_nhds

theorem facePullback_pullbackModel_apply (α : DifferentialForm I M k)
    {σ : (Fin (k + 1) → ℝ) → M} {W : Set (Fin (k + 1) → ℝ)} (hW : IsOpen W)
    (hσ : ContMDiffOn 𝓘(ℝ, Fin (k + 1) → ℝ) I ∞ σ W) (i : Fin (k + 2)) {y : Fin k → ℝ}
    (hy : faceMap i y ∈ W) :
    facePullback i (pullbackModel α σ) y = pullbackModel α (σ ∘ faceMap i) y :=
  (pullbackModel_comp_of_mdifferentiableAt α
    ((hσ.contMDiffAt (hW.mem_nhds hy)).mdifferentiableAt (by simp))
    ((contDiff_faceMap (n := 1) i).differentiable one_ne_zero y)).symm

/-! ### Integrals over the standard simplex -/

theorem convex_stdSimplexAff (k : ℕ) : Convex ℝ (stdSimplexAff k) := by
  intro x hx y hy a b ha hb hab
  change (∀ i, 0 ≤ (a • x + b • y) i) ∧ ∑ i, (a • x + b • y) i ≤ 1
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc a * ∑ i, x i + b * ∑ i, y i ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 1 := by rw [mul_one, mul_one, hab]

theorem integralStd_congr {η₁ η₂ : (Fin k → ℝ) → (Fin k → ℝ) [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ x ∈ stdSimplexAff k, η₁ x = η₂ x) : integralStd η₁ = integralStd η₂ :=
  setIntegral_congr_fun (measurableSet_stdSimplexAff k) fun x hx => by rw [h x hx]

/-- The integral over the standard simplex only depends on the integrand on the interior. -/
theorem integralStd_congr_interior {η₁ η₂ : (Fin k → ℝ) → (Fin k → ℝ) [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ x ∈ interior (stdSimplexAff k), η₁ x = η₂ x) : integralStd η₁ = integralStd η₂ := by
  have hae : interior (stdSimplexAff k) =ᵐ[volume] stdSimplexAff k :=
    interior_ae_eq_of_null_frontier ((convex_stdSimplexAff k).addHaar_frontier volume)
  unfold integralStd
  rw [← setIntegral_congr_set hae, ← setIntegral_congr_set hae]
  exact setIntegral_congr_fun measurableSet_interior fun x hx => by rw [h x hx]

/-- A model `k`-form continuous on the standard simplex, evaluated on the standard basis, is
integrable on the standard simplex. -/
theorem integrableOn_stdSimplexAff_of_continuousOn
    {η : (Fin k → ℝ) → (Fin k → ℝ) [⋀^Fin k]→L[ℝ] ℝ} (hη : ContinuousOn η (stdSimplexAff k)) :
    IntegrableOn (fun x => η x (stdBasis k)) (stdSimplexAff k) :=
  ((continuous_eval_const (stdBasis k)).comp_continuousOn hη).integrableOn_compact
    (isCompact_stdSimplexAff k)

theorem integrableOn_stdSimplexAff_of_continuous
    {η : (Fin k → ℝ) → (Fin k → ℝ) [⋀^Fin k]→L[ℝ] ℝ} (hη : Continuous η) :
    IntegrableOn (fun x => η x (stdBasis k)) (stdSimplexAff k) :=
  integrableOn_stdSimplexAff_of_continuousOn hη.continuousOn

theorem integralStd_add_of_continuousOn {η₁ η₂ : (Fin k → ℝ) → (Fin k → ℝ) [⋀^Fin k]→L[ℝ] ℝ}
    (h₁ : ContinuousOn η₁ (stdSimplexAff k)) (h₂ : ContinuousOn η₂ (stdSimplexAff k)) :
    integralStd (η₁ + η₂) = integralStd η₁ + integralStd η₂ := by
  unfold integralStd
  rw [← integral_add (integrableOn_stdSimplexAff_of_continuousOn h₁)
    (integrableOn_stdSimplexAff_of_continuousOn h₂)]
  rfl

theorem integralStd_add {η₁ η₂ : (Fin k → ℝ) → (Fin k → ℝ) [⋀^Fin k]→L[ℝ] ℝ}
    (h₁ : Continuous η₁) (h₂ : Continuous η₂) :
    integralStd (η₁ + η₂) = integralStd η₁ + integralStd η₂ :=
  integralStd_add_of_continuousOn h₁.continuousOn h₂.continuousOn

theorem integralStd_smul (c : ℝ) (η : (Fin k → ℝ) → (Fin k → ℝ) [⋀^Fin k]→L[ℝ] ℝ) :
    integralStd (c • η) = c * integralStd η := by
  unfold integralStd
  rw [← integral_const_mul]
  rfl

/-! ### Integration over smooth singular simplices -/

/-- The integral of a `k`-form over a smooth singular `k`-simplex, computed with the chosen
smooth extension of the simplex (it does not depend on the extension, see
`integralStd_pullbackModel_eq_integralSimplex`). -/
def integralSimplex (α : DifferentialForm I M k) (σ : SmoothSimplex I M k) : ℝ :=
  integralStd (pullbackModel α σ.extension)

/-- The integral over a smooth simplex can be computed with any map `σ' : ℝ^k → M` agreeing
with the simplex on `Δ^k`. -/
theorem integralStd_pullbackModel_eq_integralSimplex (α : DifferentialForm I M k)
    (σ : SmoothSimplex I M k) {σ' : (Fin k → ℝ) → M} (h : ∀ x : stdSimplexAff k, σ' x = σ.1 x) :
    integralStd (pullbackModel α σ') = integralSimplex α σ := by
  refine integralStd_congr_interior fun x hx => ?_
  have hev : σ' =ᶠ[𝓝 x] σ.extension := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact (h ⟨y, interior_subset hy⟩).trans (σ.extension_apply ⟨y, interior_subset hy⟩).symm
  exact (pullbackModel_eventuallyEq α hev).self_of_nhds

theorem integralSimplex_ofContMDiffOn (α : DifferentialForm I M k) (σ : (Fin k → ℝ) → M)
    {W : Set (Fin k → ℝ)} (hW : IsOpen W) (hΔ : stdSimplexAff k ⊆ W)
    (hσ : ContMDiffOn 𝓘(ℝ, Fin k → ℝ) I ∞ σ W) :
    integralSimplex α (SmoothSimplex.ofContMDiffOn σ hW hΔ hσ) = integralStd (pullbackModel α σ) :=
  (integralStd_pullbackModel_eq_integralSimplex α _ fun _ => rfl).symm

theorem integralSimplex_ofContMDiff (α : DifferentialForm I M k) (σ : (Fin k → ℝ) → M)
    (hσ : ContMDiff 𝓘(ℝ, Fin k → ℝ) I ∞ σ) :
    integralSimplex α (SmoothSimplex.ofContMDiff σ hσ) = integralStd (pullbackModel α σ) :=
  (integralStd_pullbackModel_eq_integralSimplex α _ fun _ => rfl).symm

theorem continuousOn_pullbackModel_extension (α : DifferentialForm I M k)
    (σ : SmoothSimplex I M k) : ContinuousOn (pullbackModel α σ.extension) (stdSimplexAff k) :=
  ((contDiffOn_pullbackModel α σ.isOpen_extensionDomain σ.contMDiffOn_extension).continuousOn).mono
    σ.stdSimplexAff_subset_extensionDomain

theorem integralSimplex_add (α β : DifferentialForm I M k) (σ : SmoothSimplex I M k) :
    integralSimplex (α + β) σ = integralSimplex α σ + integralSimplex β σ := by
  unfold integralSimplex
  rw [pullbackModel_add]
  exact integralStd_add_of_continuousOn (continuousOn_pullbackModel_extension α σ)
    (continuousOn_pullbackModel_extension β σ)

theorem integralSimplex_smul (c : ℝ) (α : DifferentialForm I M k) (σ : SmoothSimplex I M k) :
    integralSimplex (c • α) σ = c * integralSimplex α σ := by
  unfold integralSimplex
  rw [pullbackModel_smul]
  exact integralStd_smul c _

/-- Stokes' theorem for a smooth singular simplex: `∫_σ dα = ∑ᵢ (-1)^i ∫_{σ.face i} α`. -/
theorem integralSimplex_exteriorDerivative [BoundarylessManifold I M] (α : DifferentialForm I M k)
    (σ : SmoothSimplex I M (k + 1)) :
    integralSimplex (exteriorDerivative α) σ =
      ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * integralSimplex α (σ.face i) := by
  have hW := σ.isOpen_extensionDomain
  have hΔ := σ.stdSimplexAff_subset_extensionDomain
  have hσ := σ.contMDiffOn_extension
  have h1 : integralSimplex (exteriorDerivative α) σ =
      integralStd (extDeriv (pullbackModel α σ.extension)) :=
    integralStd_congr fun x hx => (extDeriv_pullbackModel_of_contMDiffOn α hW hσ (hΔ hx)).symm
  rw [h1, integralStd_extDeriv hW hΔ _ ((contDiffOn_pullbackModel α hW hσ).of_le (by simp))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf : integralStd (pullbackModel α (σ.extension ∘ faceMap i)) =
      integralSimplex α (σ.face i) :=
    integralStd_pullbackModel_eq_integralSimplex α (σ.face i) fun x =>
      σ.extension_apply ⟨faceMap i x.1, faceMap_mem_stdSimplexAff i x.2⟩
  rw [← hf]
  congr 1
  exact integralStd_congr fun y hy =>
    facePullback_pullbackModel_apply α hW hσ i (hΔ (faceMap_mem_stdSimplexAff i hy))

/-! ### The de Rham cochain map and the de Rham homomorphism -/

/-- The de Rham cochain map: a `k`-form goes to the smooth singular cochain
`σ ↦ ∫_σ α`. -/
def deRhamCochainMap (k : ℕ) : DifferentialForm I M k →ₗ[ℝ] SmoothCochain I M k where
  toFun α σ := integralSimplex α σ
  map_add' α β := funext fun σ => integralSimplex_add α β σ
  map_smul' c α := funext fun σ => integralSimplex_smul c α σ

theorem deRhamCochainMap_apply (k : ℕ) (α : DifferentialForm I M k) (σ : SmoothSimplex I M k) :
    deRhamCochainMap k α σ = integralSimplex α σ :=
  rfl

/-- The de Rham cochain map commutes with the differentials (Stokes' theorem). -/
theorem deRhamCochainMap_exteriorDerivative [BoundarylessManifold I M] (k : ℕ)
    (α : DifferentialForm I M k) :
    deRhamCochainMap (k + 1) (exteriorDerivative α) =
      smoothCoboundary k (deRhamCochainMap k α) := by
  funext σ
  rw [smoothCoboundary_apply, deRhamCochainMap_apply, integralSimplex_exteriorDerivative α σ]
  rfl

/-- The de Rham homomorphism from de Rham cohomology to smooth singular real cohomology,
induced by integration over smooth singular simplices. -/
def deRhamHom [BoundarylessManifold I M] (k : ℕ) :
    deRhamCohomology (IM := I) (M := M) k →ₗ[ℝ] smoothSingularCohomology I M k :=
  deRhamToSmoothCohomology deRhamCochainMap deRhamCochainMap_exteriorDerivative k

/-- The de Rham homomorphism sends the class of a closed form `η` to the class of the
cocycle `σ ↦ ∫_σ η`. -/
theorem deRhamHom_mk [BoundarylessManifold I M] (k : ℕ) (η : DifferentialForm I M k)
    (hη : exteriorDerivative η = 0) :
    deRhamHom k (closedFormToDeRham k ⟨η, LinearMap.mem_ker.2 hη⟩) =
      smoothCocycleClass k ⟨deRhamCochainMap k η, by
        rw [LinearMap.mem_ker, ← deRhamCochainMap_exteriorDerivative, hη, map_zero]⟩ :=
  deRhamToSmoothCohomology_mk deRhamCochainMap deRhamCochainMap_exteriorDerivative k η hη

end IndexTheory.DeRham
