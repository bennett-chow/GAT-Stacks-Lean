/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.Helpers.PhysicalRemainder
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.H10Multiplier
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.CompletionLaws

/-! Actual smooth coefficient actions and their derivatives on the native physical completion. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.TensorMetric
open DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
private local instance nativeDomainComplete (h : SmoothRiemannianMetric I M) (Ω : Set M) :
    CompleteSpace (nativeDomainL2 h Ω 0 1) := by
  rw [nativeDomainL2_eq_closedCoreRange]
  infer_instance

variable (h : SmoothRiemannianMetric I M)
  (B : (x : M) → (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ))
  (hB : ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
    (fun x => TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
      (E := fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
        (TangentSpace I x →L[ℝ] ℝ)) x (B x)))

include hB in
omit [SigmaCompactSpace M] in
/-- Any actual smooth coefficient acts on smooth native covectors. -/
theorem smooth_coefficient_action (u : SmoothCcTensor h 0 1) :
    CovSmooth (fun x => B x (nativeCoreCovector h u x)) :=
  hB.clm_bundle_apply (F₁ := E →L[ℝ] ℝ) (F₂ := E →L[ℝ] ℝ)
    (E₁ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
    (E₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ) (smooth_nativeCoreCovector h u)

omit [T2Space M] [SigmaCompactSpace M] hB in
/-- A fiberwise linear coefficient cannot enlarge the original topological support. -/
theorem coefficient_action_support (u : SmoothCcTensor h 0 1) :
    covectorSupport (fun x => B x (nativeCoreCovector h u x)) ⊆
      covectorSupport (nativeCoreCovector h u) := by
  apply closure_mono
  intro x hx hz
  apply hx
  change B x (nativeCoreCovector h u x) = 0
  rw [hz, map_zero]

/-- The smooth coefficient acts on the actual compact core even without invertibility. -/
def coreCoefficient (u : SmoothCcTensor h 0 1) : SmoothCcTensor h 0 1 := by
  refine compactTensor h (fun x => B x (nativeCoreCovector h u x))
    (smooth_coefficient_action h B hB u) ?_
  have hu : IsCompact (covectorSupport (nativeCoreCovector h u)) := by
    rw [nativeCovector_support]
    exact u.hasCompactSupport
  exact hu.of_isClosed_subset isClosed_closure (coefficient_action_support h B u)

omit [SigmaCompactSpace M] in
/-- Evaluation of the constructed core element is the literal coefficient action. -/
theorem coreCoefficient_apply (u : SmoothCcTensor h 0 1) (x : M) :
    nativeCoreCovector h (coreCoefficient h B hB u) x = B x (nativeCoreCovector h u x) :=
  congrFun (nativeCore_compactTensor h _ _ _) x

omit [SigmaCompactSpace M] in
/-- The coefficient's core support is contained in the same original support. -/
theorem coreCoefficient_support (u : SmoothCcTensor h 0 1) :
    closure {x | (coreCoefficient h B hB u).toSection x ≠ 0} ⊆
      closure {x | u.toSection x ≠ 0} := by
  rw [← nativeCore_tsupport, ← nativeCore_tsupport, ← nativeCovector_support,
    ← nativeCovector_support]
  have he : nativeCoreCovector h (coreCoefficient h B hB u) =
      fun x => B x (nativeCoreCovector h u x) := funext (coreCoefficient_apply h B hB u)
  rw [he]
  exact coefficient_action_support h B u

/-- Linearity holds on the native core before taking the physical completion. -/
def coreCoefficientLinear : SmoothCcTensor h 0 1 →ₗ[ℝ] SmoothCcTensor h 0 1 where
  toFun := coreCoefficient h B hB
  map_add' u v := by
    apply nativeCoreCovector_injective h
    funext x
    rw [coreCoefficient_apply, nativeCoreCovector_add, map_add, nativeCoreCovector_add,
      coreCoefficient_apply, coreCoefficient_apply]
  map_smul' c u := by
    apply nativeCoreCovector_injective h
    funext x
    rw [coreCoefficient_apply, nativeCoreCovector_smul, map_smul, nativeCoreCovector_smul,
      coreCoefficient_apply]
    rfl

/-- The original interior core is preserved by the actual coefficient. -/
def interiorCoefficient (Ω : Set M) : interiorCore h Ω 0 1 →ₗ[ℝ] interiorCore h Ω 0 1 :=
  ((coreCoefficientLinear h B hB).comp (interiorCore h Ω 0 1).subtype).codRestrict _
    fun u => (coreCoefficient_support h B hB u.val).trans u.property

omit B hB in
/-- A pointwise physical bound controls the native L² norm of two compact tensors. -/
theorem nativeCore_norm_le (u v : SmoothCcTensor h 0 1) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, covNorm h x (nativeCoreCovector h v x) ≤
      C * covNorm h x (nativeCoreCovector h u x)) :
    ‖(v : TensorL2 0 1 h)‖ ≤ C * ‖(u : TensorL2 0 1 h)‖ := by
  have hp : ∀ x, covPair h x (nativeCoreCovector h v x) (nativeCoreCovector h v x) ≤
      C ^ 2 * covPair h x (nativeCoreCovector h u x) (nativeCoreCovector h u x) :=
    fun x => covPair_le_of_covNorm_le h x _ _ hC (hb x)
  have hi := integral_mono (nativeCore_covPair_integrable h v v)
    ((nativeCore_covPair_integrable h u u).const_mul (C ^ 2)) hp
  rw [integral_const_mul, ← nativeCore_norm_sq, ← nativeCore_norm_sq] at hi
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  simpa only [mul_pow] using hi

/-- A produced physical coefficient bound controls its native localized core action. -/
theorem interiorCoefficient_bound (Ω : Set M) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x ∈ closure Ω, ∀ α, covNorm h x (B x α) ≤ C * covNorm h x α)
    (u : interiorCore h Ω 0 1) :
    ‖nativeInteriorL2Map h Ω (interiorCoefficient h B hB Ω u)‖ ≤
      C * ‖nativeInteriorL2Map h Ω u‖ := by
  apply nativeCore_norm_le h u.val (coreCoefficient h B hB u.val) hC
  intro x
  rw [coreCoefficient_apply]
  by_cases hx : x ∈ closure Ω
  · exact hb x hx _
  · have hz : u.val.toSection x = 0 := by
      by_contra hn
      exact hx (subset_closure (u.property (subset_closure hn)))
    have hzero : nativeCoreCovector h u.val x = 0 := by
      change nativeCovector x (u.val.toSection x) = 0
      rw [hz]
      rfl
    rw [hzero, map_zero]
    simp [covNorm, covPair_eq_sharp, metricSharp]

/-- Native dense extension of a smooth physical coefficient, with no chosen replacement carrier. -/
def nativeCoefficient (Ω : Set M) : nativeDomainL2 h Ω 0 1 →L[ℝ] nativeDomainL2 h Ω 0 1 :=
  ((nativeInteriorL2Map h Ω).comp (interiorCoefficient h B hB Ω)).extendOfNorm
    (nativeInteriorL2Map h Ω)

/-- Compact geometry supplies the extension bound, and hence the exact native core action. -/
theorem nativeCoefficient_core (Ω : Set M) (hΩ : IsCompact (closure Ω))
    (u : interiorCore h Ω 0 1) :
    nativeCoefficient h B hB Ω (nativeInteriorL2Map h Ω u) =
      nativeInteriorL2Map h Ω (interiorCoefficient h B hB Ω u) := by
  obtain ⟨C, hC, hb⟩ := compact_physical_covector_bound h hΩ B hB.continuous.continuousOn
  exact LinearMap.extendOfNorm_eq (nativeInteriorL2Map_dense h Ω)
    ⟨C, interiorCoefficient_bound h B hB Ω hC hb⟩ u

/-- Every derived pointwise physical bound is inherited by the native operator norm. -/
theorem nativeCoefficient_norm (Ω : Set M) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x ∈ closure Ω, ∀ α, covNorm h x (B x α) ≤ C * covNorm h x α) :
    ‖nativeCoefficient h B hB Ω‖ ≤ C :=
  LinearMap.opNorm_extendOfNorm_le (nativeInteriorL2Map_dense h Ω) hC
    (interiorCoefficient_bound h B hB Ω hC hb)

omit B hB in
/-- Adding smooth coefficients adds their actual native extensions. -/
theorem nativeCoefficient_add (Ω : Set M) (hΩ : IsCompact (closure Ω))
    (F G : Cₛ^∞⟮I; (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ),
      (fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ))⟯) :
    nativeCoefficient h (F + G) (F + G).contMDiff Ω =
      nativeCoefficient h F F.contMDiff Ω + nativeCoefficient h G G.contMDiff Ω := by
  apply ContinuousLinearMap.ext
  intro w
  change nativeCoefficient h (F + G) (F + G).contMDiff Ω w =
    nativeCoefficient h F F.contMDiff Ω w + nativeCoefficient h G G.contMDiff Ω w
  refine (nativeInteriorL2Map_dense h Ω).induction_on w
    (isClosed_eq (ContinuousLinearMap.continuous _) (by fun_prop)) ?_
  intro u
  rw [nativeCoefficient_core h _ _ Ω hΩ, nativeCoefficient_core h _ _ Ω hΩ,
    nativeCoefficient_core h _ _ Ω hΩ, ← map_add]
  congr 1
  apply Subtype.ext
  apply nativeCoreCovector_injective h
  funext x
  change nativeCoreCovector h (coreCoefficient h (F + G) (F + G).contMDiff u.val) x =
    nativeCoreCovector h (coreCoefficient h F F.contMDiff u.val +
      coreCoefficient h G G.contMDiff u.val) x
  simp only [nativeCoreCovector_add, coreCoefficient_apply,
    Pi.add_apply, _root_.add_apply]

omit B hB in
/-- Real scaling of a smooth coefficient scales its actual native extension. -/
theorem nativeCoefficient_smul (Ω : Set M) (hΩ : IsCompact (closure Ω)) (c : ℝ)
    (F : Cₛ^∞⟮I; (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ),
      (fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ))⟯) :
    nativeCoefficient h (c • F) (c • F).contMDiff Ω =
      c • nativeCoefficient h F F.contMDiff Ω := by
  apply ContinuousLinearMap.ext
  intro w
  change nativeCoefficient h (c • F) (c • F).contMDiff Ω w =
    c • nativeCoefficient h F F.contMDiff Ω w
  refine (nativeInteriorL2Map_dense h Ω).induction_on w
    (isClosed_eq (nativeCoefficient h (c • F) (c • F).contMDiff Ω).continuous
      ((nativeCoefficient h F F.contMDiff Ω).continuous.const_smul c)) ?_
  intro u
  rw [nativeCoefficient_core h _ _ Ω hΩ, nativeCoefficient_core h _ _ Ω hΩ, ← map_smul]
  congr 1
  apply Subtype.ext
  apply nativeCoreCovector_injective h
  funext x
  change nativeCoreCovector h (coreCoefficient h (c • F) (c • F).contMDiff u.val) x =
    nativeCoreCovector h (c • coreCoefficient h F F.contMDiff u.val) x
  simp only [nativeCoreCovector_smul, coreCoefficient_apply,
    Pi.smul_apply, _root_.smul_apply]

omit B hB in
/-- The physical extension is linear in the genuine smooth bundle coefficient. -/
def coefficientL2Linear (Ω : Set M) (hΩ : IsCompact (closure Ω)) :
    Cₛ^∞⟮I; (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ),
      (fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ))⟯ →ₗ[ℝ]
      (nativeDomainL2 h Ω 0 1 →L[ℝ] nativeDomainL2 h Ω 0 1) where
  toFun F := nativeCoefficient h F F.contMDiff Ω
  map_add' := nativeCoefficient_add h Ω hΩ
  map_smul' := nativeCoefficient_smul h Ω hΩ

section TimeDerivative
omit B hB

private local instance dualNorm (x : M) : NormedAddCommGroup (TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedAddCommGroup (E →L[ℝ] ℝ))
private local instance dualSpace (x : M) : NormedSpace ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedSpace ℝ (E →L[ℝ] ℝ))
private local instance homNorm (x : M) :
    NormedAddCommGroup ((TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)) :=
  inferInstanceAs (NormedAddCommGroup ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)))
private local instance homSpace (x : M) :
    NormedSpace ℝ ((TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)) :=
  inferInstanceAs (NormedSpace ℝ ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)))

variable
    (F : ℝ → Cₛ^∞⟮I; (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ),
      (fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ))⟯)
    {J : Set ℝ} (hJ : IsOpen J)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun p : ℝ × M => TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
        (E := fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
          (TangentSpace I x →L[ℝ] ℝ)) p.2 (F p.1 p.2)) (J ×ˢ (univ : Set M)))

omit [T2Space M] [SigmaCompactSpace M] in
/-- The true time derivative is itself a smooth section of the original cotangent endomorphisms. -/
def coefficientDerivativeSection {t : ℝ} (ht : t ∈ J) :
    Cₛ^∞⟮I; (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ),
      (fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ))⟯ where
  toFun x := deriv (fun r => F r x) t
  contMDiff_toFun := by
    intro x
    have hd := cotangent_hom_time_deriv_smoothAt (fun r x => F r x)
      (hF.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds
        (show (t, x) ∈ J ×ˢ (univ : Set M) from ⟨ht, mem_univ x⟩)))
    exact hd.comp x (contMDiffAt_const.prodMk contMDiffAt_id)

/-- Compact geometry upgrades the actual fiber derivative to an operator-norm derivative. -/
theorem coefficientL2_hasDerivAt (Ω : Set M) (hΩ : IsCompact (closure Ω))
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun r => coefficientL2Linear h Ω hΩ (F r))
      (coefficientL2Linear h Ω hΩ (coefficientDerivativeSection F hJ hF ht)) t := by
  apply HasDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := cotangent_hom_first_remainder h (fun r x => F r x)
    hΩ ht hJ hF hε
  filter_upwards [Metric.ball_mem_nhds t hδ] with q hq
  have hqt : |q - t| < δ := by simpa only [Metric.mem_ball, Real.dist_eq] using hq
  let R := F q - F t - (q - t) • coefficientDerivativeSection F hJ hF ht
  have hR : ‖nativeCoefficient h R R.contMDiff Ω‖ ≤ ε * |q - t| := by
    apply nativeCoefficient_norm h R R.contMDiff Ω (mul_nonneg hε.le (abs_nonneg _))
    intro x hx α
    exact hb q hqt x hx α
  change ‖coefficientL2Linear h Ω hΩ R‖ ≤ ε * |q - t| at hR
  simpa only [R, map_sub, map_smul, Real.norm_eq_abs] using hR

end TimeDerivative

end Pro.MovingMass
