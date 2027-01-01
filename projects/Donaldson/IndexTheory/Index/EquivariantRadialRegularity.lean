import IndexTheory.Index.EquivariantImplicitGraph
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linter

/-! Differential regularity of the actual kernel-radius function along a genuine
local IFT parametrization. The radius is the kernel-projection norm, not the
ambient norm. No global boundary, manifold quotient, or SW specialization is asserted. -/
noncomputable section
namespace IndexTheory.Index.EquivariantRadialRegularity
open Set Filter Topology Metric
open SplitSubmersionLevelSet EquivariantImplicitGraph
open scoped ContDiff
variable {E F K H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Squared radius of a fixed bounded kernel-coordinate projection. -/
def radiusSq (P : E →L[ℝ] K) (x : E) : ℝ := ‖P x‖ ^ 2

theorem contDiff_radiusSq (e : K ≃ₗᵢ[ℝ] H) (P : E →L[ℝ] K) :
    ContDiff ℝ ∞ (radiusSq P) := by
  have he : radiusSq P = fun x => ‖e (P x)‖ ^ 2 := by
    funext x
    rw [e.norm_map]
    rfl
  rw [he]
  exact (e.toContinuousLinearEquiv.contDiff.comp P.contDiff).norm_sq ℝ

/-- Differentiating the actual local identities gives both tangent equations. -/
theorem parametrization_tangent_identities {f : E → F} {φ : K → E}
    (P : E →L[ℝ] K) {s : Set K} (hs : IsOpen s) {v : K} (hv : v ∈ s)
    (hφ : DifferentiableAt ℝ φ v) (hf : DifferentiableAt ℝ f (φ v))
    (hlevel : ∀ w ∈ s, f (φ w) = 0) (hproj : ∀ w ∈ s, P (φ w) = w) :
    (fderiv ℝ f (φ v)).comp (fderiv ℝ φ v) = 0 ∧
    P.comp (fderiv ℝ φ v) = ContinuousLinearMap.id ℝ K := by
  have hl : (fun w => f (φ w)) =ᶠ[𝓝 v] fun _ => (0 : F) :=
    Filter.Eventually.mono (hs.mem_nhds hv) (fun w hw => hlevel w hw)
  have hp : (fun w => P (φ w)) =ᶠ[𝓝 v] fun w => w :=
    Filter.Eventually.mono (hs.mem_nhds hv) (fun w hw => hproj w hw)
  constructor
  · exact (hf.hasFDerivAt.comp v hφ.hasFDerivAt).unique
      ((hasFDerivAt_const (0 : F) v).congr_of_eventuallyEq hl)
  · exact (P.hasFDerivAt.comp v hφ.hasFDerivAt).unique
      ((hasFDerivAt_id v).congr_of_eventuallyEq hp)

/-- The radial tangent has exactly the expected positive derivative. -/
theorem radiusSq_derivative_on_radial_tangent (e : K ≃ₗᵢ[ℝ] H) (P : E →L[ℝ] K)
    {φ : K → E} {v : K} (hproj : P (φ v) = v)
    (hderiv : P.comp (fderiv ℝ φ v) = ContinuousLinearMap.id ℝ K) :
    fderiv ℝ (radiusSq P) (φ v) (fderiv ℝ φ v v) = 2 * ‖v‖ ^ 2 := by
  let Q := e.toContinuousLinearEquiv.toContinuousLinearMap.comp P
  have he : radiusSq P = (fun x => ‖Q x‖ ^ 2) := by
    funext x
    exact (congrArg (fun t : ℝ => t ^ 2) (e.norm_map (P x))).symm
  rw [he, (Q.hasFDerivAt (x := φ v)).norm_sq.fderiv, two_smul]
  have hp := congrArg (fun L : K →L[ℝ] K => L v) hderiv
  change P (fderiv ℝ φ v v) = v at hp
  change inner ℝ (e (P (φ v))) (e (P (fderiv ℝ φ v v))) +
    inner ℝ (e (P (φ v))) (e (P (fderiv ℝ φ v v))) = _
  rw [hproj, hp, real_inner_self_eq_norm_sq, e.norm_map, two_mul]


/-- The actual derivative of the parametrization lands in the actual equation kernel. -/
def tangentMap {f : E → F} {φ : K → E} {v : K}
    (hker : (fderiv ℝ f (φ v)).comp (fderiv ℝ φ v) = 0) :
    K →L[ℝ] (fderiv ℝ f (φ v)).ker :=
  (fderiv ℝ φ v).codRestrict _ (by
    intro w
    exact congrArg (fun L : K →L[ℝ] F => L w) hker)

@[simp] theorem tangentMap_coe {f : E → F} {φ : K → E} {v : K}
    (hker : (fderiv ℝ f (φ v)).comp (fderiv ℝ φ v) = 0) (w : K) :
    (tangentMap hker w : E) = fderiv ℝ φ v w := rfl

/-- A concrete bounded right inverse of the radius derivative restricted to the
actual equation kernel. Its image is the radial parametrized tangent line. -/
theorem exists_radius_rightInverse (e : K ≃ₗᵢ[ℝ] H) (P : E →L[ℝ] K) {f : E → F} {φ : K → E} {v : K}
    (hv : v ≠ 0) (hproj : P (φ v) = v)
    (hderiv : P.comp (fderiv ℝ φ v) = ContinuousLinearMap.id ℝ K)
    (hker : (fderiv ℝ f (φ v)).comp (fderiv ℝ φ v) = 0) :
    ∃ B : ℝ →L[ℝ] (fderiv ℝ f (φ v)).ker,
      ((fderiv ℝ (radiusSq P) (φ v)).comp (fderiv ℝ f (φ v)).ker.subtypeL).comp B =
        ContinuousLinearMap.id ℝ ℝ ∧
      (∀ t : ℝ, (B t : E) = (t / (2 * ‖v‖ ^ 2)) • fderiv ℝ φ v v) := by
  let B : ℝ →L[ℝ] (fderiv ℝ f (φ v)).ker :=
    ((2 * ‖v‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ).smulRight (tangentMap hker v)
  have hr := radiusSq_derivative_on_radial_tangent e P hproj hderiv
  have hn : 2 * ‖v‖ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))
  refine ⟨B,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro t
    change fderiv ℝ (radiusSq P) (φ v) (((2 * ‖v‖ ^ 2)⁻¹ * t) • fderiv ℝ φ v v) = t
    rw [map_smul, hr, smul_eq_mul]
    field_simp
  · intro t
    change ((2 * ‖v‖ ^ 2)⁻¹ * t) • fderiv ℝ φ v v = _
    rw [div_eq_mul_inv, mul_comm]

/-- The ordinary equivariant IFT produces the parametrization and all radial
regularity identities. A genuine isometry identifies the existing kernel norm with an inner-product norm. Shrinking
the parameter ball also keeps its image in the original smooth equation domain. -/
theorem exists_regular_equivariant_parametrization [CompleteSpace E]
    {f : E → F} (e : (fderiv ℝ f 0).ker ≃ₗᵢ[ℝ] H)
    {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (h0 : (0 : E) ∈ s) (hf0 : f 0 = 0)
    (R : F →L[ℝ] E)
    (hR : (fderiv ℝ f 0).comp R = ContinuousLinearMap.id ℝ F)
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ z x, f (U z x) = V z (f x))
    (hReq : ∀ z y, R (V z y) = U z (R y)) :
    let D := fderiv ℝ f 0
    let P := kernelProjection D R hR
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ φ : D.ker → E,
      ContDiffOn ℝ ∞ φ (ball 0 ε) ∧ φ 0 = 0 ∧ fderiv ℝ φ 0 = D.ker.subtypeL ∧
      (∀ v ∈ ball 0 ε, φ v ∈ s ∧ φ v ∈ ball 0 δ ∧ f (φ v) = 0 ∧ P (φ v) = v) ∧
      (∀ x ∈ ball 0 δ, f x = 0 → φ (P x) = x) ∧
      (∀ z (v : D.ker), v ∈ ball 0 ε → φ (P (U z v)) = U z (φ v)) ∧
      (∀ v ∈ ball 0 ε,
        (fderiv ℝ f (φ v)).comp (fderiv ℝ φ v) = 0 ∧
        P.comp (fderiv ℝ φ v) = ContinuousLinearMap.id ℝ D.ker ∧
        fderiv ℝ (radiusSq P) (φ v) (fderiv ℝ φ v v) = 2 * ‖v‖ ^ 2 ∧
        (v ≠ 0 → ∃ B : ℝ →L[ℝ] (fderiv ℝ f (φ v)).ker,
          ((fderiv ℝ (radiusSq P) (φ v)).comp (fderiv ℝ f (φ v)).ker.subtypeL).comp B =
            ContinuousLinearMap.id ℝ ℝ ∧
          ∀ t : ℝ, (B t : E) = (t / (2 * ‖v‖ ^ 2)) • fderiv ℝ φ v v)) := by
  let D := fderiv ℝ f 0
  let P := kernelProjection D R hR
  obtain ⟨ε,hε,δ,hδ,φ,hsm,hφ0,hdφ,hval,hrec,hequiv⟩ :=
    exists_equivariant_parametrization hs hf h0 hf0 R hR U V heq hReq
  have hcont : ContinuousAt φ 0 :=
    (hsm.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hε))).continuousAt
  have hpre : φ ⁻¹' s ∈ 𝓝 (0 : D.ker) := by
    apply hcont.preimage_mem_nhds
    rw [hφ0]
    exact hs.mem_nhds h0
  obtain ⟨η,hη,hηsub⟩ := Metric.mem_nhds_iff.mp hpre
  have hsmall {v : D.ker} (hv : v ∈ ball 0 (min ε η)) : v ∈ ball 0 ε :=
    ball_subset_ball (min_le_left _ _) hv
  have himage {v : D.ker} (hv : v ∈ ball 0 (min ε η)) : φ v ∈ s :=
    hηsub (ball_subset_ball (min_le_right _ _) hv)
  refine ⟨min ε η,lt_min hε hη,δ,hδ,φ,hsm.mono (fun _ hv => hsmall hv),hφ0,hdφ,
    (fun v hv => ⟨himage hv,hval v (hsmall hv)⟩),hrec,
    (fun z v hv => hequiv z v (hsmall hv)),?_⟩
  intro v hv
  have hφd : DifferentiableAt ℝ φ v :=
    (hsm.contDiffAt (isOpen_ball.mem_nhds (hsmall hv))).differentiableAt (by simp)
  have hfd : DifferentiableAt ℝ f (φ v) :=
    (hf.contDiffAt (hs.mem_nhds (himage hv))).differentiableAt (by simp)
  have htan := parametrization_tangent_identities P isOpen_ball (hsmall hv) hφd hfd
    (fun w hw => (hval w hw).2.1) (fun w hw => (hval w hw).2.2)
  exact ⟨htan.1,htan.2,
    radiusSq_derivative_on_radial_tangent e P (hval v (hsmall hv)).2.2 htan.2,
    fun hv0 => exists_radius_rightInverse e P hv0 (hval v (hsmall hv)).2.2 htan.2 htan.1⟩

end IndexTheory.Index.EquivariantRadialRegularity
#lint- only unusedArguments simpNF synTaut
