/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFrameChange

/-! # Selecting a projection at an immersed point -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Centered lifts of one projective immersion. In a change
of frame the same holomorphic scalar multiplies every entry.
Only transitions to the chart centered at the point are needed. -/
def nativeDiscImmersionAtlas {X E ι : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    (T : X → OpenPartialHomeomorph X E) (U : X → Set E)
    (W : X → E → ι → ℂ) (k : X → ι) : Prop :=
  ∀ p, p ∈ (T p).source ∧ IsOpen (U p) ∧ U p ⊆ (T p).target ∧ T p p ∈ U p ∧
    AnalyticOnNhd ℂ (W p) (U p) ∧ (∀ z ∈ U p, W p z (k p) = 1) ∧
    Function.Injective (fderiv ℂ (W p) (T p p)) ∧
    ∀ x ∈ (T p).source, T p x ∈ U p → ∃ (a : E → ℂ) (ψ : E → E),
      DifferentiableAt ℂ a (T p x) ∧ DifferentiableAt ℂ ψ (T p x) ∧
      a (T p x) ≠ 0 ∧ (fderiv ℂ ψ (T p x)).det ≠ 0 ∧ ψ (T p x) = T x x ∧
      W p =ᶠ[𝓝 (T p x)] a • (W x ∘ ψ)

/-- A linear choice of numerator with identity differential
in the normalized chart and positive mass near the center. -/
def nativeDiscProjectionAtContract : Prop :=
  ∀ {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] (W : E → ι → ℂ) (k : ι) (x : E),
    AnalyticAt ℂ W x → (∀ᶠ z in 𝓝 x, W z k = 1) → Function.Injective (fderiv ℂ W x) →
    ∃ A : (ι → ℂ) →L[ℂ] E,
      let s := fun z => W z k
      let b := A ∘ W
      nativeDiscNumerator s b x = ContinuousLinearMap.id ℂ E ∧
        nativeDiscProjectionMass s b x = 1 ∧
        ∀ᶠ z in 𝓝 x, 0 < nativeDiscProjectionMass s b z

private theorem mass_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {s : E → ℂ} {b : E → E} {x : E}
    (hs : AnalyticAt ℂ s x) (hb : AnalyticAt ℂ b x) :
    ContinuousAt (nativeDiscProjectionMass s b) x := by
  have hp := hs.fderiv.prod hb
  have h := ((ContinuousLinearMap.smulRightL ℂ E E).analyticAt_bilinear _).comp hp
  have hw : AnalyticAt ℂ (nativeDiscNumerator s b) x := (hs.smul hb.fderiv).sub h
  exact (hs.continuousAt.norm.pow 2).mul
    ((native_disc_analytic_det _ x hw).continuousAt.norm.pow 2)

/-- Split the injective differential once at the center. The
constant denominator there leaves the identity endomorphism. -/
theorem native_disc_projection_at : nativeDiscProjectionAtContract := by
  intro E ι _ _ _ _ W k x hw hk hi
  obtain ⟨L, hL⟩ := (fderiv ℂ W x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let A := L.toContinuousLinearMap
  refine ⟨A, ?_⟩
  intro s b
  have he : s =ᶠ[𝓝 x] Function.const E (1 : ℂ) := hk
  have hs : AnalyticAt ℂ s x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) k).analyticAt _).comp hw
  have hb : AnalyticAt ℂ b x := (A.analyticAt _).comp hw
  have hid : fderiv ℂ b x = ContinuousLinearMap.id ℂ E := by
    rw [show b = A ∘ W from rfl, fderiv_comp x A.differentiableAt hw.differentiableAt,
      A.fderiv]
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun hL v
  have hN : nativeDiscNumerator s b x = ContinuousLinearMap.id ℂ E := by
    unfold nativeDiscNumerator
    rw [he.eq_of_nhds, he.fderiv_eq, fderiv_const, hid]
    ext v
    simp
  have hm : nativeDiscProjectionMass s b x = 1 := by
    have hI : (ContinuousLinearMap.id ℂ E).det = 1 := LinearMap.det_id
    unfold nativeDiscProjectionMass
    rw [hN, hI, he.eq_of_nhds]
    simp
  exact ⟨hN, hm, (mass_continuous hs hb).eventually
    (lt_mem_nhds (show 0 < nativeDiscProjectionMass s b x by rw [hm]; exact zero_lt_one))⟩

end DifferentialGeometry.PDE.RicciFlow
end
