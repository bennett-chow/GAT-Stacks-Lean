/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted local extension of complementary test forms.
-/
import GermSeries
import DifferentialGeometry.Tensor.Alternating.Composition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Local extension of tests along a complex immersion

In a chart let R be the immersion and H a local holomorphic left inverse.
Pulling the test back along H extends it, since pulling back once more along
R gives the original test. Complex linearity transports the action of J in
every slot. The construction is local and imposes no support condition
away from the image.
-/

noncomputable section
open Filter ContinuousAlternatingMap
open scoped ContDiff Topology

namespace MMPCheck.Projective

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {k : ℕ}

/-- Pull back the real coefficients using the real derivative in all slots. -/
def testPullback (H : G → E) (σ : E → E [⋀^Fin k]→L[ℝ] ℝ) (y : G) :
    G [⋀^Fin k]→L[ℝ] ℝ :=
  (σ (H y)).compContinuousLinearMap (fderiv ℝ H y)

variable {R : E → G} {H : G → E} {σ : E → E [⋀^Fin k]→L[ℝ] ℝ} {x : E} {y : G}

/-- Pullback of a smooth real form is smooth at the center of the germ. -/
theorem testPullback_smooth (hH : ContDiffAt ℂ ∞ H y) (hs : ContDiffAt ℝ ∞ σ (H y)) :
    ContDiffAt ℝ ∞ (testPullback H σ) y := by
  have hr := hH.restrict_scalars ℝ
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ H) y := hr.fderiv_right (by simp)
  have hp : ContDiffAt ℝ ∞ (fun z =>
      (compContinuousLinearMapCLM (fderiv ℝ H z) :
        (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (G [⋀^Fin k]→L[ℝ] ℝ))) y :=
    (compContinuousLinearMapCLM_contDiff_of_space_real
      (F₁ := G) (F₁' := E) (F₂ := ℝ) (ι := Fin k)).of_le (m := ∞) (by simp)
      |>.comp_contDiffAt y hd
  exact hp.clm_apply (hs.comp y hr)

/-- Complex linearity transfers invariance under simultaneous multiplication
of the arguments by a scalar, in particular by the complex structure. -/
theorem testPullback_invariant (hH : DifferentiableAt ℂ H y) (c : ℂ)
    (hc : ∀ v : Fin k → E, σ (H y) (fun i => c • v i) = σ (H y) v) :
    ∀ v : Fin k → G, testPullback H σ y (fun i => c • v i) = testPullback H σ y v := by
  intro v
  unfold testPullback
  rw [hH.fderiv_restrictScalars ℝ]
  change σ (H y) (fun i => fderiv ℂ H y (c • v i)) =
    σ (H y) (fun i => fderiv ℂ H y (v i))
  simp only [map_smul]
  exact hc (fun i => fderiv ℂ H y (v i))

private theorem eventually_complex_derivative (hH : ContDiffAt ℂ ∞ H y) :
    ∀ᶠ z in 𝓝 y, DifferentiableAt ℂ H z := by
  have h1 : ContDiffAt ℂ 1 H y := hH.of_le (by simp)
  exact (h1.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by simp)

/-- The chain rule recovers the entire germ, even without regularity of σ. -/
theorem testPullback_recover (hR : ContDiffAt ℂ ∞ R x) (hH : ContDiffAt ℂ ∞ H (R x))
    (hHR : H ∘ R =ᶠ[𝓝 x] id) (σ : E → E [⋀^Fin k]→L[ℝ] ℝ) :
    testPullback R (testPullback H σ) =ᶠ[𝓝 x] σ := by
  filter_upwards [hHR.eventuallyEq_nhds, eventually_complex_derivative hR,
    hR.continuousAt.eventually (eventually_complex_derivative hH)] with z he hr hh
  have hval : H (R z) = z := he.eq_of_nhds
  have hd : fderiv ℝ (H ∘ R) z = fderiv ℝ id z := he.fderiv_eq
  rw [fderiv_comp z (hh.restrictScalars ℝ) (hr.restrictScalars ℝ), fderiv_id] at hd
  ext v
  change σ (H (R z)) (((fderiv ℝ H (R z)).comp (fderiv ℝ R z)) ∘ v) = σ z v
  rw [hd]
  exact congrArg (fun a => σ a v) hval

/-- Extend a smooth J-invariant test germ by a holomorphic left inverse. -/
theorem ambient_test_extension (hR : ContDiffAt ℂ ∞ R x) (hH : ContDiffAt ℂ ∞ H (R x))
    (hHR : H ∘ R =ᶠ[𝓝 x] id) (hs : ContDiffAt ℝ ∞ σ x)
    (hJ : ∀ᶠ z in 𝓝 x, ∀ v : Fin k → E, σ z (fun i => Complex.I • v i) = σ z v) :
    ContDiffAt ℝ ∞ (testPullback H σ) (R x) ∧
    (∀ᶠ y in 𝓝 (R x), ∀ v : Fin k → G,
      testPullback H σ y (fun i => Complex.I • v i) = testPullback H σ y v) ∧
    testPullback R (testPullback H σ) =ᶠ[𝓝 x] σ := by
  have he : H (R x) = x := hHR.eq_of_nhds
  refine ⟨testPullback_smooth hH (by rw [he]; exact hs), ?_, testPullback_recover hR hH hHR σ⟩
  have ht : Tendsto H (𝓝 (R x)) (𝓝 (H (R x))) := hH.continuousAt
  rw [he] at ht
  filter_upwards [eventually_complex_derivative hH, ht.eventually hJ] with z hz hj
  exact testPullback_invariant hz Complex.I hj

/-- For a test smooth on an open set, the extension is smooth on a single
ambient neighborhood. The finite-dimensional left inverse is analytic there
by applying the scalar power series result to each coordinate. -/
theorem ambient_test_extension_on [FiniteDimensional ℂ E]
    (hR : ContDiffAt ℂ ∞ R x) (hH : ContDiffAt ℂ ∞ H (R x)) (hHR : H ∘ R =ᶠ[𝓝 x] id)
    {U : Set E} (hU : IsOpen U) (hx : x ∈ U) (hs : ContDiffOn ℝ ∞ σ U)
    (hJ : ∀ z ∈ U, ∀ v : Fin k → E, σ z (fun i => Complex.I • v i) = σ z v) :
    (∃ W : Set G, IsOpen W ∧ R x ∈ W ∧ ContDiffOn ℝ ∞ (testPullback H σ) W ∧
      ∀ y ∈ W, ∀ v : Fin k → G,
        testPullback H σ y (fun i => Complex.I • v i) = testPullback H σ y v) ∧
    testPullback R (testPullback H σ) =ᶠ[𝓝 x] σ := by
  refine ⟨?_, testPullback_recover hR hH hHR σ⟩
  have ha : ContDiffAt ℂ ω H (R x) := by
    let e := (Module.finBasis ℂ E).equivFunL
    rw [← e.comp_contDiffAt_iff, contDiffAt_pi]
    exact fun i => analytic_germ_of_complex_smooth
      (contDiffAt_pi.mp (e.comp_contDiffAt_iff.mpr hH) i)
  have he : H (R x) = x := hHR.eq_of_nhds
  have hu : H (R x) ∈ U := he.symm ▸ hx
  obtain ⟨W, hW, ho, hw⟩ := mem_nhds_iff.mp
    ((ha.eventually (by simp)).and (hH.continuousAt.eventually (hU.eventually_mem hu)))
  refine ⟨W, ho, hw, fun y hy => ?_, fun y hy => ?_⟩
  · exact (testPullback_smooth ((hW hy).1.of_le (by simp))
      (hs.contDiffAt (hU.mem_nhds (hW hy).2))).contDiffWithinAt
  · exact testPullback_invariant ((hW hy).1.differentiableAt (by simp)) Complex.I
      (hJ _ (hW hy).2)

end MMPCheck.Projective
end
