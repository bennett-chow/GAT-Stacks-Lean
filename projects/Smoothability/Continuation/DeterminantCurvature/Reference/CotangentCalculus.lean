import Continuation.DeterminantCurvature.Reference.CircleCalculus
import Continuation.SpinCCompatibility.Donor.CotangentSmoothness

/-! Selected original donor slice. Fixed provenance and serial order: provenance.json.
No compiler acceptance is claimed by this extraction. -/

namespace IndexTheory.Index.Spin4.DeterminantConnection4.Helpers

noncomputable section
open Bundle
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

theorem contMDiffAt_complex_smul_cotangent
    {a : M → ℂ} {A : ∀ y, TangentSpace I y →L[ℝ] ℂ} {x₀ : M}
    (ha : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ a x₀)
    (hA : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
      (fun y => (⟨y, A y⟩ :
        TotalSpace (E →L[ℝ] ℂ)
          (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M ℂ y))) x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞
      (fun y => (⟨y, a y • A y⟩ :
        TotalSpace (E →L[ℝ] ℂ)
          (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M ℂ y))) x₀ := by
  rw [contMDiffAt_hom_bundle] at hA ⊢
  refine ⟨contMDiffAt_id, ?_⟩
  have hmul : ContDiff ℝ ∞ (fun p : ℂ × (E →L[ℝ] ℂ) => p.1 • p.2) :=
    contDiff_fst.smul contDiff_snd
  have h := hmul.contMDiff.contMDiffAt.comp x₀ (ha.prodMk_space hA.2)
  convert h using 1
  ext y v
  simp only [ContinuousLinearMap.inCoordinates,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_id', id_eq]
  rfl

theorem contMDiffAt_mvfderiv_apply
    {f : M → ℂ} {X : ∀ x, TangentSpace I x} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x)
    (hX : ContMDiffAt I I.tangent ∞
      (fun y => (⟨y, X y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => mvfderiv I f y (X y)) x := by
  have h := (contMDiffAt_mvfderiv_hom hf).clm_bundle_apply hX
  rw [contMDiffAt_section] at h
  exact h

end
end IndexTheory.Index.Spin4.DeterminantConnection4.Helpers
