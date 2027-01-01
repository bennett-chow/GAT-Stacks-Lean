import TauCeti.Analysis.Sobolev.Leibniz
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! L² forcing from a smooth multiplier and a weak first derivative on nested chart opens. -/
noncomputable section
open Set MeasureTheory TopologicalSpace TauCeti
open scoped Topology ContDiff Distributions ENNReal
namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V Ω : Opens E} {K : Set E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem memLp_top_on_inner_patch (μ : Measure E) (hK : IsCompact K)
    (hVK : (V : Set E) ⊆ K) {w : E → ℝ} (hw : ContinuousOn w K) :
    MemLp w ∞ (μ.restrict V) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hw
  exact memLp_top_of_bound ((hw.mono hVK).aestronglyMeasurable V.isOpen.measurableSet) C
    (ae_restrict_of_forall_mem V.isOpen.measurableSet fun _ hx => hC _ (hVK hx))

/-- The directional derivative of a smooth weight times an L² weakly differentiable scalar
has an L² representative on every open V contained in a compact subset of Ω. The same
representative gives the signed integral identity for every test in V. -/
theorem exists_weighted_weak_forcing_on_inner_patch (μ : Measure E)
    (hK : IsCompact K) (hVK : (V : Set E) ⊆ K) (hKΩ : K ⊆ Ω)
    (δ : E → ℝ) (hδ : ContDiffOn ℝ ∞ δ Ω) (v : E)
    (u : Lp ℝ 2 (μ.restrict Ω)) (U : Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω))
    (hu : HasWeakFDerivOn μ Ω u U) :
    MemLp (fun x => δ x * u x) 2 (μ.restrict V) ∧
    ∃ F : Lp ℝ 2 (μ.restrict V),
      (F =ᵐ[μ.restrict V] fun x => δ x * U x v + fderiv ℝ δ x v * u x) ∧
      HasWeakLineDerivOn μ V (fun x => δ x * u x) F v ∧
      ∀ φ : 𝓓(V, ℝ),
        (∫ x in (V : Set E), δ x * fderiv ℝ (φ : E → ℝ) x v * u x ∂μ) =
          -(∫ x in (V : Set E), φ x * F x ∂μ) := by
  have hVΩ : V ≤ Ω := hVK.trans hKΩ
  have hle : μ.restrict (V : Set E) ≤ μ.restrict (Ω : Set E) := Measure.restrict_mono_set μ hVΩ
  have huV := (Lp.memLp u).mono_measure hle
  have hUv : MemLp (fun x => U x v) 2 (μ.restrict V) :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp_memLp' ((Lp.memLp U).mono_measure hle)
  have hδV := memLp_top_on_inner_patch μ hK hVK (hδ.continuousOn.mono hKΩ)
  have hdδ : ContDiffOn ℝ ∞ (fun x => fderiv ℝ δ x v) Ω :=
    (hδ.fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const
  have hdδV := memLp_top_on_inner_patch μ hK hVK (hdδ.continuousOn.mono hKΩ)
  let f := fun x => δ x * U x v + fderiv ℝ δ x v * u x
  have hf : MemLp f 2 (μ.restrict V) :=
    (hδV.fun_mul (r := 2) hUv).add (hdδV.fun_mul (r := 2) huV)
  let F := hf.toLp f
  have hF : F =ᵐ[μ.restrict V] f := hf.coeFn_toLp
  have hweak : HasWeakLineDerivOn μ V (fun x => δ x * u x) f v :=
    ((hu.mono hVΩ).hasWeakLineDerivOn v).contDiffOn_smul (hδ.mono hVΩ)
  have hweakF := hweak.congr_ae_deriv hF.symm
  refine ⟨hδV.fun_mul huV, F, hF, hweakF, fun φ => ?_⟩
  calc
    _ = ∫ x in (V : Set E), lineDeriv ℝ (φ : E → ℝ) x v * (δ x * u x) ∂μ := by
      apply setIntegral_congr_fun V.isOpen.measurableSet
      intro x _
      change δ x * fderiv ℝ (φ : E → ℝ) x v * u x =
        lineDeriv ℝ (φ : E → ℝ) x v * (δ x * u x)
      rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
      ring
    _ = ∫ x, lineDeriv ℝ (φ : E → ℝ) x v * (δ x * u x) ∂μ :=
      setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ v
    _ = -(∫ x, φ x * F x ∂μ) := hweakF.integral_lineDeriv_smul_eq_neg_integral_smul φ
    _ = _ := congrArg Neg.neg (setIntegral_smul_eq_integral_smul (μ := μ) (w := F) φ).symm

end Smoothability
