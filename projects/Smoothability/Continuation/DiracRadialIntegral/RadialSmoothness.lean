import Continuation.DiracRadialIntegral.RadialIntegral
import TauCeti.Analysis.Calculus.ParametricIntegral

/-! Joint smoothness of radial integration on open domains stable along each radial fiber. -/

noncomputable section

open MeasureTheory Set

attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

namespace MeasureTheory

private local instance : IsFiniteMeasure (volume : Measure (Icc (0 : ℝ) 1)) where
  measure_univ_lt_top := by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top

/-- Joint radial integration preserves finite or infinite smoothness on an arbitrary open
domain stable under radial contraction in its second variable. -/
theorem contDiffOn_radialIntegral_joint
    {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ∞) (k : ℕ) {D : Set (P × E)} (hD : IsOpen D)
    (hstar : ∀ p ∈ D, ∀ r ∈ Icc (0 : ℝ) 1, (p.1, r • p.2) ∈ D)
    {f : P → E → F} (hf : ContDiffOn ℝ n (Function.uncurry f) D) :
    ContDiffOn ℝ n (fun p : P × E => radialIntegral k (f p.1) p.2) D := by
  let A : (P × E) × ℝ → P × E := fun z => (z.1.1, z.2 • z.1.2)
  let Ω := A ⁻¹' D
  have hA : ContDiff ℝ n A := by fun_prop
  have hΩ : IsOpen Ω := hD.preimage hA.continuous
  have hF : ContDiffOn ℝ n (fun z : (P × E) × ℝ => f z.1.1 (z.2 • z.1.2)) Ω :=
    hf.comp hA.contDiffOn (fun _ hz => hz)
  have hpow : Integrable (fun r : Icc (0 : ℝ) 1 => (r : ℝ) ^ k) volume :=
    (continuous_subtype_val.pow k).integrable_of_hasCompactSupport (.of_compactSpace _)
  apply (TauCeti.contDiffOn_integral_smul_of_contDiffOn hpow continuous_subtype_val hΩ hF
    hD (fun p hp r => hstar p hp r r.property)).congr
  intro p _
  rw [radialIntegral, integral_subtype measurableSet_Icc
    (fun r : ℝ => r ^ k • f p.1 (r • p.2)), integral_Icc_eq_integral_Ioc]
  exact intervalIntegral.integral_of_le zero_le_one

/-- Weighted radial integration preserves smoothness on an open star-convex domain. -/
theorem contDiffOn_radialIntegral
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ∞) (k : ℕ) {f : E → F} {U : Set E} (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U) (hf : ContDiffOn ℝ n f U) :
    ContDiffOn ℝ n (radialIntegral k f) U := by
  have hF : ContDiffOn ℝ n (Function.uncurry (fun (_ : ℝ) => f)) (univ ×ˢ U) :=
    hf.comp contDiffOn_snd (fun _ hp => hp.2)
  have h := contDiffOn_radialIntegral_joint n k (isOpen_univ.prod hU)
    (fun p hp r hr => ⟨hp.1, hstar.smul_mem hp.2 hr.1 hr.2⟩) hF
  exact h.comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun x hx => ⟨mem_univ (0 : ℝ), hx⟩)

end MeasureTheory
