/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.CompactUniformLimit
import Mathlib.Topology.MetricSpace.Algebra

/-! # Locally uniform limits in compact test integrals -/

open Filter MeasureTheory Set
open scoped Topology
variable {P F : Type*} [TopologicalSpace P] [T2Space P]
  [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure P} [IsLocallyFiniteMeasure μ]

/-- Locally uniform convergence of continuous coefficients passes through an actual
compactly supported continuous scalar test integral. -/
theorem TendstoLocallyUniformlyOn.tendsto_integral_test_smul
    {U : Set P} {f : ℕ → P → F} {fLim : P → F}
    (hlim : TendstoLocallyUniformlyOn f fLim atTop U) (hf : ∀ n, ContinuousOn (f n) U)
    {ψ : P → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    Tendsto (fun n => ∫ x, ψ x • f n x ∂μ) atTop (𝓝 (∫ x, ψ x • fLim x ∂μ)) := by
  have hfc : ContinuousOn fLim U := hlim.continuousOn (Eventually.of_forall hf).frequently
  have hcst : TendstoUniformlyOn (fun _ : ℕ => ψ) ψ atTop U := by
    intro V hV
    exact Eventually.of_forall fun _ _ _ => refl_mem_uniformity hV
  have hp : TendstoLocallyUniformlyOn (fun n x => ψ x • f n x)
      (fun x => ψ x • fLim x) atTop U :=
    hcst.tendstoLocallyUniformlyOn.smul₀ hlim hψ.continuousOn hfc
  have hpu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).mp (hp.mono hs)
  have hi := hpu.tendsto_setIntegral_of_continuousOn hc
    (fun n => hψ.continuousOn.smul ((hf n).mono hs)) (μ := μ)
  have he (k : P → F) : (∫ x in tsupport ψ, ψ x • k x ∂μ) =
      ∫ x, ψ x • k x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul])
  simpa only [he] using hi

