/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Analysis.Parabolic.WithinHeatResidual

/-! # Removing a signed constant drift from the actual heat residual -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The unshifted heat residual is genuinely time-integrable and costs at most
the absolute drift times the band length beyond the shifted residual.
All derivatives are within the original closed smoothness band. -/
theorem heat_residual_l1_le_drift_residual
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (c : ℝ) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let R := fun t x => derivWithin (fun v => u v x) (Icc s d) t -
      laplacian (LeviCivita (g t)) (g t) (u t) x
    IntegrableOn (fun t => ∫ x, |R t x| ∂ν t) (Icc s d) ∧
      (∫ t in s..d, ∫ x, |R t x| ∂ν t) ≤
        (∫ t in s..d, ∫ x, |R t x + c| ∂ν t) + |c| * (d - s) := by
  rcases hsd.eq_or_lt with rfl | hsd'
  · dsimp only
    constructor
    · simp only [Icc_self]
      exact integrableOn_singleton (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top)
    · simp
  let ν := fun t => conjugateKernelMeasure g K T p t
  let R := fun t x => derivWithin (fun v => u v x) (Icc s d) t -
    laplacian (LeviCivita (g t)) (g t) (u t) x
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hR : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd') hm hu).continuousOn
  have hRc : ContinuousOn (Function.uncurry (fun t x => |R t x + c|))
      (Icc s d ×ˢ univ) := (hR.add continuousOn_const).abs
  have hmov (F : ℝ → M → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, F t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd'.trans hdT))
      hTb p htime F hF
  have hRi := hmov (fun t x => |R t x|) hR.abs
  have hCi := hmov (fun t x => |R t x + c|) hRc
  have hslice (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, |R t x| ∂ν t) ≤ (∫ x, |R t x + c| ∂ν t) + |c| := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hc : Continuous (R t) := continuousOn_univ.mp
      (hR.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
    have hi := hc.abs.integrable_of_hasCompactSupport (μ := ν t)
      (HasCompactSupport.of_compactSpace _)
    have hci : Integrable (fun x => |R t x + c|) (ν t) :=
      (hc.add continuous_const).abs.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hh := integral_mono hi (hci.add (integrable_const |c|)) (fun x =>
      show |R t x| ≤ |R t x + c| + |c| from by
        simpa only [add_sub_cancel_right] using abs_sub (R t x + c) c)
    simp only [Pi.add_apply] at hh
    rw [integral_add hci (integrable_const |c|), integral_const, probReal_univ, one_smul] at hh
    exact hh
  have hh := intervalIntegral.integral_mono_on hsd'.le
    (hRi.intervalIntegrable_of_Icc (μ := volume) hsd'.le)
    ((hCi.intervalIntegrable_of_Icc (μ := volume) hsd'.le).add intervalIntegrable_const) hslice
  rw [intervalIntegral.integral_add (hCi.intervalIntegrable_of_Icc (μ := volume) hsd'.le)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hh
  exact ⟨hRi.integrableOn_Icc, by simpa only [mul_comm] using hh⟩

end RicciFlow.Analysis.Heat.Evolving
