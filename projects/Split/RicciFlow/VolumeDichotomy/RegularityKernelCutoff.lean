/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalKernelBuffer
import RicciFlow.VolumeDichotomy.ClosedRegularityKernels
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Uniform compact cutoff for the actual normalized shrinker kernel -/

noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One smooth, compactly supported cutoff captures the model probability
uniformly on the whole strict-past time band, for the original measures
appearing in the single-coordinate test. -/
theorem exists_unit_pole_kernel_cutoff
    (μ : M → ℝ → Measure M) (hprob : ∀ x t, IsProbabilityMeasure (μ x t))
    (hmin : HasMinimalRescaledPoleKernels hn μ) {q a b : ℝ} (hq : 0 < q) (hb : b < 0)
    (p : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ζ ∧ HasCompactSupport ζ ∧
      (∀ x, ζ x ∈ Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc a b, (∫ x, 1 - ζ x ∂μ p (t / q)) < ε := by
  obtain ⟨K,U,hK,hU,hUc,hKU,_,_,hmass,_⟩ := exists_canonical_pole_kernel_buffer
    hn μ hprob hmin q 0 hq hq (a := a) hb p ∅ isCompact_empty (R := 0) le_rfl hε
  obtain ⟨ζ,hs,hr,hsupp,hone⟩ := exists_contMDiff_support_eq_eq_one_iff
    (n := ⊤) 𝓘(ℝ, E) hU hK.isClosed hKU
  have hr' (x : M) := hr (mem_range_self x)
  have hcompact : HasCompactSupport ζ := by
    apply HasCompactSupport.of_support_subset_isCompact hUc
    exact hsupp.le.trans subset_closure
  refine ⟨ζ,hs,hcompact,hr',?_⟩
  intro t ht
  have hμ := hprob p (t / q)
  let ν := μ p (t / q)
  have hint := hs.continuous.integrable_of_hasCompactSupport (μ := ν) hcompact
  have hmeas := hK.isClosed.measurableSet.compl
  have hi : Integrable (Kᶜ.indicator (fun _ : M => (1:ℝ))) ν :=
    (integrable_const _).indicator hmeas
  have h := integral_mono ((integrable_const (1:ℝ)).sub hint) hi (fun x => by
    change 1 - ζ x ≤ (Kᶜ.indicator (fun _ : M => (1:ℝ))) x
    by_cases hx : x ∈ K
    · simp only [indicator_of_notMem (show x ∉ Kᶜ from fun hh => hh hx),
        (hone x).mp hx, sub_self, le_refl]
    · rw [indicator_of_mem (show x ∈ Kᶜ from hx)]
      linarith [(hr' x).1])
  rw [integral_indicator hmeas,setIntegral_const,smul_eq_mul,mul_one] at h
  have htail := hmass t ht
  rw [transportedPoleMeasure_zero] at htail
  exact h.trans_lt htail

end RicciFlow.VolumeDichotomy
