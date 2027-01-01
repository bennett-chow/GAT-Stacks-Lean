/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.FiniteIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Actual Frechet differentiation under a fixed compact support -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.Analysis.Integration
variable {X E V : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A fixed compact support and continuous actual derivatives suffice for
Frechet differentiation of the integral on an open parameter domain. -/
theorem hasFDerivAt_integral_of_fixed_compact_support
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {U : Set E} (hU : IsOpen U)
    {K : Set X} (hK : IsCompact K) (f : E → X → V) (f' : E → X → E →L[ℝ] V)
    (hz : ∀ x y, y ∉ K → f x y = 0) (hz' : ∀ x y, y ∉ K → f' x y = 0)
    (hf : ContinuousOn (fun p : E × X => f p.1 p.2) (U ×ˢ univ))
    (hf' : ContinuousOn (fun p : E × X => f' p.1 p.2) (U ×ˢ univ))
    (hd : ∀ x ∈ U, ∀ y, HasFDerivAt (fun z => f z y) (f' x y) x)
    {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun z => ∫ y, f z y ∂μ) (∫ y, f' x y ∂μ) x := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ν : Measure K := μ.comap Subtype.val
  let : IsFiniteMeasure ν := ⟨by
    change μ.comap Subtype.val univ < ⊤
    rw [(MeasurableEmbedding.subtype_coe hK.measurableSet).comap_apply]
    simpa using hK.measure_lt_top (μ := μ)⟩
  have hfc : ContinuousOn (fun p : E × K => f p.1 p.2) (U ×ˢ univ) :=
    hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun _ hp => ⟨hp.1, mem_univ _⟩)
  have hfc' : ContinuousOn (fun p : E × K => f' p.1 p.2) (U ×ˢ univ) :=
    hf'.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun _ hp => ⟨hp.1, mem_univ _⟩)
  have hi := DifferentialGeometry.Integral.Measure.hasFDerivAt_integral_compactOn
    ν hU (fun z y => f z y) (fun z y => f' z y) hfc hfc'
    (fun z hz y => hd z hz y) x hx
  have he (z : E) : (∫ y : K, f z y ∂ν) = ∫ y, f z y ∂μ := by
    rw [integral_subtype_comap hK.measurableSet]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (hz z)
  have he' : (∫ y : K, f' x y ∂ν) = ∫ y, f' x y ∂μ := by
    rw [integral_subtype_comap hK.measurableSet]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (hz' x)
  simpa only [he, he'] using hi

end RicciFlow.Analysis.Integration
