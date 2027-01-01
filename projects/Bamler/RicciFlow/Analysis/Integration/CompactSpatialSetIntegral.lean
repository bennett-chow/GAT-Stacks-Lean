/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.CompactSpatialDerivatives
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Actual finite spatial jets of integrals over compact sets

Only spatial derivatives are required. The integrand need not be smooth or
continuous outside the compact integration set, and no derivative in the
integration parameter is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
variable {X E F : Type*} [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

/-- A compact integration set and continuous actual finite spatial jets give
regularity, integrability and the exact derivatives of the set integral. -/
theorem contDiffOn_setIntegral_and_jets
    {L : Set X} (hL : IsCompact L) {U : Set E} (hU : IsOpen U)
    {m : ℕ} (f : E → X → F)
    (hf : ∀ v ∈ L, ContDiffOn ℝ m (fun x => f x v) U)
    (hjets : ∀ q ≤ m, ContinuousOn
      (fun z : E × X => iteratedFDeriv ℝ q (fun x => f x z.2) z.1) (U ×ˢ L)) :
    ContDiffOn ℝ m (fun x => ∫ v in L, f x v ∂μ) U ∧
      ∀ q ≤ m, ∀ x ∈ U,
        IntegrableOn (fun v => iteratedFDeriv ℝ q (fun y => f y v) x) L μ ∧
        iteratedFDeriv ℝ q (fun x => ∫ v in L, f x v ∂μ) x =
          ∫ v in L, iteratedFDeriv ℝ q (fun y => f y v) x ∂μ := by
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let ν : Measure L := μ.comap Subtype.val
  let : IsFiniteMeasure ν := ⟨by
    change μ.comap Subtype.val univ < ⊤
    rw [(MeasurableEmbedding.subtype_coe hL.measurableSet).comap_apply]
    simpa using hL.measure_lt_top (μ := μ)⟩
  have hjetL (q : ℕ) (hq : q ≤ m) : ContinuousOn
      (fun z : E × L => iteratedFDeriv ℝ q (fun x => f x z.2) z.1) (U ×ˢ univ) :=
    (hjets q hq).comp
      (continuousOn_fst.prodMk (continuous_subtype_val.comp continuous_snd).continuousOn)
      (fun z hz => ⟨hz.1, z.2.property⟩)
  have heq : (fun x => ∫ v : L, f x v ∂ν) = (fun x => ∫ v in L, f x v ∂μ) := by
    funext x
    exact integral_subtype_comap hL.measurableSet (f x)
  refine ⟨?_, ?_⟩
  · rw [← heq]
    exact contDiffOn_integral_of_continuous_iteratedFDeriv (μ := ν) hU
      (fun v => hf v v.property) hjetL
  · intro q hq x hx
    have hc : ContinuousOn (fun v => iteratedFDeriv ℝ q (fun y => f y v) x) L :=
      (hjets q hq).comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ hv => ⟨hx, hv⟩)
    refine ⟨hc.integrableOn_compact hL, ?_⟩
    rw [← heq]
    rw [iteratedFDeriv_integral_of_continuous_iteratedFDeriv (μ := ν)
      hU (fun v => hf v v.property) hjetL hq hx]
    exact integral_subtype_comap (μ := μ) hL.measurableSet
      (fun v : X => iteratedFDeriv ℝ q (fun y => f y v) x)

end DifferentialGeometry.Integral.Measure
