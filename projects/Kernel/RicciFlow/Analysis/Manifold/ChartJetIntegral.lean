/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetTime
import RicciFlow.Analysis.Manifold.ChartJetRegularity
import RicciFlow.Analysis.Integration.IntervalParameterJets
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrating actual finite spatial jets in time

The output is the pointwise interval integral of an actual scalar function.
Its finite spatial regularity and exact finite-chart observation are proved
from the actual input jets. No derivative in the time variable is required.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology Manifold
namespace ChartedSpace
open DifferentialGeometry.Integral.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Joint continuity of the actual spatial jets on each compact chart core
makes their finite observation continuous in time, including time endpoints. -/
theorem continuousOn_finiteChartJetObservationOn {ι : Type*}
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) {J : Set ℝ}
    (F : ℝ → M → ℝ) (hF : ∀ t ∈ J, ContMDiff I 𝓘(ℝ, ℝ) m (F t))
    (hjets : ∀ i, ∀ q ≤ m, ContinuousOn
      (fun z : ℝ × E => iteratedFDeriv ℝ q
        (F z.1 ∘ (extChartAt I (K i).center).symm) z.2)
      (J ×ˢ (K i).carrier)) :
    ContinuousOn (finiteChartJetObservationOn K m F hF) J := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro q
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  have hc : ContinuousOn (fun z : ℝ × (K i).carrier => iteratedFDeriv ℝ q.val
      (F z.1 ∘ (extChartAt I (K i).center).symm) z.2.val) (J ×ˢ univ) :=
    (hjets i q.val (by omega)).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
    (fun z hz => ⟨hz.1, z.2.property⟩)
  apply hc.congr
  intro z hz
  dsimp only [Function.uncurry]
  rw [finiteChartJetObservationOn_of_mem K m F hF hz.1]
  rfl

/-- The actual pointwise interval integral is finite-smooth on the manifold,
and its finite chart observation equals the genuine Banach-valued integral
of the input observations. The only time hypothesis is continuity of actual
spatial jets; all spatial derivatives are taken before restriction to cores. -/
theorem contMDiff_intervalIntegral_and_finiteChartJets
    {ι : Type*} [Fintype ι] (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (m : ℕ) {a b : ℝ} (hab : a ≤ b) (F : ℝ → M → ℝ)
    (hF : ∀ t ∈ Icc a b, ContMDiff I 𝓘(ℝ, ℝ) m (F t))
    (hjets : ∀ i, ∀ q ≤ m, ContinuousOn
      (fun z : E × ℝ => iteratedFDeriv ℝ q
        (F z.2 ∘ (extChartAt I (K i).center).symm) z.1)
      ((extChartAt I (K i).center).target ×ˢ Icc a b)) :
    ∃ hV : ContMDiff I 𝓘(ℝ, ℝ) m (fun x => ∫ t in a..b, F t x),
      IntervalIntegrable (finiteChartJetObservationOn K m F hF) volume a b ∧
      finiteChartJetObservation K m (fun x => ∫ t in a..b, F t x) hV =
        ∫ t in a..b, finiteChartJetObservationOn K m F hF t := by
  have hl (i : ι) := contDiffOn_intervalIntegral_and_jets hab
    (isOpen_extChartAt_target (K i).center)
    (fun x t => F t ((extChartAt I (K i).center).symm x))
    (fun t ht => ((hF t ht).comp_contMDiffOn
      (contMDiffOn_extChartAt_symm (K i).center)).contDiffOn) (hjets i)
  have hV : ContMDiff I 𝓘(ℝ, ℝ) m (fun x => ∫ t in a..b, F t x) :=
    contMDiff_of_chart_core_neighborhoods K hcover
      (fun i => (extChartAt I (K i).center).target)
      (fun i => isOpen_extChartAt_target (K i).center)
      (fun i => (K i).subset_target) m _ (fun i => (hl i).1)
  have hc : ContinuousOn (finiteChartJetObservationOn K m F hF) (Icc a b) := by
    apply continuousOn_finiteChartJetObservationOn K m F hF
    intro i q hq
    exact (hjets i q hq).comp continuous_swap.continuousOn
      (fun z hz => ⟨(K i).subset_target hz.2, hz.1⟩)
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) hab
  refine ⟨hV, hi, ?_⟩
  funext i q
  apply ContinuousMap.ext
  intro x
  let Li : FiniteChartJetSpace K m →L[ℝ]
      ((j : Fin (m + 1)) → C((K i).carrier, E [×j.val]→L[ℝ] ℝ)) :=
    ContinuousLinearMap.proj i
  let Lq : ((j : Fin (m + 1)) → C((K i).carrier, E [×j.val]→L[ℝ] ℝ)) →L[ℝ]
      C((K i).carrier, E [×q.val]→L[ℝ] ℝ) := ContinuousLinearMap.proj q
  let L : FiniteChartJetSpace K m →L[ℝ] E [×q.val]→L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ x).comp (Lq.comp Li)
  change iteratedFDeriv ℝ q.val
    ((fun x => ∫ t in a..b, F t x) ∘ (extChartAt I (K i).center).symm) x.val =
      L (∫ t in a..b, finiteChartJetObservationOn K m F hF t)
  rw [← L.intervalIntegral_comp_comm hi]
  simp only [Function.comp_def]
  rw [(hl i).2 q.val (by omega) x.val ((K i).subset_target x.property) |>.2]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
  dsimp only
  rw [finiteChartJetObservationOn_of_mem K m F hF ht']
  rfl

end ChartedSpace
