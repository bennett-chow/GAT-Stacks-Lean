/-
Copyright (c) 2026 Bennett Chow, Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted), Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetTime
import RicciFlow.Analysis.Manifold.ChartJetRegularity
import RicciFlow.Analysis.Integration.IntervalParameterJets
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import RicciFlow.Analysis.Manifold.ChartJetContinuity
import RicciFlow.Analysis.Integration.CompactSpatialDerivatives

/-!
# Integrating actual finite spatial jets in time

The output is the pointwise interval integral of an actual scalar function.
Its finite spatial regularity and exact finite-chart observation are proved
from the actual input jets. No derivative in the time variable is required.

## Integrating actual finite-smooth families observed in compact charts

Continuous actual Cm observations imply that the pointwise integral is Cm.
Its actual spatial derivatives are the integrals of the input derivatives.
Only finite spatial regularity is required; the compact integration parameter
has no differentiable structure. Integration takes place in existing Banach
spaces, without completing an abstract space of compatible jets.

## Provenance
This path was added independently on two lineages. The first part is the
main lineage text; the second part is the KernelFoundations text at
the earlier revision. The two parts share no declaration name, and each keeps its own
section, namespace and variables.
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

end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Integral.Measure
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [LocallyCompactSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
  [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P]

private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

/-- Around any original compact core, the actual pointwise integral has the
stated finite spatial regularity and all actual jets commute with integration.
The open neighborhood is constructed from compactness, not assumed. -/
theorem integral_chart_regular_and_jets_of_observation
    {ι : Type*} [Finite ι] (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (A : CompactPreferredChartCore I M) (m : ℕ) (μ : Measure P) [IsFiniteMeasure μ]
    (f : P → M → ℝ) (hf : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) m (f p))
    (hc : Continuous (fun p => finiteChartJetObservation K m (f p) (hf p))) :
    ∃ U : Set E, IsOpen U ∧ A.carrier ⊆ U ∧ U ⊆ (extChartAt I A.center).target ∧
      ContDiffOn ℝ m (fun x => ∫ p, f p ((extChartAt I A.center).symm x) ∂μ) U ∧
      ∀ q ≤ m, ∀ x ∈ U,
        Integrable (fun p => iteratedFDeriv ℝ q
          (fun y => f p ((extChartAt I A.center).symm y)) x) μ ∧
        iteratedFDeriv ℝ q (fun y => ∫ p, f p ((extChartAt I A.center).symm y) ∂μ) x =
          ∫ p, iteratedFDeriv ℝ q (fun y => f p ((extChartAt I A.center).symm y)) x ∂μ := by
  obtain ⟨L, hL, hAL, hLt⟩ := exists_compact_between A.isCompact
    (isOpen_extChartAt_target A.center) A.subset_target
  let B : Unit → CompactPreferredChartCore I M := fun _ =>
    ⟨A.center, L, hL, hLt⟩
  have hcB := continuous_finiteChartJetObservation_of_cover B K hcover m f hf hc
  let U := interior L
  have hU : IsOpen U := isOpen_interior
  have hUt : U ⊆ (extChartAt I A.center).target := interior_subset.trans hLt
  have hs (p : P) : ContDiffOn ℝ m
      (fun x => f p ((extChartAt I A.center).symm x)) U :=
    (((hf p).comp_contMDiffOn (contMDiffOn_extChartAt_symm A.center)).contDiffOn).mono hUt
  have hj (q : ℕ) (hq : q ≤ m) : ContinuousOn
      (fun z : E × P => iteratedFDeriv ℝ q
        (fun y => f z.2 ((extChartAt I A.center).symm y)) z.1) (U ×ˢ univ) := by
    have h := continuousOn_iteratedFDeriv_chart_interior_of_observation B m f hf hcB () hq
    exact h.comp continuous_swap.continuousOn (fun _ hz => ⟨hz.2, hz.1⟩)
  refine ⟨U, hU, hAL, hUt,
    contDiffOn_integral_of_continuous_iteratedFDeriv (μ := μ) hU hs hj, ?_⟩
  intro q hq x hx
  have hjx : Continuous (fun p => iteratedFDeriv ℝ q
      (fun y => f p ((extChartAt I A.center).symm y)) x) := by
    rw [← continuousOn_univ]
    exact (hj q hq).comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ _ => ⟨hx, mem_univ _⟩)
  refine ⟨integrableOn_univ.mp (hjx.continuousOn.integrableOn_compact isCompact_univ), ?_⟩
  exact iteratedFDeriv_integral_of_continuous_iteratedFDeriv (μ := μ) hU hs hj hq hx

/-- The actual pointwise integral of a continuously observed finite Cm family
is globally Cm, with no differentiation in the integration parameter. -/
theorem contMDiff_integral_of_finiteChartObservation
    {ι : Type*} [Finite ι] (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (m : ℕ) (μ : Measure P) [IsFiniteMeasure μ]
    (f : P → M → ℝ) (hf : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) m (f p))
    (hc : Continuous (fun p => finiteChartJetObservation K m (f p) (hf p))) :
    ContMDiff I 𝓘(ℝ, ℝ) m (fun x => ∫ p, f p x ∂μ) := by
  classical
  have hl (i : ι) := integral_chart_regular_and_jets_of_observation K hcover (K i) m μ f hf hc
  choose U hU hKU hUt hreg hj using hl
  exact contMDiff_of_chart_core_neighborhoods K hcover U hU hKU m _ hreg

/-- The actual pointwise integral is Cm and its actual observation equals the
Bochner integral of the observations. Pointwise and observation integrability
are conclusions derived from continuity on the compact parameter space. -/
theorem finiteChartJetObservation_integral
    {ι : Type*} [Fintype ι] (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (m : ℕ) (μ : Measure P) [IsFiniteMeasure μ]
    (f : P → M → ℝ) (hf : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) m (f p))
    (hc : Continuous (fun p => finiteChartJetObservation K m (f p) (hf p))) :
    (∀ x, Integrable (fun p => f p x) μ) ∧
      Integrable (fun p => finiteChartJetObservation K m (f p) (hf p)) μ ∧
      ∃ hV : ContMDiff I 𝓘(ℝ, ℝ) m (fun x => ∫ p, f p x ∂μ),
        finiteChartJetObservation K m (fun x => ∫ p, f p x ∂μ) hV =
          ∫ p, finiteChartJetObservation K m (f p) (hf p) ∂μ := by
  have hi : Integrable (fun p => finiteChartJetObservation K m (f p) (hf p)) μ :=
    integrableOn_univ.mp (ContinuousOn.integrableOn_compact (μ := μ)
      (f := fun p => finiteChartJetObservation K m (f p) (hf p)) isCompact_univ hc.continuousOn)
  have hV := contMDiff_integral_of_finiteChartObservation K hcover m μ f hf hc
  refine ⟨?_, hi, hV, ?_⟩
  · intro x
    have hx := continuous_apply_of_finiteChartObservation K hcover m f hf hc x
    exact integrableOn_univ.mp (hx.continuousOn.integrableOn_compact isCompact_univ)
  · funext i q
    apply ContinuousMap.ext
    intro x
    obtain ⟨U, _, hKU, _, _, hj⟩ :=
      integral_chart_regular_and_jets_of_observation K hcover (K i) m μ f hf hc
    have hjet := (hj q.val (by omega) x.val (hKU x.property)).2
    let L : FiniteChartJetSpace K m →L[ℝ] E [×q.val]→L[ℝ] ℝ :=
      (ContinuousMap.evalCLM ℝ x).comp
        ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun j : Fin (m + 1) => C((K i).carrier, E [×j.val]→L[ℝ] ℝ)) q).comp
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun k : ι => (j : Fin (m + 1)) → C((K k).carrier, E [×j.val]→L[ℝ] ℝ)) i))
    have he := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
      (E := FiniteChartJetSpace K m) (Fₗ := E [×q.val]→L[ℝ] ℝ) L hi
    change iteratedFDeriv ℝ q.val
      (fun y => ∫ p, f p ((extChartAt I (K i).center).symm y) ∂μ) x.val = _
    rw [hjet]
    exact he

end ChartedSpace

end
