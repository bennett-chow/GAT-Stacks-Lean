/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.ScalarGenerator
import RicciFlow.Analysis.Normed.Group.ActionContinuity
import RicciFlow.Analysis.Manifold.ChartJetParameter
import RicciFlow.Analysis.Manifold.ChartJetJointContinuity
import RicciFlow.Geometry.Operator.GeneratorContinuity

/-!
# Joint continuity of the actual scalar generator on finite observations

The genuine two-derivative-loss estimate and coefficient time modulus imply
continuity in both time and actual finite-smooth input. No abstract compatible
jet completion or operator-norm continuity of the heat action is required.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold Filter ChartedSpace
open scoped ContDiff Topology Manifold NNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]

/-- Continuity of genuine C2 observations gives joint continuity of the
actual canonical scalar generator, on the original closed time slab. -/
theorem continuousOn_scalarGenerator_of_chart_observations
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ) {a b : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (Icc a b ×ˢ univ))
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (Icc a b ×ˢ univ))
    {ι : Type*} [Finite ι] (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (u : ℝ → M → ℝ) (hu : ∀ t ∈ Icc a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hc : ContinuousOn (finiteChartJetFamily K 2 (Icc a b) u hu) (Icc a b)) :
    ContinuousOn (fun p : ℝ × M => laplacianSubPotential (g p.1) (Q p.1) (u p.1) p.2)
      (Icc a b ×ˢ univ) := by
  let P := Icc a b
  have hf (t : P) : ContMDiff I 𝓘(ℝ, ℝ) (0 + 2 : ℕ) (u t.val) := hu t.val t.property
  have hobs : Continuous (fun t : P => finiteChartJetObservation K (0 + 2) (u t.val) (hf t)) := by
    have h := hc.comp_continuous continuous_subtype_val (fun t : P => t.property)
    exact h.congr (fun t => finiteChartJetFamily_eq K 2 (Icc a b) u hu t.property (hf t))
  obtain ⟨hA, hcA⟩ := continuousOn_scalarGenerator_observation g Q isCompact_Icc (convex_Icc a b)
    hg hQ K 0 (univ : Set P) (fun t => u t.val) hf hobs.continuousOn
  let v : P → M → ℝ := fun t => laplacianSubPotential (g t.val) (Q t.val) (u t.val)
  have hv (t : P) : ContMDiff I 𝓘(ℝ, ℝ) (0 : ℕ) (v t) := hA t t.val t.property
  have hcv : Continuous (fun t : P => finiteChartJetObservation K 0 (v t) (hv t)) := by
    have h := hcA.comp_continuous (continuous_subtype_val.prodMk continuous_id)
      (fun t : P => ⟨t.property, mem_univ _⟩)
    apply h.congr
    intro t
    exact finiteChartJetFamily_eq K 0 (Icc a b)
      (fun r => laplacianSubPotential (g r) (Q r) (u t.val)) (hA t) t.property (hv t)
  have hj := continuous_uncurry_of_finiteChartObservation K hcover 0 v hv hcv
  rw [continuousOn_iff_continuous_domRestrict]
  have hmap : Continuous (fun p : Icc a b ×ˢ (univ : Set M) =>
      ((⟨p.val.1, p.property.1⟩ : P), p.val.2)) :=
    ((continuous_subtype_val.fst).subtype_mk
      (fun p : Icc a b ×ˢ (univ : Set M) => p.property.1)).prodMk continuous_subtype_val.snd
  exact hj.comp (f := fun p : Icc a b ×ˢ (univ : Set M) =>
    ((⟨p.val.1, p.property.1⟩ : P), p.val.2)) hmap

/-- The same actual generator continuity holds on a positive-time interval
when the initial datum itself has no C2 regularity. -/
theorem continuousOn_scalarGenerator_of_positive_chart_observations
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ) {a b : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (Icc a b ×ˢ univ))
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (Icc a b ×ˢ univ))
    {ι : Type*} [Finite ι] (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (u : ℝ → M → ℝ) (hu : ∀ t ∈ Ioc a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hc : ContinuousOn (finiteChartJetFamily K 2 (Ioc a b) u hu) (Ioc a b)) :
    ContinuousOn (fun p : ℝ × M => laplacianSubPotential (g p.1) (Q p.1) (u p.1) p.2)
      (Ioc a b ×ˢ univ) := by
  intro p hp
  let r := (a + p.1) / 2
  have har : a < r := by dsimp only [r]; linarith [hp.1.1]
  have hrp : r < p.1 := by dsimp only [r]; linarith [hp.1.1]
  have hsub : Icc r b ⊆ Ioc a b := fun t ht => ⟨har.trans_le ht.1, ht.2⟩
  have hu' : ∀ t ∈ Icc r b, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t) := fun t ht => hu t (hsub ht)
  have hc' : ContinuousOn (finiteChartJetFamily K 2 (Icc r b) u hu') (Icc r b) := by
    apply (hc.mono hsub).congr
    intro t ht
    rw [finiteChartJetFamily_eq K 2 (Icc r b) u hu' ht (hu' t ht),
      finiteChartJetFamily_eq K 2 (Ioc a b) u hu (hsub ht) (hu' t ht)]
  have hcoef : Icc r b ×ˢ (univ : Set M) ⊆ Icc a b ×ˢ univ :=
    Set.prod_mono (fun t ht => ⟨har.le.trans ht.1, ht.2⟩) Subset.rfl
  have hl := continuousOn_scalarGenerator_of_chart_observations g Q (hg.mono hcoef)
    (hQ.mono hcoef) K hcover u hu' hc'
  apply (hl p ⟨⟨hrp.le, hp.1.2⟩, hp.2⟩).mono_of_mem_nhdsWithin
  have hn : {q : ℝ × M | r < q.1} ∈ 𝓝 p :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hrp
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with q hq hrq
  exact ⟨⟨hrq.le, hq.1.2⟩, hq.2⟩

end RicciFlow.Geometry.Operator
