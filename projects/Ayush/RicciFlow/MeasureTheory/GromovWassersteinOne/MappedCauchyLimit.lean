/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.Space
import RicciFlow.MeasureTheory.Measure.ProbabilitySupport
import RicciFlow.MeasureTheory.Measure.ProbabilityMap
import RicciFlow.MeasureTheory.WassersteinOne.CauchyConvergence
import RicciFlow.MeasureTheory.WassersteinOne.IsometryAmbient
import Mathlib.Topology.MetricSpace.Kuratowski
import Mathlib.Logic.Small.Basic
/-! # Full-support probability limits in a prescribed complete ambient
Transport-Cauchy continuous images of separable source probabilities produce an
actual complete separable full-support probability space in the source universe,
with an isometric embedding into the SAME ambient. The ambient need not be separable.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter TopologicalSpace
open scoped ENNReal Topology
universe u v
namespace MeasureTheory.MetricProbabilitySpace

/-- Transport-Cauchy continuous images of separable probabilities have an actual
full-support limit isometrically embedded into the prescribed complete ambient.
The limit carrier lies in the source universe; no ambient separability or finite
first-moment assumption is required. Both weak and transport convergence hold. -/
theorem exists_supported_limit_of_mapped_cauchy
    {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] [∀ n, SeparableSpace (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, OpensMeasurableSpace (X n)]
    {Z : Type v} [MetricSpace Z] [CompleteSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μn : ∀ n, ProbabilityMeasure (X n)) (f : ∀ n, X n → Z) (hf : ∀ n, Continuous (f n))
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      wassersteinOnePrimal ((μn m).map (f m)) ((μn n).map (f n)) < ε) :
    ∃ (L : MetricProbabilitySpace.{u}) (e : L.Space → Z), Isometry e ∧
      (L.probability : Measure L.Space).support = univ ∧
      Tendsto (fun n => (μn n).map (f n)) atTop (𝓝 (L.probability.map e)) ∧
      Tendsto (fun n => wassersteinOnePrimal ((μn n).map (f n))
        (L.probability.map e)) atTop (𝓝 0) := by
  let S : Set Z := closure (⋃ n, range (f n))
  have hs : IsSeparable S := (IsSeparable.iUnion (fun n => isSeparable_range (hf n))).closure
  let : CompleteSpace S := isClosed_closure.isComplete.completeSpace_coe
  let : SeparableSpace S := hs.separableSpace
  let : Small.{u} S := small_of_injective (kuratowskiEmbedding.isometry S).injective
  let T := Shrink.{u} S
  let e : T ≃ S := (equivShrink S).symm
  let : MetricSpace T := MetricSpace.induced e e.injective inferInstance
  let q : T ≃ᵢ S := { e with isometry_toFun := fun _ _ => rfl }
  let : CompleteSpace T := q.completeSpace_iff.mpr inferInstance
  let : SeparableSpace T := q.isometry.isEmbedding.separableSpace
  let : MeasurableSpace T := borel T
  let : BorelSpace T := ⟨rfl⟩
  let k : T → Z := fun x => (q x : Z)
  have hk : Isometry k := isometry_subtype_coe.comp q.isometry
  let g (n : ℕ) (x : X n) : T :=
    q.symm ⟨f n x, subset_closure (mem_iUnion.mpr ⟨n, mem_range_self x⟩)⟩
  have hg (n : ℕ) : Continuous (g n) := q.symm.continuous.comp
    ((hf n).subtype_mk (fun x => subset_closure (mem_iUnion.mpr ⟨n, mem_range_self x⟩)))
  have hkg (n : ℕ) : k ∘ g n = f n := by
    funext x
    exact congrArg Subtype.val (q.apply_symm_apply _)
  let σ (n : ℕ) : ProbabilityMeasure T := (μn n).map (g n)
  have hmap (n : ℕ) : (σ n).map k = (μn n).map (f n) := by
    dsimp only [σ]
    rw [ProbabilityMeasure.map_map (μn n) hk.continuous.measurable (hg n).measurable, hkg]
  have hcσ : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      wassersteinOnePrimal (σ m) (σ n) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [← wassersteinOnePrimal_map_eq_of_complete_source (σ m) (σ n) hk, hmap, hmap]
    exact hN m hm n hn
  obtain ⟨ρ, hρ, hρW⟩ := exists_tendsto_wassersteinOnePrimal_of_cauchy σ hcσ
  let L : MetricProbabilitySpace.{u} := ofProbabilityMeasure ρ.onSupport
  let j : L.Space → Z := k ∘ Subtype.val
  have hj : Isometry j := hk.comp isometry_subtype_coe
  have hLj : L.probability.map j = ρ.map k := by
    change ρ.onSupport.map (k ∘ Subtype.val) = ρ.map k
    rw [← ProbabilityMeasure.map_map ρ.onSupport hk.continuous.measurable measurable_subtype_coe,
      onSupport_map_subtype]
  have hfull : (L.probability : Measure L.Space).support = univ := by
    change (ρ.onSupport : Measure (ρ : Measure T).support).support = univ
    exact Measure.support_eq_univ
  refine ⟨L, j, hj, hfull, ?_, ?_⟩
  · have h := tendsto_map_of_tendsto_of_continuous σ ρ hρ hk.continuous
    simpa only [hmap, hLj] using h
  · rw [hLj]
    have he (n : ℕ) : wassersteinOnePrimal ((μn n).map (f n)) (ρ.map k) =
        wassersteinOnePrimal (σ n) ρ := by
      rw [← hmap, wassersteinOnePrimal_map_eq_of_complete_source _ _ hk]
    simpa only [he] using hρW
end MeasureTheory.MetricProbabilitySpace
