/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SupportedFiberExtension
import RicciFlow.Analysis.Calculus.SpatialJetContinuity
import RicciFlow.Analysis.Heat.GaussianJetLimit

/-!
# Strong Gaussian jet limits from an actual local supported product

The actual input product is only finite-smooth in its genuine normal domain.
A strict fiber collar gives its full-space zero extension. Its actual spatial
jets and their joint continuity are derived before applying the Gaussian limit.
The compact parameter map is only required to be continuous.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace DifferentialGeometry.Analysis
variable {P Q E V : Type*} [TopologicalSpace P] [CompactSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Actual local finite differentiability and support give the strong Gaussian
limit of all actual spatial jets uniformly on the compact parameter/output
product, including the original zero-gap face. -/
theorem gaussianSpatialAverage_local_contDiffOn_and_tendsto_jets
    {h₀ : ℝ} (hh₀ : 0 < h₀) {A : Set Q} (hA : IsOpen A)
    {U : Set E} (hU : IsOpen U) {K : Set E} [CompactSpace K] (hKU : K ⊆ U)
    (θ : Icc (0 : ℝ) h₀ × P → Q) (hθ : Continuous θ) (hθA : ∀ z, θ z ∈ A)
    {r R : ℝ} (hRr : R < r) {m : ℕ} (f : Q × (E × V) → ℝ)
    (hf : ContDiffOn ℝ m f (A ×ˢ (U ×ˢ Metric.ball 0 r)))
    (hzero : ∀ p ∈ A, ∀ x ∈ U, ∀ v ∈ Metric.ball (0 : V) r,
      R < ‖v‖ → f (p, x, v) = 0) :
    (∀ h : Icc (0 : ℝ) h₀, ∀ p : P,
      ContDiffOn ℝ m (fun x => gaussianSpatialAverage h.val
        ((Metric.closedBall (0 : V) R).indicator (fun v => f (θ (h, p), x, v)))) U) ∧
    ∀ q ≤ m, ∃ J : Icc (0 : ℝ) h₀ → C(P × K, E [×q]→L[ℝ] ℝ),
      (∀ h px, J h px = iteratedFDeriv ℝ q (fun x => gaussianSpatialAverage h.val
        ((Metric.closedBall (0 : V) R).indicator (fun v => f (θ (h, px.1), x, v)))) px.2) ∧
      Tendsto J (𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀.le⟩⟩)
        (𝓝 (J ⟨0, ⟨le_rfl, hh₀.le⟩⟩)) := by
  let F (z : Q × (E × V)) :=
    (Metric.closedBall (0 : V) R).indicator (fun v => f (z.1, z.2.1, v)) z.2.2
  have hF : ContDiffOn ℝ m F (A ×ˢ (U ×ˢ univ)) :=
    contDiffOn_closedBall_fiber_indicator hA hU hRr f hf hzero
  let B (h : Icc (0 : ℝ) h₀) (p : P) (x : E) (v : V) := F (θ (h, p), x, v)
  have hB (h : Icc (0 : ℝ) h₀) (p : P) (v : V) :
      ContDiffOn ℝ m (fun x => B h p x v) U :=
    contDiffOn_middle_slice hF (hθA (h, p)) (mem_univ v)
  have hjets (q : ℕ) (hq : q ≤ m) : ContinuousOn
      (fun z : ((Icc (0 : ℝ) h₀ × P) × E) × V =>
        iteratedFDeriv ℝ q (fun x => B z.1.1.1 z.1.1.2 x z.2) z.1.2)
      ((univ ×ˢ U) ×ˢ univ) := by
    have hc := continuousOn_iteratedFDeriv_middle hA hU isOpen_univ hF hq
    have hm : Continuous (fun z : ((Icc (0 : ℝ) h₀ × P) × E) × V =>
        ((θ z.1.1, z.2), z.1.2)) :=
      ((hθ.comp continuous_fst.fst).prodMk continuous_snd).prodMk continuous_fst.snd
    exact hc.comp hm.continuousOn (fun z hz => ⟨⟨hθA z.1.1, mem_univ _⟩, hz.1.2⟩)
  have hs : ∀ h p x, x ∈ U → ∀ v, v ∉ Metric.closedBall (0 : V) R → B h p x v = 0 := by
    intro h p x hx v hv
    exact indicator_of_notMem hv _
  have h := gaussianSpatialAverage_contDiffOn_and_tendsto_jets hh₀ hU hKU B hB hjets
    (isCompact_closedBall (0 : V) R) hs
  exact ⟨h.1, h.2.2⟩

end DifferentialGeometry.Analysis
