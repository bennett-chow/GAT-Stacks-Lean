import Continuation.DiracL2TimeDerivative.Derivative

/-! Actual original L2 time curves from geometric pointwise derivatives on an open domain. -/

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] (s : TangentSpinLift I M)

local notation "S" => Fin 4 → ℂ

private local instance pointwiseSpinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance pointwiseSpinorSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance pointwiseSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance pointwiseSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance pointwiseSpinorComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
private local instance pointwiseSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private local instance timeSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance timeSpinorReal (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)

/-- Smooth target sections with their jointly continuous pointwise time derivatives form
actual L2 differentiable curves on the given open time domain. Both curves retain literal values. -/
theorem exists_smoothSpinorL2_time_family
    {U : Set ℝ} (hU : IsOpen U)
    (σ σ' : ℝ → ∀ x : M, s.spinorCore.Fiber x)
    (hσ : ∀ t ∈ U, ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (σ t x)))
    (hσ' : ∀ t ∈ U, ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (σ' t x)))
    (hd : ∀ t ∈ U, ∀ x, HasDerivAt (fun u => σ u x) (σ' t x) t)
    (hc : ContinuousOn (fun q : ℝ × M => TotalSpace.mk' S q.2 (σ' q.1 q.2))
      (U ×ˢ univ)) :
    ∃ f f' : ℝ → s.SmoothSpinorL2, ∀ t ∈ U,
      (∀ x, s.toSpinorSection (f t) x = σ t x) ∧
      (∀ x, s.toSpinorSection (f' t) x = σ' t x) ∧
      HasDerivAt f (f' t) t := by
  classical
  have hs (τ : ℝ → ∀ x : M, s.spinorCore.Fiber x)
      (hτ : ∀ t ∈ U, ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
        (fun x => TotalSpace.mk' S x (τ t x))) :
      ∀ t, ∃ v : s.SmoothSpinorL2, t ∈ U → ∀ x, s.toSpinorSection v x = τ t x := by
    intro t
    by_cases ht : t ∈ U
    · exact ⟨⟨τ t, hτ t ht⟩, fun _ _ => rfl⟩
    · exact ⟨0, fun h => False.elim (ht h)⟩
  choose f hf using hs σ hσ
  choose f' hf' using hs σ' hσ'
  refine ⟨f, f', ?_⟩
  intro t ht
  refine ⟨hf t ht, hf' t ht, ?_⟩
  apply s.hasDerivAt_smoothSpinorL2_of_pointwise f f' (hU.mem_nhds ht)
  · intro u hu x
    rw [hf' u hu x]
    apply (hd u hu x).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hu] with v hv
    exact hf v hv x
  · intro x
    apply (hc.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).congr_of_eventuallyEq
    filter_upwards [(hU.preimage continuous_fst).mem_nhds ht] with q hq
    congr 1
    exact hf' q.1 hq q.2

end Smoothability.TangentSpinLift
