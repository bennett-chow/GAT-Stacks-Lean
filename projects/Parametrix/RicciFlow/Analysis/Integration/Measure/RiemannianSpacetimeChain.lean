/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetimePi
import RicciFlow.Analysis.Heat.SpacetimeChainSupport

/-!
# Actual causal products over strict ordered times

The time-space splitting retains each original slice volume. The outer time
integrability is a conclusion, including for signed, unbounded integrands.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal NNReal
open DifferentialGeometry
open HeatKernel
namespace DifferentialGeometry.Integral.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- The original signed causal spacetime product equals its spatial integral
against the actual changing volumes, over precisely the strict time simplex.
Its time integrability is a conclusion of genuine spacetime integrability. -/
theorem integral_causal_riemannian_chain
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {a b : ℝ} (hKJ : Icc a b ⊆ J) (n : ℕ)
    (F : ℕ → (ℝ × M) → (ℝ × M) → ℝ)
    (hcausal : ∀ i ≤ n, ∀ p q, p.1 ≤ q.1 → F i p q = 0)
    {s t : ℝ} (has : a ≤ s) (htb : t ≤ b) (x y : M)
    (hf : Integrable (realKernelChainProduct F n (t, x) (s, y))
      (Measure.pi (fun _ : Fin n => riemannianSpacetimeMeasure q g a b))) :
    IntegrableOn (fun v : Fin n → ℝ =>
      ∫ w : Fin n → M, realKernelChainProduct (spacetimeChainFactor F n s t v) n x y w
        ∂Measure.pi (fun i => riemannianVolumeMeasure (I := I) (M := M) (g (v i))))
      (orderedTimeSimplex n s t) (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))) ∧
    (∫ z : Fin n → ℝ × M, realKernelChainProduct F n (t, x) (s, y) z
      ∂Measure.pi (fun _ : Fin n => riemannianSpacetimeMeasure q g a b)) =
      ∫ v : Fin n → ℝ in orderedTimeSimplex n s t,
        ∫ w : Fin n → M, realKernelChainProduct (spacetimeChainFactor F n s t v) n x y w
          ∂Measure.pi (fun i => riemannianVolumeMeasure (I := I) (M := M) (g (v i)))
            ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) := by
  obtain ⟨hi, he⟩ := integral_pi_riemannianSpacetimeMeasure q g hJ hg hKJ n
    (realKernelChainProduct F n (t, x) (s, y)) hf
  simp_rw [realKernelChainProduct_spacetime] at hi he
  have hsub := orderedTimeSimplex_subset_cube n has htb
  refine ⟨hi.mono_set hsub, he.trans ?_⟩
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)) hsub
  intro v hv
  exact spatialChainIntegral_eq_zero_of_not_ordered F n hcausal
    (fun r => riemannianVolumeMeasure (I := I) (M := M) (g r)) s t x y v hv.2

/-- The original seeded Volterra convolution is exactly its ordered-time
spatial chain integral. The seed only needs row integrability; the actual
residual bound supplies every remaining Fubini hypothesis. -/
theorem seeded_riemannian_convolution_eq_ordered_chain
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {a b : ℝ} (hKJ : Icc a b ⊆ J) (n : ℕ)
    (P R : (ℝ × M) → (ℝ × M) → ℝ)
    (hP : Measurable (Function.uncurry P)) (hR : Measurable (Function.uncurry R))
    {A : ℝ} (hbound : ∀ p z, ‖R p z‖ ≤ A)
    (hPc : ∀ p z, p.1 ≤ z.1 → P p z = 0)
    (hRc : ∀ p z, p.1 ≤ z.1 → R p z = 0)
    {s t : ℝ} (has : a ≤ s) (htb : t ≤ b) (x y : M)
    (hPx : Integrable (P (t, x)) (riemannianSpacetimeMeasure q g a b)) :
    Integrable (fun z => P (t, x) z *
      leftKernelIterate (riemannianSpacetimeMeasure q g a b) R n z (s, y))
      (riemannianSpacetimeMeasure q g a b) ∧
    IntegrableOn (fun v : Fin (n + 1) → ℝ => ∫ w : Fin (n + 1) → M,
      realKernelChainProduct
        (spacetimeChainFactor (Function.update (fun _ => R) 0 P) (n + 1) s t v)
        (n + 1) x y w
          ∂Measure.pi (fun i => riemannianVolumeMeasure (I := I) (M := M) (g (v i))))
      (orderedTimeSimplex (n + 1) s t)
      (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure ℝ))) ∧
    (∫ z, P (t, x) z * leftKernelIterate (riemannianSpacetimeMeasure q g a b) R n z (s, y)
      ∂riemannianSpacetimeMeasure q g a b) =
      ∫ v : Fin (n + 1) → ℝ in orderedTimeSimplex (n + 1) s t,
        ∫ w : Fin (n + 1) → M, realKernelChainProduct
          (spacetimeChainFactor (Function.update (fun _ => R) 0 P) (n + 1) s t v)
          (n + 1) x y w
            ∂Measure.pi (fun i => riemannianVolumeMeasure (I := I) (M := M) (g (v i)))
              ∂Measure.pi (fun _ : Fin (n + 1) => (volume : Measure ℝ)) := by
  have := riemannianSpacetimeMeasure_isFiniteMeasure q g hJ hg hKJ
  obtain ⟨hi, hconv, he⟩ := integrable_seededChain_and_integral_eq
    (riemannianSpacetimeMeasure q g a b) P R hP hR hbound n (t, x) (s, y) hPx
  have hc (i : ℕ) (_hi : i ≤ n + 1) (p z : ℝ × M) (hpz : p.1 ≤ z.1) :
      Function.update (fun _ => R) 0 P i p z = 0 := by
    by_cases hi0 : i = 0
    · subst i
      exact hPc p z hpz
    · simpa only [Function.update_of_ne hi0] using hRc p z hpz
  obtain ⟨htime, hordered⟩ := integral_causal_riemannian_chain q g hJ hg hKJ (n + 1)
    (Function.update (fun _ => R) 0 P) hc has htb x y hi
  exact ⟨hconv, htime, he.symm.trans hordered⟩

end DifferentialGeometry.Integral.Measure
