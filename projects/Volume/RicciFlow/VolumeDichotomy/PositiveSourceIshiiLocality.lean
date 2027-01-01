/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceIshiiEuclidean
import RicciFlow.Analysis.Parabolic.HeatAdjointCalculus
import DifferentialGeometry.Topology.PartitionOfUnity.CompactSupport
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Finite spatial gluing of the forced geometric weak form -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def positiveSourceIshiiWeakOperator
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (ψ : ℝ → M → ℝ) (t : ℝ) (x : M) : ℝ :=
  deriv (fun s => ψ s x) t + laplacian (LeviCivita (G t)) (G t) (ψ t) x -
    metricScalarAt (G t) x * ψ t x

omit [T2Space M] in
theorem positiveSourceIshiiWeakOperator_finsetSum
    {ι : Type*} (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (F : Finset ι)
    (ψ : ι → ℝ → M → ℝ)
    (hψ : ∀ i ∈ F, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry (ψ i)))
    (t : ℝ) (x : M) :
    positiveSourceIshiiWeakOperator G (fun s y => ∑ i ∈ F, ψ i s y) t x =
      ∑ i ∈ F, positiveSourceIshiiWeakOperator G (ψ i) t x := by
  have hh := heatAdjoint_finsetSum G F ψ hψ t x
  dsimp only [positiveSourceIshiiWeakOperator,heatAdjoint] at *
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    ← Finset.mul_sum] at *
  linarith

omit [T2Space M] in
theorem positiveSourceIshiiWeakOperator_support
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (ψ : ℝ → M → ℝ) :
    tsupport (uncurry (positiveSourceIshiiWeakOperator G ψ)) ⊆ tsupport (uncurry ψ) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_contra hn
  have he : uncurry ψ =ᶠ[𝓝 p] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hn
  have hs := he.comp_tendsto (continuousAt_const.prodMk continuousAt_id).tendsto
  have ht := he.comp_tendsto (continuousAt_id.prodMk continuousAt_const).tendsto
  change (fun y => ψ p.1 y) =ᶠ[𝓝 p.2] (fun _ => (0 : ℝ)) at hs
  change (fun s => ψ s p.2) =ᶠ[𝓝 p.1] (fun _ => (0 : ℝ)) at ht
  have hl := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (G p.1)) (G p.1) hs).1
  apply hp
  change deriv (fun s => ψ s p.2) p.1 +
    laplacian (LeviCivita (G p.1)) (G p.1) (ψ p.1) p.2 -
    metricScalarAt (G p.1) p.2 * ψ p.1 p.2 = 0
  have hzero : ψ p.1 p.2 = 0 := he.self_of_nhds
  rw [ht.deriv_eq,deriv_const,hl,hzero]
  ring

omit [T2Space M] in
private theorem positiveSourceIshii_finite_integral
    {ι : Type*} (F : Finset ι) (μ : Measure ℝ) (ν : ℝ → Measure M)
    (f : ι → ℝ → M → ℝ) (g : ℝ → M → ℝ)
    (hrow : ∀ i ∈ F, ∀ᵐ t ∂μ, Integrable (f i t) (ν t))
    (htime : ∀ i ∈ F, Integrable (fun t => ∫ x, f i t x ∂ν t) μ)
    (hsum : ∀ t x, (∑ i ∈ F, f i t x) = g t x) :
    (∀ᵐ t ∂μ, Integrable (g t) (ν t)) ∧
      Integrable (fun t => ∫ x, g t x ∂ν t) μ ∧
      (∫ t, ∫ x, g t x ∂ν t ∂μ) = ∑ i ∈ F, ∫ t, ∫ x, f i t x ∂ν t ∂μ := by
  have hr : ∀ᵐ t ∂μ, ∀ i ∈ F, Integrable (f i t) (ν t) :=
    (eventually_all_finset F).mpr hrow
  have heq : (fun t => ∑ i ∈ F, ∫ x, f i t x ∂ν t) =ᵐ[μ] fun t => ∫ x, g t x ∂ν t := by
    filter_upwards [hr] with t ht
    rw [← integral_finsetSum F ht]
    exact integral_congr_ae (ae_of_all _ (hsum t))
  refine ⟨?_,(integrable_finsetSum F htime).congr heq,?_⟩
  · filter_upwards [hr] with t ht
    exact (integrable_finsetSum F ht).congr (ae_of_all _ (hsum t))
  · rw [← integral_congr_ae heq,integral_finsetSum F htime]

/-- The actual forced weak form glues over a finite spatial partition.
Both summands' row and time integrability are retained separately. -/
theorem positiveSourceIshii_weak_form_of_chart_tests [SigmaCompactSpace M]
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (V B : ℝ → M → ℝ) (J : Set ℝ)
    (hlocal : ∀ (α : M) (ψ : ℝ → M → ℝ),
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry ψ) → HasCompactSupport (uncurry ψ) →
      tsupport (uncurry ψ) ⊆ J ×ˢ (chartAt E α).source → (∀ t x, 0 ≤ ψ t x) →
      (∀ᵐ t ∂volume, Integrable (fun x => V t x * positiveSourceIshiiWeakOperator G ψ t x)
        (riemannianVolumeMeasure 𝓘(ℝ, E) M (G t))) ∧
      Integrable (fun t => ∫ x, V t x * positiveSourceIshiiWeakOperator G ψ t x
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) volume ∧
      (∀ᵐ t ∂volume, Integrable (fun x => B t x * ψ t x) (riemannianVolumeMeasure 𝓘(ℝ, E) M (G
        t))) ∧
      Integrable (fun t => ∫ x, B t x * ψ t x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) volume ∧
      (∫ t, ∫ x, V t x * positiveSourceIshiiWeakOperator G ψ t x
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) +
        (∫ t, ∫ x, B t x * ψ t x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) ≤ 0)
    {ψ : ℝ → M → ℝ} (hψ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry ψ))
    (hψc : HasCompactSupport (uncurry ψ)) (hψs : tsupport (uncurry ψ) ⊆ J ×ˢ univ)
    (hψ0 : ∀ t x, 0 ≤ ψ t x) :
    (∀ᵐ t ∂volume, Integrable (fun x => V t x * positiveSourceIshiiWeakOperator G ψ t x)
      (riemannianVolumeMeasure 𝓘(ℝ, E) M (G t))) ∧
    Integrable (fun t => ∫ x, V t x * positiveSourceIshiiWeakOperator G ψ t x
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) volume ∧
    (∀ᵐ t ∂volume, Integrable (fun x => B t x * ψ t x) (riemannianVolumeMeasure 𝓘(ℝ, E) M (G t))) ∧
    Integrable (fun t => ∫ x, B t x * ψ t x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) volume ∧
    (∫ t, ∫ x, V t x * positiveSourceIshiiWeakOperator G ψ t x
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) +
      (∫ t, ∫ x, B t x * ψ t x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)) ≤ 0 := by
  classical
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ, E) M
  let K := Prod.snd '' tsupport (uncurry ψ)
  have hK : IsCompact K := hψc.image continuous_snd
  let F := ρ.toPartitionOfUnity.fintsupportOn K hK
  let η := fun i t x => ρ i x * ψ t x
  have hη (i : M) : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry (η i)) :=
    ((ρ i).contMDiff.comp contMDiff_snd).mul hψ
  have hηs (i : M) : tsupport (uncurry (η i)) ⊆ J ×ˢ (chartAt E i).source := by
    intro p hp
    have hz := tsupport_mul_subset_right hp
    have hi := tsupport_comp_subset_preimage (ρ i) continuous_snd (tsupport_mul_subset_left hp)
    exact ⟨(hψs hz).1,hρ i hi⟩
  have hl (i : M) := hlocal i (η i) (hη i) hψc.mul_left (hηs i)
    (fun t x => mul_nonneg (ρ.nonneg i x) (hψ0 t x))
  have hsum (t : ℝ) (x : M) : (∑ i ∈ F, η i t x) = ψ t x := by
    have hs : Function.support (ψ t) ⊆ K := by
      intro y hy
      exact ⟨(t,y),subset_tsupport (uncurry ψ) hy,rfl⟩
    exact ρ.toPartitionOfUnity.sum_fintsupportOn_smul hK hs (subset_univ _) x
  have hfun : (fun t x => ∑ i ∈ F, η i t x) = ψ := funext fun t => funext (hsum t)
  let ν := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)
  have hvsum (t : ℝ) (x : M) :
      (∑ i ∈ F, V t x * positiveSourceIshiiWeakOperator G (η i) t x) =
        V t x * positiveSourceIshiiWeakOperator G ψ t x := by
    rw [← Finset.mul_sum,← positiveSourceIshiiWeakOperator_finsetSum G F η (fun i _ => hη i),hfun]
  have hbsum (t : ℝ) (x : M) : (∑ i ∈ F, B t x*η i t x) = B t x * ψ t x := by
    rw [← Finset.mul_sum,hsum]
  have hv := positiveSourceIshii_finite_integral F volume ν
    (fun i t x => V t x * positiveSourceIshiiWeakOperator G (η i) t x)
    (fun t x => V t x * positiveSourceIshiiWeakOperator G ψ t x)
    (fun i _ => (hl i).1) (fun i _ => (hl i).2.1) hvsum
  have hb := positiveSourceIshii_finite_integral F volume ν (fun i t x => B t x*η i t x)
    (fun t x => B t x * ψ t x) (fun i _ => (hl i).2.2.1) (fun i _ => (hl i).2.2.2.1) hbsum
  refine ⟨hv.1,hv.2.1,hb.1,hb.2.1,?_⟩
  rw [hv.2.2,hb.2.2,← Finset.sum_add_distrib]
  exact Finset.sum_nonpos (fun i _ => (hl i).2.2.2.2)

end RicciFlow.VolumeDichotomy
