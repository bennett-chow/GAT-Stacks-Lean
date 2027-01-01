/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HeatAdjointCalculus
import DifferentialGeometry.Topology.PartitionOfUnity.CompactSupport
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing chart-supported weak heat inequalities

A finite spatial partition of unity on the compact spatial projection of a test
reduces the global weak inequality to chart-supported tests. Linearity of the actual
heat adjoint cancels all partition derivatives. Almost-everywhere slice integrability
and integrability in time are carried through both finite sums explicitly.

The metric family need not be regular in time for this gluing result. The time
measure and reaction coefficient are arbitrary. No Ricci-flow equation is assumed.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology
namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A chart-local weak heat inequality implies the global compact-test inequality.
The conclusion includes both levels of integrability needed for the iterated integral. -/
theorem weak_heat_inequality_of_chart_tests
    (g : ℝ → SmoothRiemannianMetric I M) (μ : Measure ℝ)
    (h c : ℝ → M → ℝ) (J : Set ℝ)
    (hlocal : ∀ (a : M) (ζ : ℝ → M → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry ζ) →
      HasCompactSupport (Function.uncurry ζ) →
      tsupport (Function.uncurry ζ) ⊆ J ×ˢ (chartAt H a).source →
      (∀ t x, 0 ≤ ζ t x) →
      (∀ᵐ t ∂μ, Integrable (fun x => h t x * (heatAdjoint g ζ t x - c t x * ζ t x))
        (riemannianVolumeMeasure (I := I) (M := M) (g t))) ∧
      Integrable (fun t => ∫ x, h t x * (heatAdjoint g ζ t x - c t x * ζ t x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) μ ∧
      (∫ t, ∫ x, h t x * (heatAdjoint g ζ t x - c t x * ζ t x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t) ∂μ) ≤ 0)
    {ζ : ℝ → M → ℝ}
    (hζ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry ζ))
    (hζc : HasCompactSupport (Function.uncurry ζ))
    (hζs : tsupport (Function.uncurry ζ) ⊆ J ×ˢ univ)
    (hζ0 : ∀ t x, 0 ≤ ζ t x) :
    (∀ᵐ t ∂μ, Integrable (fun x => h t x * (heatAdjoint g ζ t x - c t x * ζ t x))
      (riemannianVolumeMeasure (I := I) (M := M) (g t))) ∧
    Integrable (fun t => ∫ x, h t x * (heatAdjoint g ζ t x - c t x * ζ t x)
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) μ ∧
    (∫ t, ∫ x, h t x * (heatAdjoint g ζ t x - c t x * ζ t x)
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t) ∂μ) ≤ 0 := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I M
  let K := Prod.snd '' tsupport (Function.uncurry ζ)
  have hK : IsCompact K := hζc.image continuous_snd
  let F := ρ.toPartitionOfUnity.fintsupportOn K hK
  let η : M → ℝ → M → ℝ := fun i t x => ρ i x * ζ t x
  have hη (i : M) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (η i)) :=
    ((ρ i).contMDiff.comp contMDiff_snd).mul hζ
  have hηc (i : M) : HasCompactSupport (Function.uncurry (η i)) := hζc.mul_left
  have hηs (i : M) : tsupport (Function.uncurry (η i)) ⊆ J ×ˢ (chartAt H i).source := by
    intro p hp
    have hz : p ∈ tsupport (Function.uncurry ζ) := tsupport_mul_subset_right hp
    have hi : p.2 ∈ tsupport (ρ i) :=
      tsupport_comp_subset_preimage (ρ i) continuous_snd (tsupport_mul_subset_left hp)
    exact ⟨(hζs hz).1, hρ i hi⟩
  have hη0 (i : M) : ∀ t x, 0 ≤ η i t x := fun t x => mul_nonneg (ρ.nonneg i x) (hζ0 t x)
  have hloc (i : M) := hlocal i (η i) (hη i) (hηc i) (hηs i) (hη0 i)
  have hsum (t : ℝ) (x : M) : (∑ i ∈ F, η i t x) = ζ t x := by
    have hs : Function.support (ζ t) ⊆ K := by
      intro y hy
      exact ⟨(t, y), subset_tsupport (Function.uncurry ζ) hy, rfl⟩
    exact ρ.toPartitionOfUnity.sum_fintsupportOn_smul hK hs (subset_univ _) x
  have hfun : (fun t x => ∑ i ∈ F, η i t x) = ζ := funext fun t => funext (hsum t)
  let L : (ℝ → M → ℝ) → ℝ → M → ℝ :=
    fun u t x => h t x * (heatAdjoint g u t x - c t x * u t x)
  have hL (t : ℝ) (x : M) : (∑ i ∈ F, L (η i) t x) = L ζ t x := by
    have ha := heatAdjoint_finsetSum g F η (fun i _ => hη i) t x
    rw [hfun] at ha
    dsimp only [L]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← ha, hsum]
  have hints : ∀ᵐ t ∂μ, ∀ i ∈ F, Integrable (L (η i) t)
      (riemannianVolumeMeasure (I := I) (M := M) (g t)) :=
    (eventually_all_finset F).mpr (fun i _ => (hloc i).1)
  have hsp : ∀ᵐ t ∂μ, Integrable (L ζ t)
      (riemannianVolumeMeasure (I := I) (M := M) (g t)) := by
    filter_upwards [hints] with t ht
    exact (integrable_finsetSum F ht).congr (Eventually.of_forall (hL t))
  have htime (i : M) : Integrable
      (fun t => ∫ x, L (η i) t x ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) μ :=
    (hloc i).2.1
  have hi : (fun t => ∑ i ∈ F, ∫ x, L (η i) t x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) =ᵐ[μ]
        (fun t => ∫ x, L ζ t x ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) := by
    filter_upwards [hints] with t ht
    rw [← integral_finsetSum F ht]
    exact integral_congr_ae (Eventually.of_forall (hL t))
  refine ⟨hsp, (integrable_finsetSum F (fun i _ => htime i)).congr hi, ?_⟩
  change (∫ t, ∫ x, L ζ t x ∂riemannianVolumeMeasure (I := I) (M := M) (g t) ∂μ) ≤ 0
  rw [← integral_congr_ae hi, integral_finsetSum F (fun i _ => htime i)]
  exact Finset.sum_nonpos (fun i _ => (hloc i).2.2)

end RicciFlow.Analysis.Parabolic
