/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierInteriorDuality
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierMass

/-! # Exact forward duality for subprobability fundamental densities -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Applying proper duality to U and C−U and the proved mass-one theorem
gives equality. No minimality or stochasticity input is used. -/
theorem IsConjugateFundamentalDensity.bounded_forward_pairing_eq_of_interior_smooth
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {Q a l h C : ℝ} (hQ : 0 < Q) (hh : h < Q) (hC : 0 ≤ C)
    {p : M} {ν : ℝ → Measure M} {k : ℝ → M → ℝ}
    (H : IsConjugateFundamentalDensity (localSignScaledMetric hn Q hQ) l h p k)
    (hrep : ∀ t ∈ Ioo l h,
      (riemannianVolumeMeasure 𝓘(ℝ, E) M (localSignScaledMetric hn Q hQ t)).withDensity
        (fun x => ENNReal.ofReal (k t x)) = ν t)
    (hm : ∀ t ∈ Ioo l h, ν t univ ≤ 1)
    (hla : l < a) (hah : a < h) (U : ℝ → M → ℝ)
    (hUc : ContinuousOn (Function.uncurry U) (Icc a h ×ˢ (univ : Set M)))
    (hU : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry U) (Ioo a h ×ˢ (univ : Set M)))
    (hbound : ∀ t ∈ Icc a h, ∀ x, U t x ∈ Icc 0 C)
    (hheat : ∀ t ∈ Ioo a h, ∀ x, HasDerivAt (fun s => U s x)
      (laplacian (LeviCivita (localSignScaledMetric hn Q hQ t))
        (localSignScaledMetric hn Q hQ t) (U t) x) t) :
    (∫ x, U a x ∂ν a) = U h p := by
  have hmass := H.represented_measure_univ_eq_one_of_subprobability hdim hQ hrep hm hh
    (a := a) ⟨hla,hah⟩
  let : IsProbabilityMeasure (ν a) := ⟨hmass⟩
  have hslice (t : ℝ) (ht : t ∈ Ioo a h) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (U t) := by
    apply contMDiffOn_univ.mp
    exact hU.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun y _ => ⟨ht,mem_univ y⟩)
  have hUa : Continuous (U a) := continuousOn_univ.mp
    (hUc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ => ⟨⟨le_rfl,hah.le⟩,mem_univ y⟩))
  have hi : Integrable (U a) (ν a) :=
    (integrable_const C).mono' hUa.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hbound a ⟨le_rfl,hah.le⟩ x).1]
        exact (hbound a ⟨le_rfl,hah.le⟩ x).2)
  have hlow := H.bounded_forward_duality_of_interior_smooth hn hdim hQ hh hC hrep hla hah
    U hUc hU hbound hheat
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => (hbound a ⟨le_rfl,hah.le⟩ x).1)] at hlow
  have hlowR : U h p ≤ ∫ x, U a x ∂ν a :=
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x =>
      (hbound a ⟨le_rfl,hah.le⟩ x).1)).mp hlow
  let V := fun t x => C-U t x
  have hVc : ContinuousOn (Function.uncurry V) (Icc a h ×ˢ (univ : Set M)) :=
    continuousOn_const.sub hUc
  have hV : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry V) (Ioo a h ×ˢ (univ : Set M)) := contMDiffOn_const.sub hU
  have hvbound : ∀ t ∈ Icc a h, ∀ x, V t x ∈ Icc 0 C := by
    intro t ht x
    have hb := hbound t ht x
    dsimp [V]
    constructor <;> linarith [hb.1,hb.2]
  have hvheat : ∀ t ∈ Ioo a h, ∀ x, HasDerivAt (fun s => V s x)
      (laplacian (LeviCivita (localSignScaledMetric hn Q hQ t))
        (localSignScaledMetric hn Q hQ t) (V t) x) t := by
    intro t ht x
    have hl := laplacian_sub_at_of_contMDiffAt
      (LeviCivita (localSignScaledMetric hn Q hQ t)) (localSignScaledMetric hn Q hQ t)
      (f := fun _ : M => C) contMDiffAt_const
      ((hslice t ht).contMDiffAt (x := x))
    have hd := (hasDerivAt_const t C).sub (hheat t ht x)
    convert hd using 1
    rw [hl,laplacian_const]
  have hiv : Integrable (V a) (ν a) := (integrable_const C).sub hi
  have hupp := H.bounded_forward_duality_of_interior_smooth hn hdim hQ hh hC hrep hla hah
    V hVc hV hvbound hvheat
  rw [← ofReal_integral_eq_lintegral_ofReal hiv
    (ae_of_all _ fun x => (hvbound a ⟨le_rfl,hah.le⟩ x).1)] at hupp
  have huppR : V h p ≤ ∫ x, V a x ∂ν a :=
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x =>
      (hvbound a ⟨le_rfl,hah.le⟩ x).1)).mp hupp
  have he : (∫ x, V a x ∂ν a) = C-∫ x, U a x ∂ν a := by
    rw [show V a = fun x => C-U a x from rfl,integral_sub (integrable_const C) hi]
    simp
  rw [he] at huppR
  dsimp only [V] at huppR
  linarith

end RicciFlow.VolumeDichotomy
