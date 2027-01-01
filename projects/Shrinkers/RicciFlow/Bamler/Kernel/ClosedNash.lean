/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompactKernel
import RicciFlow.Bamler.Entropy.NashRicci

/-!
# Basepoint estimates for the constructed closed Ricci-flow kernel

These are geometric applications of Bamler I `Thm_NN_dependence` and
`Prop_NN_more_basic`: neither kernel existence nor target energy is supplied.
The same selected kernel defines the potential, entropy and transition measures.
Spatial conclusions include the final slice; the ordinary time derivative in
the heat-operator bound is restricted to the slab interior.

The common-slice comparison uses the earlier-slice scalar bound. It is not
an acceptance of the different hypothesis printed in `Cor_NN_variation`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The gradient norm estimate for the constructed kernel, through the final slice. -/
theorem compactHeatKernel_nashEntropy_gradient_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) :
    let K := compactHeatKernel S.family.metric hab hg
    Real.sqrt ((S.family.metric t).inner x
      (gradientFun (S.family.metric t) (pointedNashEntropy S.family.metric K s t) x)
      (gradientFun (S.family.metric t) (pointedNashEntropy S.family.metric K s t) x)) ≤
        Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (t - s)) - Rmin) :=
  Real.sqrt_le_sqrt (pointedNashEntropy_gradient_sq_le S hS
    (isEvolvingHeatKernel_compactHeatKernel S.family.metric hab hg) hg hflow hcarrier
    has hst htb (Nat.pos_of_ne_zero (NeZero.ne _)) x Rmin hR)

/-- Both heat-operator bounds for the constructed kernel, at interior later times.
No scalar-curvature bound is needed for these two inequalities. -/
theorem compactHeatKernel_nashEntropy_heatOperator_bounds
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular)
    (has : a ≤ s) (hst : s < t) (htb : t < b) (x : M) :
    let K := compactHeatKernel S.family.metric hab hg
    deriv (fun r => pointedNashEntropy S.family.metric K s r x) t -
      laplacian (LeviCivita (S.family.metric t)) (S.family.metric t)
        (pointedNashEntropy S.family.metric K s t) x ∈
      Icc (-(Module.finrank ℝ E : ℝ) / (2 * (t - s))) 0 := by
  have hK := isEvolvingHeatKernel_compactHeatKernel S.family.metric hab hg
  refine ⟨pointedNashEntropy_heatOperator_lower_bound hK has hst htb x,
    pointedNashEntropy_heatOperator_nonpos hK has hst htb hg ?_ x⟩
  intro r hr y v
  have h := metricDerivAt S hS ⟨r, hflow ⟨has.trans_lt hr.1, hr.2.trans htb⟩⟩ y v v
  change HasDerivAt _ (-2 * metricRicciAt (S.family.metric r) y (vec2 v v)) r at h
  simpa only [metricRicciAt_apply_eq_ricciTensor] using h.deriv.ge

/-- The source energy and centered-potential square estimates for the constructed
kernel. The expectation is centered using this same kernel's Nash entropy. -/
theorem compactHeatKernel_potential_energy_variance_bounds
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) :
    let K := compactHeatKernel S.family.metric hab hg
    let f := kernelPotential S.family.metric K s t x
    let ν := conjugateKernelMeasure S.family.metric K t x s
    (∫ y, (t - s) * ((S.family.metric s).inner y
      (gradientFun (S.family.metric s) f y) (gradientFun (S.family.metric s) f y) +
      metricScalarAt (S.family.metric s) y) ∂ν) ≤ (Module.finrank ℝ E : ℝ) / 2 ∧
    (∫ y, (f y - pointedNashEntropy S.family.metric K s t x -
      (Module.finrank ℝ E : ℝ) / 2) ^ 2 ∂ν) ≤
        (Module.finrank ℝ E : ℝ) - 2 * (t - s) * Rmin := by
  let K := compactHeatKernel S.family.metric hab hg
  have hK := isEvolvingHeatKernel_compactHeatKernel S.family.metric hab hg
  have hreg : Ioo a t ⊆ D.regular := fun _ hr => hflow ⟨hr.1, hr.2.trans_le htb⟩
  have hcar : Icc a t ⊆ D.carrier := fun _ hr => hcarrier ⟨hr.1, hr.2.trans htb⟩
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  constructor
  · rw [integral_const_mul]
    exact kernelPotential_target_energy_le S hS hK hg has hst htb hreg hcar hn x
  · have hv := kernelPotential_variance_le S hS hK hg has hst htb hreg hcar hn x Rmin hR
    rw [ProbabilityTheory.variance_eq_integral
      (kernelPotential_contMDiff hK has hst htb x).continuous.aemeasurable] at hv
    calc
      _ = ∫ y, (kernelPotential S.family.metric K s t x y -
          ∫ z, kernelPotential S.family.metric K s t x z
            ∂conjugateKernelMeasure S.family.metric K t x s) ^ 2
            ∂conjugateKernelMeasure S.family.metric K t x s := by
        apply integral_congr_ae
        filter_upwards with y
        rw [pointedNashEntropy_eq_integral_potential hK has hst htb x]
        ring
      _ ≤ _ := hv

/-- Common-slice comparison for the constructed kernel, with the scalar lower
bound at the original reference time and no auxiliary energy hypothesis. -/
theorem compactHeatKernel_nashEntropy_comparison
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t₁ t₂ : ℝ} (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt₁ : r ≤ t₁) (hrt₂ : r ≤ t₂)
    (ht₁b : t₁ ≤ b) (ht₂b : t₂ ≤ b) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) (x₁ x₂ : M) :
    let K := compactHeatKernel S.family.metric hab hg
    let hK := isEvolvingHeatKernel_compactHeatKernel S.family.metric hab hg
    letI := (S.family.metric r).toPseudoMetricSpace
    pointedNashEntropy S.family.metric K s t₁ x₁ -
      pointedNashEntropy S.family.metric K s t₂ x₂ ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin) *
        (ProbabilityMeasure.wassersteinOne
          (conjugateKernelProbability S.family.metric K hK
            (has.trans hsr.le) hrt₁ ht₁b x₁)
          (conjugateKernelProbability S.family.metric K hK
            (has.trans hsr.le) hrt₂ ht₂b x₂)).toReal +
      (Module.finrank ℝ E : ℝ) / 2 * Real.log ((t₂ - s) / (r - s)) :=
  pointedNashEntropy_comparison S hS
    (isEvolvingHeatKernel_compactHeatKernel S.family.metric hab hg) hg hflow hcarrier
    has hsr hrt₁ hrt₂ ht₁b ht₂b (Nat.pos_of_ne_zero (NeZero.ne _)) Rmin hR x₁ x₂

end RicciFlow.Bamler
