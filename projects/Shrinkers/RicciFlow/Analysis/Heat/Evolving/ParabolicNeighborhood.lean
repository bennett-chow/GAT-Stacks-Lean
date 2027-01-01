/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.TwoPoleWasserstein
import RicciFlow.Geometry.Metric.WassersteinMoments

/-! # P-star neighborhoods of the actual smooth heat kernel

Bamler III, arXiv:2009.03243v2, `subsec_parabo_nbhd` and
`Prop_basic_parab_nbhd`. The time domain here is the physical slab [a,b]
on which the supplied heat kernel is certified. The definition uses its
actual normalized conjugate measures and actual Riemannian Wasserstein
distance. Synthetic metric-flow Gaussian regularization is not required.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The smooth-kernel P-star neighborhood, clipped to its certified
physical slab. Membership records the validity of the center and base
times; outside that domain the set is empty. Compactness ensures that
the displayed real transport cost is finite. -/
def kernelParabolicNeighborhood
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (x : M × ℝ)
    (A Tminus Tplus : ℝ≥0) : Set (M × ℝ) :=
  {y | ∃ hbase : a ≤ x.2 - Tminus, ∃ hxb : x.2 ≤ b, ∃ hy : x.2 - Tminus ≤ y.2, ∃ hyb : y.2 ≤ b,
    y.2 ≤ x.2 + Tplus ∧
    (riemannianWassersteinOne (g (x.2 - Tminus))
      (conjugateKernelProbability g K hK hbase (sub_le_self _ Tminus.coe_nonneg) hxb x.1)
      (conjugateKernelProbability g K hK hbase hy hyb y.1)).toReal < A}

/-- A positive spatial radius includes the center, also when either
time radius is zero. -/
theorem mem_kernelParabolicNeighborhood_self
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (x : M × ℝ) (hxb : x.2 ≤ b)
    (A Tminus Tplus : ℝ≥0) (hbase : a ≤ x.2 - Tminus) (hA : 0 < A) :
    x ∈ kernelParabolicNeighborhood hK x A Tminus Tplus := by
  refine ⟨hbase, hxb, sub_le_self _ Tminus.coe_nonneg, hxb,
    le_add_of_nonneg_right Tplus.coe_nonneg, ?_⟩
  simpa only [riemannianWassersteinOne, ProbabilityMeasure.wassersteinOne_self,
    ENNReal.toReal_zero] using (show (0 : ℝ) < A from hA)

/-- A zero spatial radius gives no points. -/
theorem kernelParabolicNeighborhood_zero
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (x : M × ℝ) (Tminus Tplus : ℝ≥0) :
    kernelParabolicNeighborhood hK x 0 Tminus Tplus = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro y ⟨_, _, hy, hyb, hu, hc⟩
  exact (not_lt_of_ge ENNReal.toReal_nonneg) hc

/-- Membership supplies all physical center, base and terminal time
bounds. No evolution inequality is needed to extract these domains. -/
theorem kernelParabolicNeighborhood_time_bounds
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) {x y : M × ℝ} {A Tm Tp : ℝ≥0}
    (hy : y ∈ kernelParabolicNeighborhood hK x A Tm Tp) :
    a ≤ x.2 - Tm ∧ x.2 ≤ b ∧ x.2 - Tm ≤ y.2 ∧ y.2 ≤ b ∧ y.2 ≤ x.2 + Tp := by
  obtain ⟨hb, hxb, hy, hyb, hu, _⟩ := hy
  exact ⟨hb, hxb, hy, hyb, hu⟩

variable [I.Boundaryless]

/-- Under super-Ricci flow, enlarging all three radii enlarges the
actual neighborhood, provided the enlarged base time is still valid. -/
theorem kernelParabolicNeighborhood_mono
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ t ∈ Ioo a b, ∀ (p : M) (v : TangentSpace I p),
      -2 * ricciTensor (g t) p v v ≤ deriv (fun s => (g s).inner p v v) t)
    (x : M × ℝ)
    {A₁ A₂ Tm₁ Tm₂ Tp₁ Tp₂ : ℝ≥0} (hA : A₁ ≤ A₂) (hm : Tm₁ ≤ Tm₂) (hp : Tp₁ ≤ Tp₂)
    (hb₂ : a ≤ x.2 - Tm₂) :
    kernelParabolicNeighborhood hK x A₁ Tm₁ Tp₁ ⊆
      kernelParabolicNeighborhood hK x A₂ Tm₂ Tp₂ := by
  rintro y ⟨_, hxb, hy, hyb, hu, hc⟩
  have h21 : x.2 - Tm₂ ≤ x.2 - Tm₁ := sub_le_sub_left (show (Tm₁ : ℝ) ≤ Tm₂ from hm) x.2
  refine ⟨hb₂, hxb, h21.trans hy, hyb,
    hu.trans (add_le_add le_rfl (show (Tp₁ : ℝ) ≤ Tp₂ from hp)), ?_⟩
  have ht₀ : x.2 - Tm₁ ≤ x.2 := sub_le_self _ Tm₁.coe_nonneg
  have hmono := hK.wassersteinOne_two_poles_toReal_mono hg hb₂ h21 ht₀ hxb hy hyb
    (fun t ht => hSR t ⟨hb₂.trans_lt ht.1, ht.2.trans_le (ht₀.trans hxb)⟩) x.1 y.1
  exact (hmono.trans_lt hc).trans_le hA

end RicciFlow.Analysis.Heat.Evolving
