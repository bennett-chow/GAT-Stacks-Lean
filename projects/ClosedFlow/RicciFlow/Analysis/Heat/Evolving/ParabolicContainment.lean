/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ParabolicNeighborhood

/-! # Containment of overlapping actual P-star neighborhoods

The three transport comparisons are made at one valid common earlier
time. The hypotheses impose only super-Ricci flow and the original
actual kernel, not a synthetic metric-flow object or a supplied
transport contraction law.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Overlap gives containment when the enlarged neighborhood has a
common earlier base time and contains the first time window. -/
theorem kernelParabolicNeighborhood_subset_of_overlap_of_time_bounds
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ t ∈ Ioo a b, ∀ (p : M) (v : TangentSpace I p),
      -2 * ricciTensor (g t) p v v ≤ deriv (fun s => (g s).inner p v v) t)
    (x₁ x₂ : M × ℝ)
    (A₁ A₂ Tm₁ Tm₂ Tp₁ Tp₂ A Tm Tp : ℝ≥0)
    (hA : 2 * A₁ + A₂ ≤ A) (hm : Tm₂ ≤ Tm)
    (hl : x₂.2 - Tm ≤ x₁.2 - Tm₁) (hu : x₁.2 + Tp₁ ≤ x₂.2 + Tp)
    (hb : a ≤ x₂.2 - Tm)
    (hinter : (kernelParabolicNeighborhood hK x₁ A₁ Tm₁ Tp₁ ∩
      kernelParabolicNeighborhood hK x₂ A₂ Tm₂ Tp₂).Nonempty) :
    kernelParabolicNeighborhood hK x₁ A₁ Tm₁ Tp₁ ⊆
      kernelParabolicNeighborhood hK x₂ A Tm Tp := by
  obtain ⟨z, ⟨_, hx₁b, hzl₁, hzb, _, hzc₁⟩, ⟨_, hx₂b, hzl₂, _, _, hzc₂⟩⟩ := hinter
  rintro y ⟨_, _, hyl, hyb, hyu, hyc⟩
  have hbb₂ : x₂.2 - Tm ≤ x₂.2 - Tm₂ :=
    sub_le_sub_left (show (Tm₂ : ℝ) ≤ Tm from hm) _
  have hb₁x : x₁.2 - Tm₁ ≤ x₁.2 := sub_le_self _ Tm₁.coe_nonneg
  have hb₂x : x₂.2 - Tm₂ ≤ x₂.2 := sub_le_self _ Tm₂.coe_nonneg
  refine ⟨hb, hx₂b, hl.trans hyl, hyb, hyu.trans hu, ?_⟩
  have h2z := (hK.wassersteinOne_two_poles_toReal_mono hg hb hbb₂ hb₂x hx₂b hzl₂ hzb
    (fun t ht => hSR t ⟨hb.trans_lt ht.1, ht.2.trans_le (hb₂x.trans hx₂b)⟩)
    x₂.1 z.1).trans_lt hzc₂
  have h1z := (hK.wassersteinOne_two_poles_toReal_mono hg hb hl hb₁x hx₁b hzl₁ hzb
    (fun t ht => hSR t ⟨hb.trans_lt ht.1, ht.2.trans_le (hb₁x.trans hx₁b)⟩)
    x₁.1 z.1).trans_lt hzc₁
  have h1y := (hK.wassersteinOne_two_poles_toReal_mono hg hb hl hb₁x hx₁b hyl hyb
    (fun t ht => hSR t ⟨hb.trans_lt ht.1, ht.2.trans_le (hb₁x.trans hx₁b)⟩)
    x₁.1 y.1).trans_lt hyc
  rw [riemannianWassersteinOne_comm] at h1z
  let μ₂ := conjugateKernelProbability g K hK hb (hbb₂.trans hb₂x) hx₂b x₂.1
  let μ₁ := conjugateKernelProbability g K hK hb (hl.trans hb₁x) hx₁b x₁.1
  let μz := conjugateKernelProbability g K hK hb (hl.trans hzl₁) hzb z.1
  let μy := conjugateKernelProbability g K hK hb (hl.trans hyl) hyb y.1
  have htri := riemannianWassersteinOne_toReal_triangle (g (x₂.2 - Tm)) μ₂ μ₁ μy
  have htri' := riemannianWassersteinOne_toReal_triangle (g (x₂.2 - Tm)) μ₂ μz μ₁
  have hA' : 2 * (A₁ : ℝ) + A₂ ≤ A := by exact_mod_cast hA
  change (riemannianWassersteinOne (g (x₂.2 - Tm)) μ₂ μy).toReal < A
  change (riemannianWassersteinOne (g (x₂.2 - Tm)) μ₂ μz).toReal < A₂ at h2z
  change (riemannianWassersteinOne (g (x₂.2 - Tm)) μz μ₁).toReal < A₁ at h1z
  change (riemannianWassersteinOne (g (x₂.2 - Tm)) μ₁ μy).toReal < A₁ at h1y
  linarith only [htri, htri', h2z, h1z, h1y, hA']

/-- The explicit source enlargement of the space and time radii is
sufficient for containment of overlapping actual neighborhoods. -/
theorem kernelParabolicNeighborhood_subset_of_overlap_of_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ t ∈ Ioo a b, ∀ (p : M) (v : TangentSpace I p),
      -2 * ricciTensor (g t) p v v ≤ deriv (fun s => (g s).inner p v v) t)
    (x₁ x₂ : M × ℝ)
    (A₁ A₂ Tm₁ Tm₂ Tp₁ Tp₂ A Tm Tp : ℝ≥0)
    (hA : 2 * A₁ + A₂ ≤ A) (hm : Tm₁ + Tp₁ + Tm₂ ≤ Tm)
    (hp : Tm₁ + Tp₁ + Tp₂ ≤ Tp)
    (hb : a ≤ x₂.2 - Tm)
    (hinter : (kernelParabolicNeighborhood hK x₁ A₁ Tm₁ Tp₁ ∩
      kernelParabolicNeighborhood hK x₂ A₂ Tm₂ Tp₂).Nonempty) :
    kernelParabolicNeighborhood hK x₁ A₁ Tm₁ Tp₁ ⊆
      kernelParabolicNeighborhood hK x₂ A Tm Tp := by
  have hcopy := hinter
  obtain ⟨z, ⟨_, _, hzl₁, _, hzu₁, _⟩, ⟨_, _, hzl₂, _, hzu₂, _⟩⟩ := hcopy
  have hm' : (Tm₁ : ℝ) + Tp₁ + Tm₂ ≤ Tm := by exact_mod_cast hm
  have hp' : (Tm₁ : ℝ) + Tp₁ + Tp₂ ≤ Tp := by exact_mod_cast hp
  have hm₂ : Tm₂ ≤ Tm :=
    (show Tm₂ ≤ Tm₁ + Tp₁ + Tm₂ from le_add_of_nonneg_left bot_le).trans hm
  exact kernelParabolicNeighborhood_subset_of_overlap_of_time_bounds hK hg hSR x₁ x₂
    A₁ A₂ Tm₁ Tm₂ Tp₁ Tp₂ A Tm Tp hA hm₂
    (by linarith only [hzl₂, hzu₁, hm']) (by linarith only [hzl₁, hzu₂, hp'])
    hb hinter

end RicciFlow.Analysis.Heat.Evolving
