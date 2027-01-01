/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ProductAxisNode
import RicciFlow.Analysis.Elliptic.ResolventDensity

/-! # The hypotheses of a fixed-step lower metric estimate

The volume integrals and Ricci bound concern the very same product
solution. The implication from those bounds to global domination is
an explicit input, corresponding to Theorem 1.2 of Chen, Chiu,
Hallgren, Székelyhidi, Tô and Tong.
-/

open Filter Real Set Topology

namespace MeasureTheory

variable {X Y I H W : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Geometric compatibility on the regular locus. The maps A express
vectors in product coordinates, R records the Ricci form on unit
directions and T is the spatial part of the reference metric. No
uniform lower metric bound occurs in this definition. -/
structure IsRegularProductMetric (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (D : I → LeviMean Y) (η : X → Y) (f : Y → ℝ) (u : X → ℝ) (μ ν : Measure X)
    (h M C : ℝ) (n : ℕ) (A : X → H ≃L[ℂ] W × ℂ) (R : X → H → ℝ)
    (T : X → W → ℝ) : Prop where
  spatial : ∀ y x, 0 ≤ T y x
  frames : ∀ y, ∃ L : X → H ≃L[ℂ] W × ℂ,
    ContinuousAt (fun z => (L z).toContinuousLinearMap) y ∧
    ∀ᶠ z in 𝓝 y, ∃ U : H ≃ₗᵢ[ℂ] H, ∀ e, (A z e).2 = (L z (U e)).2
  equations : ∃ (ρ : Y → ℝ) (K : ℝ), 0 ≤ K ∧ Continuous ρ ∧
    (∀ y, 0 < ρ y ↔ y ∈ range η) ∧ (∀ y, ρ y ≤ 1) ∧
    HasAdaptedProductCharts B D η f u μ ν h (M - C) A n R (productReference A T M) ρ K

variable [BorelSpace X] [CompactSpace Y] [T2Space Y] [BorelSpace Y]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {D : I → LeviMean Y} {η : X → Y} {f : Y → ℝ} {u : X → ℝ} {μ : Measure X}
  {h C M : ℝ} {A : X → H ≃L[ℂ] W × ℂ} {n : ℕ}
  {R : X → H → ℝ} {T : X → W → ℝ}
  {Q : Set (X → ℝ)} {m : (X → ℝ) → Measure X} [μ.IsOpenPosMeasure]
  {J : Type*} {D' : J → LeviMean Y} {θ : Measure Y} [IsFiniteMeasure θ]
  {F : Y → ℝ} {p : ℝ}

/-- For a solution with continuous compactified potentials, derive the
ambient logarithm, the pth power and the unit Ricci bound. The exponent
is the one chosen before solving the equation. -/
theorem IsRegularProductMetric.volume_ricci
    (metric : IsRegularProductMetric B D η f u μ (m u) h M C n A R T)
    (sol : SolvesExponentialStep Q m μ h (f ∘ η) u) (mass : IsLocalFixedMass Q m)
    (admissible : IsMeanClass D' η Q) (ce : Continuous η) (cf : Continuous f)
    (strict : ∀ x ∈ range η, HasStrictMeans D x f)
    (hh : 0 < h) (hc : C ≤ M) (vol : HasLogVolumePower (μ.map η) θ F p) :
    (∃ U : Y → ℝ, Continuous U ∧ u = U ∘ η ∧
      HasLogVolumePower ((m u).map η) θ (fun y => F y + (U y - f y) / (2 * h)) p) ∧
      ∀ y e, ‖e‖ = 1 → -1 / (2 * h) ≤ R y e := by
  refine ⟨sol.log_volume admissible ce.measurable cf vol, fun y e he => ?_⟩
  obtain ⟨_, _, _, _, _, _, charts⟩ := metric.equations
  refine le_trans ?_ (charts.ricci_lower sol mass hh ce cf strict y e he)
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg ‖(A y e).2‖)]

/-- Apply a lower metric theorem at this step and then build the
normal axis. Its lower constant may depend on the individual solution. -/
theorem IsRegularProductMetric.axis_of_lower_estimate [CompleteSpace H]
    (metric : IsRegularProductMetric B D η f u μ (m u) h M C n A R T)
    (sol : SolvesExponentialStep Q m μ h (f ∘ η) u) (mass : IsLocalFixedMass Q m)
    (admissible : IsMeanClass D' η Q) (hi : IsInducing η) (cf : Continuous f)
    (strict : ∀ x ∈ range η, HasStrictMeans D x f)
    (hh : 0 < h) (hc : C ≤ M) (hm : 0 < M) (vol : HasLogVolumePower (μ.map η) θ F p)
    (lower : ∀ G p, HasLogVolumePower ((m u).map η) θ G p →
      (∀ y e, ‖e‖ = 1 → -1 / (2 * h) ≤ R y e) →
      ∃ b : ℝ, 0 < b ∧ ∀ y e, b * productReference A T M y e ≤ ‖e‖ ^ 2) :
    ∃ b : ℝ, 0 < b ∧ HasAxisNode B D η f h (M - C) b (fun y => (A y).verticalDual)
      (f ∘ η) u μ (m u) := by
  obtain ⟨⟨_, _, _, density⟩, ric⟩ :=
    metric.volume_ricci sol mass admissible hi.continuous cf strict hh hc vol
  obtain ⟨b, hb, estimate⟩ := lower _ _ density ric
  obtain ⟨ρ, K, hk, cr, reg, bound, charts⟩ := metric.equations
  exact ⟨b, hb, charts.axis_node hi hm metric.spatial metric.frames hk cr reg bound estimate⟩

end MeasureTheory
