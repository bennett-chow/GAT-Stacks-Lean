/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CompactWeakErrorTransfer

/-! # Model probability errors in the exact compact-correction form -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Exact model formula with the original moving-volume density. The baseline
handles the unit Gram defect outside the compact support. -/
theorem model_error_integral_eq_baseline_compact
    (R g : SmoothRiemannianMetric I M) (ρ : M → ℝ≥0) (hρ : Continuous ρ)
    [IsProbabilityMeasure ((riemannianVolumeMeasure I M g).withDensity
      (fun y => (ρ y : ℝ≥0∞)))]
    {C : Set M} (hC : IsCompact C) (b : ℝ) (e : M → ℝ)
    (he : Continuous e) (hout : ∀ x, x ∉ C → e x = b) :
    (∫ x, e x ∂(riemannianVolumeMeasure I M g).withDensity (fun y => (ρ y : ℝ≥0∞))) =
      b + ∫ x in C, (e x - b) * ((ρ x : ℝ) * riemannianVolumeDensity R g x)
        ∂riemannianVolumeMeasure I M R := by
  let Φ : PartialDiffeomorph I I M M ∞ := (Diffeomorph.refl I M ∞).toPartialDiffeomorph
  have hΦ : (Φ : M → M) = id := rfl
  have hmetric : ∀ x ∈ (⊤ : TopologicalSpace.Opens M), ∀ v w : TangentSpace I x,
      g.inner x v w = g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) := by
    intro x _ v w
    rw [hΦ, mfderiv_id]
    rfl
  have hh := source_error_integral_eq_baseline_add Φ R g g ⊤ (fun x _ => mem_univ x)
    hmetric hC (fun x _ => mem_univ x) ρ hρ b e he
    (fun x hx => hout x (by simpa only [hΦ, image_id] using hx))
  simp only [hΦ, id_eq] at hh
  rw [hh]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun _ => by ring)

/-- The model's nonnegative kernel bound implies the exact signed compact
correction bound consumed by the closed-source constructor. -/
theorem model_compact_correction_le_of_lintegral_le
    (R g : SmoothRiemannianMetric I M) (ρ : M → ℝ≥0) (hρ : Continuous ρ)
    [IsProbabilityMeasure ((riemannianVolumeMeasure I M g).withDensity
      (fun y => (ρ y : ℝ≥0∞)))]
    {C : Set M} (hC : IsCompact C) (b : ℝ) (e : M → ℝ)
    (he : Continuous e) (hne : ∀ x, 0 ≤ e x) (hout : ∀ x, x ∉ C → e x = b)
    {β : ℝ} (hβ : 0 ≤ β)
    (hsmall : (∫⁻ x, ENNReal.ofReal (e x)
      ∂(riemannianVolumeMeasure I M g).withDensity (fun y => (ρ y : ℝ≥0∞))) ≤
        ENNReal.ofReal β) :
    b + ∫ x in C, (e x - b) * ((ρ x : ℝ) * riemannianVolumeDensity R g x)
      ∂riemannianVolumeMeasure I M R ≤ β := by
  let μ := (riemannianVolumeMeasure I M g).withDensity (fun y => (ρ y : ℝ≥0∞))
  have hs : Function.support (fun x => e x - b) ⊆ C := by
    intro x hx
    by_contra hn
    exact hx (by change e x - b = 0; rw [hout x hn, sub_self])
  have hi : Integrable (fun x => e x - b) μ :=
    (he.sub continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hC hs)
  have hei : Integrable e μ := by
    convert hi.add (integrable_const b) using 1
    funext x
    change e x = (e x - b) + b
    ring
  rw [← model_error_integral_eq_baseline_compact R g ρ hρ hC b e he hout]
  apply (ENNReal.ofReal_le_ofReal_iff hβ).mp
  rw [ofReal_integral_eq_lintegral_ofReal hei (Eventually.of_forall hne)]
  exact hsmall

end RicciFlow.VolumeDichotomy
