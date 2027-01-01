import IndexTheory.EllReg.SeqLocal

/-!
# Sequence-level local regularity in degrees three and four

`⋆` conjugation: `Δ₃ ⋆₁ = ⋆₁ Δ₁` and `Δ₄ ⋆₀ = ⋆₀ Δ₀` with pointwise isometric stars turn the
degree-three and degree-four problems into the degree-one and degree-zero ones
(`seqRegular_three`, `seqRegular_four`).
-/

noncomputable section

open Set Filter Topology Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace IndexTheory

namespace EllReg

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "𝓘₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

section Star

variable {U : Type} [TopologicalSpace U] [ChartedSpace E4 U] [IsManifold 𝓘₄ ∞ U] [T2Space U]
  [SigmaCompactSpace U]

private local instance ssMeasU : MeasurableSpace U := borel U
private local instance ssBorelU : BorelSpace U := ⟨rfl⟩

/-- **Sequence-level regularity for `Δ₃`**, from `Δ₁` by `⋆` conjugation. -/
theorem seqRegular_three (g : SmoothRiemannianMetric 𝓘₄ U) (o : ManifoldOrientation 𝓘₄ U 4) :
    SeqRegular g (metricHodgeLaplacianThreeForm g o) := by
  intro Ω hΩ p hp α hαc hα hweak
  let β : ℕ → DifferentialForm 𝓘₄ U 1 := fun n => metricHodgeStarThreeForm g o (α n)
  have hβc : ∀ n, IsCompact (closure {x | β n x ≠ 0}) := fun n =>
    (hαc n).of_isClosed_subset isClosed_closure (closure_support_star3_subset g o (α n))
  have hβ : ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k ≥ n₀,
      ∫ x, metricExteriorInnerAt g x ((β n - β k) x) ((β n - β k) x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g ≤ ε := by
    intro ε hε
    obtain ⟨n₀, h⟩ := hα ε hε
    refine ⟨n₀, fun n hn k hk => le_of_eq_of_le ?_ (h n hn k hk)⟩
    have heq : β n - β k = metricHodgeStarThreeForm g o (α n - α k) := by
      simp only [β, map_sub]
    rw [heq]
    exact integral_congr_ae (Eventually.of_forall (fun x =>
      metricExteriorInnerAt_hodgeStarThreeForm g o _ _ x))
  have hpt : ∀ n (ψ : DifferentialForm 𝓘₄ U 1) (x : U),
      metricExteriorInnerAt g x (β n x) (metricHodgeLaplacianOneForm g o ψ x) =
        -metricExteriorInnerAt g x (α n x)
          (metricHodgeLaplacianThreeForm g o (metricHodgeStarOneForm g o ψ) x) := by
    intro n ψ x
    rw [metricHodgeLaplacianThreeForm_hodgeStarOneForm,
      ← metricExteriorInnerAt_hodgeStarOneForm g o (β n) (metricHodgeLaplacianOneForm g o ψ) x]
    simp only [β, metricHodgeStarOneForm_threeForm, DifferentialForm.neg_apply,
      metricExteriorInnerAt_smul_left]
    ring
  have hweakβ : ∀ ψ : DifferentialForm 𝓘₄ U 1, IsCompact (closure {x | ψ x ≠ 0}) →
      closure {x | ψ x ≠ 0} ⊆ Ω →
      Tendsto (fun n => ∫ x, metricExteriorInnerAt g x (β n x) (metricHodgeLaplacianOneForm g o ψ x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g) atTop (𝓝 0) := by
    intro ψ hψc hψΩ
    have hs := closure_support_star1_subset g o ψ
    have h := (hweak (metricHodgeStarOneForm g o ψ)
      (hψc.of_isClosed_subset isClosed_closure hs) (hs.trans hψΩ)).neg
    rw [neg_zero] at h
    refine h.congr (fun n => ?_)
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall (fun x => (hpt n ψ x).symm))
  obtain ⟨U', hU', hpU', v, hv⟩ := seqRegular_one g o Ω hΩ p hp β hβc hβ hweakβ
  refine ⟨U', hU', hpU', -metricHodgeStarOneForm g o v, fun χ hχc hχU => ?_⟩
  have hs := closure_support_star3_subset g o χ
  have h := hv (metricHodgeStarThreeForm g o χ) (hχc.of_isClosed_subset isClosed_closure hs)
    (hs.trans hχU)
  have hl : ∀ n, ∫ x, metricExteriorInnerAt g x (β n x) (metricHodgeStarThreeForm g o χ x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g =
      ∫ x, metricExteriorInnerAt g x (α n x) (χ x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g := fun n =>
    integral_congr_ae (Eventually.of_forall (fun x =>
      metricExteriorInnerAt_hodgeStarThreeForm g o (α n) χ x))
  have hr : ∫ x, metricExteriorInnerAt g x (v x) (metricHodgeStarThreeForm g o χ x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g =
      ∫ x, metricExteriorInnerAt g x ((-metricHodgeStarOneForm g o v) x) (χ x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g := by
    refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
    show metricExteriorInnerAt g x (v x) (metricHodgeStarThreeForm g o χ x) =
      metricExteriorInnerAt g x ((-metricHodgeStarOneForm g o v) x) (χ x)
    rw [← metricExteriorInnerAt_hodgeStarOneForm g o v (metricHodgeStarThreeForm g o χ) x,
      metricHodgeStarOneForm_threeForm]
    simp only [DifferentialForm.neg_apply, metricExteriorInnerAt_smul_left, mei_smul_right]
  rw [← hr]
  exact h.congr hl

/-- **Sequence-level regularity for `Δ₄`**, from `Δ₀` by `⋆` conjugation. -/
theorem seqRegular_four (g : SmoothRiemannianMetric 𝓘₄ U) (o : ManifoldOrientation 𝓘₄ U 4) :
    SeqRegular g (metricHodgeLaplacianFourForm g o) := by
  intro Ω hΩ p hp α hαc hα hweak
  let β : ℕ → DifferentialForm 𝓘₄ U 0 := fun n => metricHodgeStarFourForm g o (α n)
  have hβc : ∀ n, IsCompact (closure {x | β n x ≠ 0}) := fun n =>
    (hαc n).of_isClosed_subset isClosed_closure (closure_support_star4_subset g o (α n))
  have hβ : ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k ≥ n₀,
      ∫ x, metricExteriorInnerAt g x ((β n - β k) x) ((β n - β k) x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g ≤ ε := by
    intro ε hε
    obtain ⟨n₀, h⟩ := hα ε hε
    refine ⟨n₀, fun n hn k hk => le_of_eq_of_le ?_ (h n hn k hk)⟩
    have heq : β n - β k = metricHodgeStarFourForm g o (α n - α k) := by
      simp only [β, map_sub]
    rw [heq]
    exact integral_congr_ae (Eventually.of_forall (fun x =>
      metricExteriorInnerAt_hodgeStarFourForm g o _ _ x))
  have hpt : ∀ n (ψ : DifferentialForm 𝓘₄ U 0) (x : U),
      metricExteriorInnerAt g x (β n x) (metricHodgeLaplacianZeroForm g o ψ x) =
        metricExteriorInnerAt g x (α n x)
          (metricHodgeLaplacianFourForm g o (metricHodgeStarZeroForm4 g o ψ) x) := by
    intro n ψ x
    rw [metricHodgeLaplacianFourForm_hodgeStarZeroForm4,
      ← metricExteriorInnerAt_hodgeStarZeroForm4 g o (β n) (metricHodgeLaplacianZeroForm g o ψ) x]
    simp only [β, metricHodgeStarZeroForm4_fourForm]
  have hweakβ : ∀ ψ : DifferentialForm 𝓘₄ U 0, IsCompact (closure {x | ψ x ≠ 0}) →
      closure {x | ψ x ≠ 0} ⊆ Ω →
      Tendsto (fun n => ∫ x, metricExteriorInnerAt g x (β n x) (metricHodgeLaplacianZeroForm g o ψ x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g) atTop (𝓝 0) := by
    intro ψ hψc hψΩ
    have hs := closure_support_star0_subset g o ψ
    refine (hweak (metricHodgeStarZeroForm4 g o ψ)
      (hψc.of_isClosed_subset isClosed_closure hs) (hs.trans hψΩ)).congr (fun n => ?_)
    exact integral_congr_ae (Eventually.of_forall (fun x => (hpt n ψ x).symm))
  obtain ⟨U', hU', hpU', v, hv⟩ := seqRegular_zero g o Ω hΩ p hp β hβc hβ hweakβ
  refine ⟨U', hU', hpU', metricHodgeStarZeroForm4 g o v, fun χ hχc hχU => ?_⟩
  have hs := closure_support_star4_subset g o χ
  have h := hv (metricHodgeStarFourForm g o χ) (hχc.of_isClosed_subset isClosed_closure hs)
    (hs.trans hχU)
  have hl : ∀ n, ∫ x, metricExteriorInnerAt g x (β n x) (metricHodgeStarFourForm g o χ x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g =
      ∫ x, metricExteriorInnerAt g x (α n x) (χ x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g := fun n =>
    integral_congr_ae (Eventually.of_forall (fun x =>
      metricExteriorInnerAt_hodgeStarFourForm g o (α n) χ x))
  have hr : ∫ x, metricExteriorInnerAt g x (v x) (metricHodgeStarFourForm g o χ x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g =
      ∫ x, metricExteriorInnerAt g x (metricHodgeStarZeroForm4 g o v x) (χ x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g := by
    refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
    show metricExteriorInnerAt g x (v x) (metricHodgeStarFourForm g o χ x) =
      metricExteriorInnerAt g x (metricHodgeStarZeroForm4 g o v x) (χ x)
    rw [← metricExteriorInnerAt_hodgeStarZeroForm4 g o v (metricHodgeStarFourForm g o χ) x,
      metricHodgeStarZeroForm4_fourForm]
  rw [← hr]
  exact h.congr hl

end Star

end EllReg

end IndexTheory
