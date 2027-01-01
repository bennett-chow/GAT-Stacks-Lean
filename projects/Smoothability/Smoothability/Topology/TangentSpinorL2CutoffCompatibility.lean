/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorL2Multiplier
public import Mathlib.MeasureTheory.Function.Holder

/-! # Completed original cutoff multiplication retains actual chart coordinates -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (s : TangentSpinLift I M)
local instance cutoffCompatibilityBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance cutoffCompatibilityVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance cutoffCompatibilityMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- The SAME native-compatible localization intertwines actual completed
multiplication with the literal scalar product on its original L2 coordinates.
Only the scalar chart formula is an input; compatibility for completed spinors
is derived by bounded multiplication and original native density. -/
theorem spinorL2SmoothMul_localization_ae
    (a b : M) (Ω : TopologicalSpace.Opens F)
    (κ : M → ℝ) (hκ : ContMDiff I 𝓘(ℝ, ℝ) ∞ κ)
    (χ : F → ℝ) (hχ : Continuous χ) (hcχ : HasCompactSupport χ)
    (hκχ : ∀ y ∈ (Ω : Set F), κ ((extChartAt I a).symm y) = χ y) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let ν := (Module.finBasis ℝ F).addHaar
    ∀ A : s.SpinorL2 →L[ℝ] Lp S 2 (ν.restrict Ω),
      (∀ ψ : s.SmoothSpinorL2, A (s.spinorL2Embedding ψ) =ᵐ[ν.restrict Ω]
        (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.toSpinorSection ψ x)) ∘ (extChartAt I a).symm) →
      ∀ v : s.SpinorL2,
        A (s.spinorL2SmoothMul κ hκ v) =ᵐ[ν.restrict Ω] fun y => χ y • A v y := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let ν := (Module.finBasis ℝ F).addHaar
  dsimp only
  intro A hA
  let μ := ν.restrict Ω
  have hmχ : MemLp χ ⊤ μ := by
    obtain ⟨B, hB⟩ := hχ.bounded_above_of_compact_support hcχ
    exact memLp_top_of_bound hχ.aestronglyMeasurable B
      (Eventually.of_forall hB)
  let B := ContinuousLinearMap.lsmul ℝ ℝ (E := S)
  let Q : Lp S 2 μ →L[ℝ] Lp S 2 μ := (B.holderL μ ⊤ 2 2) (hmχ.toLp χ)
  have hQ (v : Lp S 2 μ) : Q v =ᵐ[μ] fun y => χ y • v y := by
    have h := ContinuousLinearMap.coeFn_holder (r := 2) B (hmχ.toLp χ) v
    filter_upwards [h, hmχ.coeFn_toLp] with y hy hχy
    exact hy.trans (by rw [hχy]; rfl)
  let T := (s.spinorL2SmoothMul κ hκ).restrictScalars ℝ
  have he : A.comp T = Q.comp A := by
    apply ContinuousLinearMap.ext
    intro v
    refine s.denseRange_spinorL2Embedding.induction_on v
      (isClosed_eq (A.comp T).continuous (Q.comp A).continuous) ?_
    intro ψ
    change A (s.spinorL2SmoothMul κ hκ (s.spinorL2Embedding ψ)) = Q (A (s.spinorL2Embedding ψ))
    rw [s.spinorL2SmoothMul_embedding]
    apply Lp.ext
    filter_upwards [hA (s.smoothSpinorL2Mul κ hκ ψ), hA ψ,
      hQ (A (s.spinorL2Embedding ψ)), ae_restrict_mem Ω.isOpen.measurableSet]
      with y hm hp hq hy
    rw [hm, hq, hp]
    change (s.spinorConnectionChart b).continuousLinearMapAt ℝ ((extChartAt I a).symm y)
      (κ ((extChartAt I a).symm y) • s.toSpinorSection ψ ((extChartAt I a).symm y)) =
        χ y • (s.spinorConnectionChart b).continuousLinearMapAt ℝ ((extChartAt I a).symm y)
          (s.toSpinorSection ψ ((extChartAt I a).symm y))
    rw [map_smul, hκχ y hy]
  intro v
  have hv : A (s.spinorL2SmoothMul κ hκ v) = Q (A v) :=
    congrArg (fun f : s.SpinorL2 →L[ℝ] Lp S 2 μ => f v) he
  rw [hv]
  exact hQ (A v)

end Smoothability.TangentSpinLift
