/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorCoordinateIntegral
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Original L2 energy controlled by actual coordinate values -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory Set
open scoped Manifold ContDiff ENNReal
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  (s : TangentSpinLift I M)
local instance reconstructionBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance reconstructionVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance reconstructionMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- One upper density bound reconstructs the original intrinsic L2 energy
on every measurable subset of the compact chart, with the literal pushed Haar.
The estimate even holds for arbitrary raw sections and extended integrals. -/
theorem exists_compact_chart_spinorL2_reconstruction (a b : M) (K : Set M)
    (hK : IsCompact K) (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (L : F ≃L[ℝ] E) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : Set M, MeasurableSet U → U ⊆ K →
      ∀ ψ : ∀ x, s.spinorCore.Fiber x,
      (∫⁻ x in U, ENNReal.ofReal ((s.spinorHermitianFiber x (ψ x) (ψ x)).re)
        ∂s.metricVolume) ≤ ENNReal.ofReal C *
        ∫⁻ y in L '' ((extChartAt I a) '' U),
          ENNReal.ofReal (‖(s.spinorConnectionChart b).continuousLinearMapAt ℝ
            ((extChartAt I a).symm (L.symm y)) (ψ ((extChartAt I a).symm (L.symm y)))‖ ^ 2)
          ∂((Module.finBasis ℝ F).addHaar.map L) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle F (TangentSpace I : M → Type) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨_, B, _, hB, hδ⟩ := exists_compact_chartVolumeDensity_bounds a hK ha
  refine ⟨4 * B, by positivity, fun U hU hUK ψ => ?_⟩
  let χ := extChartAt I a
  let q := fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x (ψ x)
  let e : F ≃ᵐ E := L.toHomeomorph.toMeasurableEquiv
  have hs : U ⊆ (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hUK.trans ha
  have hsχ : U ⊆ χ.source := by simpa only [χ, extChartAt_source] using hs
  have himage := hU.image_extChartAt a hsχ
  have hmap : ((Module.finBasis ℝ F).addHaar.map L).restrict (L '' (χ '' U)) =
      ((Module.finBasis ℝ F).addHaar.restrict (χ '' U)).map e := by
    change (((Module.finBasis ℝ F).addHaar).map e).restrict (e '' (χ '' U)) = _
    rw [e.restrict_map, e.injective.preimage_image]
  rw [hmap, lintegral_map_equiv]
  simp only [e, Homeomorph.toMeasurableEquiv_coe,
    ContinuousLinearEquiv.coe_toHomeomorph]
  have hchart := setLIntegral_riemannianVolume_of_subset (I := I) hs hU
    (fun x => ENNReal.ofReal ((s.spinorHermitianFiber x (ψ x) (ψ x)).re))
  change (∫⁻ x in U, _ ∂s.metricVolume) = _ at hchart
  rw [hchart, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' himage
  rintro _ ⟨x, hx, rfl⟩
  rw [L.symm_apply_apply, χ.left_inv (hsχ hx)]
  have hH : spinorHermitian (q x) (q x) = s.spinorHermitianFiber x (ψ x) (ψ x) := by
    dsimp only [q]
    rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
      (s.spinorConnectionChart b) (hb (hUK hx))]
    exact s.spinorHermitianFiber_connectionChart b x (hb (hUK hx)) _ _
  have hq := spinorHermitian_self_le_four_norm_sq (q x)
  rw [hH] at hq
  have hpoint : chartVolumeDensity (I := I) a x *
      (s.spinorHermitianFiber x (ψ x) (ψ x)).re ≤ (4 * B) * ‖q x‖ ^ 2 := by
    calc
      _ ≤ chartVolumeDensity (I := I) a x * (4 * ‖q x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hq (chartVolumeDensity_nonneg a x)
      _ ≤ B * (4 * ‖q x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (hδ x (hUK hx)).2 (by positivity)
      _ = _ := by ring
  rw [← ENNReal.ofReal_mul (chartVolumeDensity_nonneg a x),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * B)]
  exact ENNReal.ofReal_le_ofReal hpoint

end Smoothability.TangentSpinLift
