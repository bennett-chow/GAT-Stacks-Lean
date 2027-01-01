/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorL2Localization
public import Smoothability.Topology.TangentSpinorWeightedCoordinateLp
public import Smoothability.LinearAlgebra.SpinorHermitianPairing
public import Smoothability.Topology.RiemannianChartComplexIntegral
public import Smoothability.Topology.TangentSpinorL2ChartPairing
public import Smoothability.Topology.TangentSpinorCoordinateTestDirac
public import Smoothability.Topology.TangentSpinorH1Completion
public import Mathlib.MeasureTheory.Function.Holder

/-! # Actual local Dirac test pairing for the original completed L2 -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory Set
open scoped Manifold ContDiff Topology ENNReal
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (s : TangentSpinLift I M)
local instance diracTestPairingAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance diracTestPairingSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance diracTestPairingBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance diracTestPairingVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance diracTestPairingSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance diracTestPairingMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- Genuine compact model tests give the original Dirac pairing against EVERY
original completed L2 spinor. The test is constructed in the original bundle;
no regularity or pointwise representative of the unknown is assumed. -/
theorem exists_spinorL2_coordinateLocalization_with_dirac_tests (a b : M) (K : Set M)
    (hK : IsCompact K) (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (Ω : TopologicalSpace.Opens F)
    (hΩK : (Ω : Set F) ⊆ (extChartAt I a) '' K)
    (hΩ : (Ω : Set F) ⊆ interior (extChartAt I a).target) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let μ := (Module.finBasis ℝ F).addHaar.restrict Ω
    ∃ A : s.SpinorL2 →L[ℝ] Lp S 2 μ,
      (∀ ζ : s.SmoothSpinorL2, A (s.spinorL2Embedding ζ) =ᵐ[μ]
        (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.toSpinorSection ζ x)) ∘ (extChartAt I a).symm) ∧
      ∀ (φ : F → S), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∃ ψ : s.SmoothSpinorH1,
        (∀ x ∈ (extChartAt I a).source,
          (s.spinorConnectionChart b).continuousLinearMapAt ℝ x (s.toH1SpinorSection ψ x) =
            φ (extChartAt I a x)) ∧
        (∀ x, x ∉ (extChartAt I a).symm '' tsupport φ →
          s.toH1SpinorSection ψ x = 0 ∧ s.spinorDirac (s.toH1SpinorSection ψ) x = 0) ∧
        (∀ y ∈ (Ω : Set F),
          (s.spinorConnectionChart b).continuousLinearMapAt ℝ ((extChartAt I a).symm y)
            (s.spinorDirac (s.toH1SpinorSection ψ) ((extChartAt I a).symm y)) =
              s.spinorDiracChartOperator a b φ y) ∧
        ∀ v : s.SpinorL2,
          Integrable (fun y =>
            (chartVolumeDensity (I := I) a ((extChartAt I a).symm y) : ℂ) *
              spinorHermitian (s.spinorDiracChartOperator a b φ y) (A v y)) μ ∧
          inner ℂ (s.spinorH1Dirac (s.spinorH1Embedding ψ)) v = ∫ y,
            (chartVolumeDensity (I := I) a ((extChartAt I a).symm y) : ℂ) *
              spinorHermitian (s.spinorDiracChartOperator a b φ y) (A v y) ∂μ := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let χ := extChartAt I a
  let t := χ.source ∩ χ ⁻¹' (Ω : Set F)
  have hsource : IsOpen χ.source := by
    simpa only [χ, extChartAt_source] using (chartAt H a).open_source
  have ht : IsOpen t :=
    (continuousOn_extChartAt (I := I) a).isOpen_inter_preimage hsource Ω.isOpen
  have hKs : K ⊆ χ.source := by
    simpa only [χ, extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha
  have htK : t ⊆ K := by
    intro x hx
    obtain ⟨z, hz, he⟩ := hΩK hx.2
    have hxz : x = z := χ.injOn hx.1 (hKs hz) he.symm
    rw [hxz]
    exact hz
  have himage : χ '' t = (Ω : Set F) := by
    apply subset_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    · intro y hy
      have hyt := interior_subset (hΩ hy)
      refine ⟨χ.symm y, ⟨χ.map_target hyt, ?_⟩, χ.right_inv hyt⟩
      change χ (χ.symm y) ∈ Ω
      rw [χ.right_inv hyt]
      exact hy
  have hbase := s.exists_spinorL2_coordinateLocalization_with_pairing a b K hK ha hb
    t ht.measurableSet htK
  dsimp only at hbase
  rw [himage] at hbase
  obtain ⟨A, hA, hp⟩ := hbase
  refine ⟨A, hA, fun φ hφ hc hs => ?_⟩
  have hΩb (y : F) (hy : y ∈ (Ω : Set F)) : χ.symm y ∈ s.smoothFrameLiftCover.cover b := by
    obtain ⟨x, hx, rfl⟩ := hΩK hy
    rw [χ.left_inv (hKs hx)]
    exact hb hx
  obtain ⟨ψ, hψ, hout, hD⟩ := s.exists_spinorSection_of_compact_coordinates_with_dirac
    a b Ω hΩ hΩb φ hφ hc hs
  let Ψ : s.SmoothSpinorH1 := ψ
  have hDsupport (x : M) (hx : x ∉ t) :
      s.toSpinorSection (s.smoothSpinorH1Dirac Ψ) x = 0 := by
    apply (hout x ?_).2
    rintro ⟨y, hy, rfl⟩
    apply hx
    have hyt := interior_subset (hΩ (hs hy))
    refine ⟨χ.map_target hyt, ?_⟩
    change χ (χ.symm y) ∈ Ω
    rw [χ.right_inv hyt]
    exact hs hy
  refine ⟨Ψ, hψ, hout, hD, fun v => ?_⟩
  obtain ⟨hi, he⟩ := hp (s.smoothSpinorH1Dirac Ψ) hDsupport v
  have heq :
      (fun y => (chartVolumeDensity (I := I) a (χ.symm y) : ℂ) *
        spinorHermitian ((s.spinorConnectionChart b).continuousLinearMapAt ℝ (χ.symm y)
          (s.toSpinorSection (s.smoothSpinorH1Dirac Ψ) (χ.symm y))) (A v y)) =ᵐ[
            (Module.finBasis ℝ F).addHaar.restrict Ω]
      (fun y => (chartVolumeDensity (I := I) a (χ.symm y) : ℂ) *
        spinorHermitian (s.spinorDiracChartOperator a b φ y) (A v y)) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    rw [s.smoothSpinorH1Dirac_apply]
    dsimp only [Ψ, toH1SpinorSection]
    rw [hD y hy]
  refine ⟨hi.congr heq, ?_⟩
  rw [s.spinorH1Dirac_embedding]
  exact he.trans (integral_congr_ae heq)

/-- An annihilator of the ORIGINAL native Dirac range satisfies the actual
local weighted test equation, with integrability proved before its zero value.
This supplies a distribution law, not weak-gradient or maximal-domain regularity. -/
theorem exists_spinorL2_coordinateLocalization_annihilator_tests (a b : M) (K : Set M)
    (hK : IsCompact K) (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (Ω : TopologicalSpace.Opens F)
    (hΩK : (Ω : Set F) ⊆ (extChartAt I a) '' K)
    (hΩ : (Ω : Set F) ⊆ interior (extChartAt I a).target) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let μ := (Module.finBasis ℝ F).addHaar.restrict Ω
    ∃ A : s.SpinorL2 →L[ℝ] Lp S 2 μ,
      (∀ ζ : s.SmoothSpinorL2, A (s.spinorL2Embedding ζ) =ᵐ[μ]
        (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.toSpinorSection ζ x)) ∘ (extChartAt I a).symm) ∧
      ∀ v : s.SpinorL2,
        (∀ ψ : s.SmoothSpinorH1, inner ℂ (s.spinorH1Dirac (s.spinorH1Embedding ψ)) v = 0) →
        ∀ (φ : F → S), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          Integrable (fun y =>
            (chartVolumeDensity (I := I) a ((extChartAt I a).symm y) : ℂ) *
              spinorHermitian (s.spinorDiracChartOperator a b φ y) (A v y)) μ ∧
          (∫ y, (chartVolumeDensity (I := I) a ((extChartAt I a).symm y) : ℂ) *
            spinorHermitian (s.spinorDiracChartOperator a b φ y) (A v y) ∂μ) = 0 := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨A, hA, htest⟩ :=
    s.exists_spinorL2_coordinateLocalization_with_dirac_tests a b K hK ha hb Ω hΩK hΩ
  refine ⟨A, hA, fun v hv φ hφ hc hs => ?_⟩
  obtain ⟨ψ, _, _, _, hp⟩ := htest φ hφ hc hs
  obtain ⟨hi, he⟩ := hp v
  exact ⟨hi, he.symm.trans (hv ψ)⟩

end Smoothability.TangentSpinLift
