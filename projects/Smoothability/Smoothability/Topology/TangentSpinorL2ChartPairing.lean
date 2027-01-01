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
public import Mathlib.MeasureTheory.Function.Holder

/-! # Actual chart pairing on the original completed L2 -/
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
local instance completedPairingAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance completedPairingSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance completedPairingBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance completedPairingVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance completedPairingSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance completedPairingMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- The bounded original L2 coordinate map preserves the ACTUAL global pairing
against every original native section supported in the chosen chart set. Both
integrability and the completed identity are derived, without H1 regularity of
the second input or any choice of its global pointwise representative. -/
theorem exists_spinorL2_coordinateLocalization_with_pairing (a b : M) (K : Set M)
    (hK : IsCompact K) (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (t : Set M)
    (ht : MeasurableSet t) (htK : t ⊆ K) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let μ := (Module.finBasis ℝ F).addHaar.restrict ((extChartAt I a) '' t)
    ∃ A : s.SpinorL2 →L[ℝ] Lp S 2 μ,
      (∀ ζ : s.SmoothSpinorL2, A (s.spinorL2Embedding ζ) =ᵐ[μ]
        (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.toSpinorSection ζ x)) ∘ (extChartAt I a).symm) ∧
      ∀ ψ : s.SmoothSpinorL2, (∀ x, x ∉ t → s.toSpinorSection ψ x = 0) →
      ∀ v : s.SpinorL2,
        Integrable (fun y =>
          (chartVolumeDensity (I := I) a ((extChartAt I a).symm y) : ℂ) *
            spinorHermitian
              ((s.spinorConnectionChart b).continuousLinearMapAt ℝ ((extChartAt I a).symm y)
                (s.toSpinorSection ψ ((extChartAt I a).symm y))) (A v y)) μ ∧
        inner ℂ (s.spinorL2Embedding ψ) v = ∫ y,
          (chartVolumeDensity (I := I) a ((extChartAt I a).symm y) : ℂ) *
            spinorHermitian
              ((s.spinorConnectionChart b).continuousLinearMapAt ℝ ((extChartAt I a).symm y)
                (s.toSpinorSection ψ ((extChartAt I a).symm y))) (A v y) ∂μ := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle F (TangentSpace I : M → Type) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let χ := extChartAt I a
  let μ := (Module.finBasis ℝ F).addHaar.restrict (χ '' t)
  let δ := fun y => chartVolumeDensity (I := I) a (χ.symm y)
  let q := fun (ψ : s.SmoothSpinorL2) y =>
    (s.spinorConnectionChart b).continuousLinearMapAt ℝ (χ.symm y)
      (s.toSpinorSection ψ (χ.symm y))
  have hU : χ '' t ⊆ χ '' K := image_mono htK
  obtain ⟨A, hA⟩ := s.exists_spinorL2_coordinateLocalization a b K hK ha hb (χ '' t) hU
  refine ⟨A, hA, fun ψ hψ => ?_⟩
  let k := fun y => δ y • q ψ y
  have hk : MemLp k 2 μ := s.memLp_two_density_spinorCoordinates a b K hK ha hb
    (χ '' t) hU ψ
  let B := spinorHermitianRealCLM
  let Λ : s.SpinorL2 →L[ℝ] ℂ := (B.lpPairing μ 2 2 (hk.toLp k)).comp A
  have hpoint (y : F) (z : S) : B (k y) z = (δ y : ℂ) * spinorHermitian (q ψ y) z := by
    change B (δ y • q ψ y) z = _
    rw [map_smul, smul_apply]
    change δ y • spinorHermitian (q ψ y) z = _
    exact Complex.real_smul
  have hint (v : s.SpinorL2) :
      Integrable (fun y => (δ y : ℂ) * spinorHermitian (q ψ y) (A v y)) μ := by
    have h := memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 hk (Lp.memLp (A v)))
    simpa only [hpoint] using h
  have hΛ (v : s.SpinorL2) :
      Λ v = ∫ y, (δ y : ℂ) * spinorHermitian (q ψ y) (A v y) ∂μ := by
    change B.lpPairing μ 2 2 (hk.toLp k) (A v) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hk.coeFn_toLp] with y hy
    rw [hy, hpoint]
  have hs : t ⊆ (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using htK.trans ha
  have hsχ : t ⊆ χ.source := by
    simpa only [χ, extChartAt_source] using hs
  have him : MeasurableSet (χ '' t) := ht.image_extChartAt a hsχ
  have hn (ζ : s.SmoothSpinorL2) :
      inner ℂ (s.spinorL2Embedding ψ) (s.spinorL2Embedding ζ) = Λ (s.spinorL2Embedding ζ) := by
    let g := fun x => s.spinorHermitianFiber x (s.toSpinorSection ψ x) (s.toSpinorSection ζ x)
    have hg : Continuous g := (s.contMDiff_spinorHermitianFiber _ _
      (s.toSpinorSection ψ).contMDiff (s.toSpinorSection ζ).contMDiff).continuous
    have hgi : Integrable g (riemannianVolume I M) :=
      s.integrable_spinorHermitianFiber _ _
        (s.toSpinorSection ψ).contMDiff (s.toSpinorSection ζ).contMDiff
    have hglobal : (∫ x, g x ∂riemannianVolume I M) =
        ∫ x in t, g x ∂riemannianVolume I M := by
      apply (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
      intro x hx
      simp only [g, hψ x hx, map_zero, LinearMap.zero_apply]
    have hchart := (integrableOn_and_setIntegral_riemannianVolume_chart_complex a ht hs
      g hg hgi.integrableOn).2
    rw [s.inner_spinorL2Embedding, hΛ]
    change (∫ x, g x ∂riemannianVolume I M) = _
    rw [hglobal, hchart]
    apply integral_congr_ae
    filter_upwards [hA ζ, ae_restrict_mem him] with y hy hyt
    obtain ⟨x, hx, rfl⟩ := hyt
    have hinv := χ.left_inv (hsχ hx)
    have hbc := hb (htK hx)
    rw [hy]
    change (δ (χ x) : ℂ) * g (χ.symm (χ x)) =
      (δ (χ x) : ℂ) * spinorHermitian (q ψ (χ x)) (q ζ (χ x))
    congr 1
    dsimp only [g, q]
    rw [hinv]
    rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hbc,
      Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hbc]
    exact (s.spinorHermitianFiber_connectionChart b x hbc _ _).symm
  have hall : (fun v => inner ℂ (s.spinorL2Embedding ψ) v) = Λ :=
    s.denseRange_spinorL2Embedding.equalizer
      (continuous_const.inner continuous_id) Λ.continuous (funext hn)
  intro v
  exact ⟨hint v, (congrFun hall v).trans (hΛ v)⟩

end Smoothability.TangentSpinLift
