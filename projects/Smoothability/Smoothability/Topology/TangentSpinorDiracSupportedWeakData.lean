/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorDiracWeakEquation
public import Smoothability.Topology.TangentDiracWeakCutoff

/-! # Supported weak graph data of original Dirac annihilators -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory Module Set
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (s : TangentSpinLift I M)
local instance cutoffDiracAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance cutoffDiracSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance cutoffDiracBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance cutoffDiracVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance cutoffDiracSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance cutoffDiracMem (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- ONE original localization, chosen before unknowns and cutoffs, produces
whole-Haar supported weak graph data for every ORIGINAL Dirac annihilator.
Both the localized input and its generally nonzero forcing are derived. -/
theorem exists_spinorL2_coordinateLocalization_annihilator_cutoff
    (a b : M) (β : Basis (Fin 4) ℝ F) (K : Set M) (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (Ω : TopologicalSpace.Opens F)
    (hΩK : (Ω : Set F) ⊆ (extChartAt I a) '' K)
    (hΩ : (Ω : Set F) ⊆ interior (extChartAt I a).target) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let ν := (Module.finBasis ℝ F).addHaar
    let C := fun j y => (s.spinorDiracChartPrincipalCoefficient a b β j y).restrictScalars ℝ
    let Z := fun y => (s.spinorDiracChartTransposeZeroCoefficient a b β y).restrictScalars ℝ
    ∃ A : s.SpinorL2 →L[ℝ] Lp S 2 (ν.restrict Ω),
      (∀ ζ : s.SmoothSpinorL2, A (s.spinorL2Embedding ζ) =ᵐ[ν.restrict Ω]
        (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.toSpinorSection ζ x)) ∘ (extChartAt I a).symm) ∧
      ∀ v : s.SpinorL2,
        (∀ ψ : s.SmoothSpinorH1, inner ℂ (s.spinorH1Dirac (s.spinorH1Embedding ψ)) v = 0) →
        ∀ χ : F → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
        let w := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y) • A v y
        let u := fun y => χ y • w y
        let f := fun y => ∑ j : Fin 4, fderiv ℝ χ y (β j) • C j y (w y)
        MemLp u 2 ν ∧ MemLp f 2 ν ∧
          (∀ y, y ∉ tsupport χ → u y = 0 ∧ f y = 0) ∧
          ∀ η : F → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
            Integrable (fun y => η y • f y) ν ∧
            (∀ j, Integrable (fun y => fderiv ℝ η y (β j) • C j y (u y)) ν) ∧
            (∀ j, Integrable (fun y => η y • fderiv ℝ (C j) y (β j) (u y)) ν) ∧
            Integrable (fun y => η y • Z y (u y)) ν ∧
            (∫ y, η y • f y ∂ν) =
              -(∑ j : Fin 4, ∫ y, fderiv ℝ η y (β j) • C j y (u y) ∂ν) -
                (∑ j : Fin 4, ∫ y, η y • fderiv ℝ (C j) y (β j) (u y) ∂ν) +
                  ∫ y, η y • Z y (u y) ∂ν := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let ν := (Module.finBasis ℝ F).addHaar
  obtain ⟨A, hA, hweak⟩ :=
    s.exists_spinorL2_coordinateLocalization_annihilator_weakEquation a b β K hK ha hb Ω hΩK hΩ
  refine ⟨A, hA, fun v hv χ hχ hc hs => ?_⟩
  let w := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y) • A v y
  obtain ⟨hw, hlocal⟩ := hweak v hv
  have hbΩ (y : F) (hy : y ∈ (Ω : Set F)) :
      (extChartAt I a).symm y ∈ s.smoothFrameLiftCover.cover b := by
    obtain ⟨x, hx, rfl⟩ := hΩK hy
    have hxs : x ∈ (extChartAt I a).source := by
      simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha hx
    rw [(extChartAt I a).left_inv hxs]
    exact hb hx
  exact s.spinorDiracChart_weak_cutoff ν a b β Ω Ω.isOpen hΩ hbΩ w hw χ hχ hc hs
    (fun η hη hcη hsη => (hlocal η hη hcη hsη).2.2.2)

end Smoothability.TangentSpinLift
