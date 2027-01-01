/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.WeakMaurerCartan
import RicciFlow.Analysis.Convolution.BilinearMollification

/-! # The actual full Maurer–Cartan defect of mollified weak forms -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 5
open Filter MeasureTheory Set
open scoped Topology Convolution Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The actual Maurer–Cartan defect as a continuous bilinear operator, with the
original model norm and the actual Fréchet derivative of the coefficient form. -/
def maurerCartanDefectMap (omega : P → P →L[ℝ] E) (x : P) : P →L[ℝ] P →L[ℝ] E :=
  fderiv ℝ omega x - (fderiv ℝ omega x).flip +
    (tangentBracket (I := I) (G := G)).bilinearComp (omega x) (omega x)

@[simp] theorem maurerCartanDefectMap_apply (omega : P → P →L[ℝ] E) (x u v : P) :
    maurerCartanDefectMap (I := I) (G := G) omega x u v =
      maurerCartanDefect (I := I) (G := G) omega x u v := rfl

variable [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  {μ : Measure P} [μ.IsAddHaarMeasure]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The actual full defect operator equals the bilinear mollification commutator. -/
theorem maurerCartanDefectMap_convolution_of_weak
    {omega : P → P →L[ℝ] E} (homega : Continuous omega) {U : Set P}
    (hweak : HasWeakMaurerCartanEquationOn (I := I) (G := G) omega U μ)
    {κ : P → ℝ} (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (x : P)
    (hsupport : ∀ y, x - y ∈ tsupport κ → y ∈ U) :
    maurerCartanDefectMap (I := I) (G := G)
        (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x =
      (tangentBracket (I := I) (G := G)).bilinearComp
        ((κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x)
        ((κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x) -
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
        (fun y => (tangentBracket (I := I) (G := G)).bilinearComp (omega y) (omega y))) x := by
  let B := tangentBracket (I := I) (G := G)
  let q : P → P →L[ℝ] P →L[ℝ] E := fun y => B.bilinearComp (omega y) (omega y)
  have hq : Continuous q := B.continuous_bilinearComp_diagonal.comp homega
  ext u v
  change maurerCartanDefect (I := I) (G := G)
    (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x u v =
    B ((κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x u)
      ((κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x v) -
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] q) x u v
  rw [maurerCartanDefect_convolution_of_weak homega.locallyIntegrable hweak hκ hc x u v hsupport]
  congr 1
  rw [convolution_clm_apply hκ.continuous hc hq.locallyIntegrable x u,
    convolution_clm_apply hκ.continuous hc
      (hq.clm_apply continuous_const).locallyIntegrable x v]
  rfl

/-- Smooth mollifications of a continuous compactly supported weak MC form have
actual defects tending uniformly to zero in the full bilinear operator norm on
any compact region whose translated kernels remain inside the weak domain. -/
theorem tendstoUniformlyOn_maurerCartanDefectMap_normed_convolution
    {omega : P → P →L[ℝ] E} (homega : Continuous omega) (hc : HasCompactSupport omega)
    {U : Set P} (hweak : HasWeakMaurerCartanEquationOn (I := I) (G := G) omega U μ)
    {ι : Type*} {l : Filter ι} {φ : ι → ContDiffBump (0 : P)}
    (hr : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) {K : Set P} (hK : IsCompact K)
    (hsupport : ∀ i, ∀ x ∈ K, ∀ y, x - y ∈ tsupport ((φ i).normed μ) → y ∈ U) :
    TendstoUniformlyOn
      (fun i => maurerCartanDefectMap (I := I) (G := G)
        ((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega))
      (fun _ => 0) l K := by
  have h := ContDiffBump.tendstoUniformlyOn_bilinear_commutator
    (μ := μ) (tangentBracket (I := I) (G := G)) homega hc hr hK
  apply h.congr
  exact Eventually.of_forall fun i x hx =>
    (maurerCartanDefectMap_convolution_of_weak homega hweak (φ i).contDiff_normed
      (φ i).hasCompactSupport_normed x (hsupport i x hx)).symm

end LieGroup
