/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentDiracChartDensityRegularity
public import Smoothability.Topology.TangentDiracChartFormalTranspose
public import Smoothability.Topology.TangentDiracChartGreen
public import Smoothability.Topology.TangentDiracChartSupport
public import Smoothability.LinearAlgebra.SpinorHermitianTestUniqueness

/-! # Actual density transport from original Green and genuine local IBP -/
public section
noncomputable section
open Bundle TauCeti Module Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [BoundarylessManifold I M] (s : TangentSpinLift I M)
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- The formal transpose transports the ACTUAL metric density and ORIGINAL
Dirac expression on compact model tests. This identity is derived from actual
Green, local IBP and test uniqueness, not supplied as coefficient data. -/
theorem spinorDiracChartFormalTranspose_density (a b : M) (β : Basis (Fin 4) ℝ F)
    (K : Set M) (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (Ω : TopologicalSpace.Opens F)
    (hΩK : (Ω : Set F) ⊆ (extChartAt I a) '' K)
    (hΩ : (Ω : Set F) ⊆ interior (extChartAt I a).target)
    (θ : F → S) (hθ : ContDiff ℝ ∞ θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ω) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let δ := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y)
    Set.EqOn (s.spinorDiracChartFormalTranspose a b β (fun y => δ y • θ y))
      (fun y => δ y • s.spinorDiracChartOperator a b θ y) Ω := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let χ := extChartAt I a
  let ν := (Module.finBasis ℝ F).addHaar
  let δ := fun y => chartVolumeDensity (I := I) a (χ.symm y)
  let w := fun y => δ y • θ y
  let q := s.spinorDiracChartFormalTranspose a b β w
  let p := fun y => δ y • s.spinorDiracChartOperator a b θ y
  have hbΩ : ∀ y ∈ (Ω : Set F), χ.symm y ∈ s.smoothFrameLiftCover.cover b := by
    intro y hy
    rcases hΩK hy with ⟨x, hx, rfl⟩
    have hxs : x ∈ χ.source := by
      simpa only [χ, extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha hx
    rw [χ.left_inv hxs]
    exact hb hx
  have hδ : ContDiffOn ℝ ∞ δ Ω := s.contDiffOn_originalDiracChartDensity a Ω hΩ
  have hw : ContDiffOn ℝ ∞ w Ω := hδ.smul hθ.contDiffOn
  have hq : ContDiffOn ℝ ∞ q Ω :=
    s.contDiffOn_spinorDiracChartFormalTranspose a b β Ω Ω.isOpen hΩ hbΩ w hw
  have hp : ContDiffOn ℝ ∞ p Ω := hδ.smul
    (s.contDiffOn_spinorDiracChartOperator a b Ω Ω.isOpen hΩ hbΩ θ hθ.contDiffOn)
  have hsmul (r : ℝ) (u v : S) :
      spinorHermitian u (r • v) = (r : ℂ) * spinorHermitian u v := by
    change spinorHermitianRealCLM u (r • v) = _
    rw [map_smul]
    exact Complex.real_smul
  have hzero : Set.EqOn (fun y => q y - p y) 0 Ω := by
    apply eqOn_zero_of_integral_spinorHermitian_tests ν Ω Ω.isOpen
      (fun y => q y - p y) (hq.continuousOn.sub hp.continuousOn)
    intro φ hφ hcφ hsφ
    have hibp := s.integrable_and_integral_spinorDiracChartOperator_transpose ν a b β
      Ω Ω.isOpen hΩ hbΩ φ w hφ hcφ hsφ (hw.of_le (by simp))
    have hgreen := s.integral_spinorDiracChartOperator_green_on a b K hK ha hb Ω hΩK hΩ
      φ θ hφ hθ hcφ hcθ hsφ hsθ
    let f₁ := fun y => (δ y : ℂ) * spinorHermitian
      (s.spinorDiracChartOperator a b φ y) (θ y)
    let f₂ := fun y => (δ y : ℂ) * spinorHermitian
      (φ y) (s.spinorDiracChartOperator a b θ y)
    have hz₁ (y : F) (hy : y ∉ (Ω : Set F)) : f₁ y = 0 := by
      have hz := s.spinorDiracChartOperator_eq_zero_of_notMem_tsupport a b φ
        (fun ht => hy (hsφ ht))
      simp only [f₁, hz, map_zero, LinearMap.zero_apply, mul_zero]
    have hz₂ (y : F) (hy : y ∉ (Ω : Set F)) : f₂ y = 0 := by
      have hz := image_eq_zero_of_notMem_tsupport (fun ht => hy (hsφ ht))
      simp only [f₂, hz, map_zero, LinearMap.zero_apply, mul_zero]
    have hi₂ : IntegrableOn f₂ Ω ν := hgreen.2.1
    have hg₂ : Integrable f₂ ν := hi₂.integrable_of_forall_notMem_eq_zero hz₂
    have hfull : (∫ y, f₁ y ∂ν) = ∫ y, f₂ y ∂ν := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz₁,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hz₂]
      exact hgreen.2.2
    have hright : Integrable (fun y => spinorHermitian (φ y) (p y)) ν := by
      apply hg₂.congr
      exact Filter.Eventually.of_forall fun y => (hsmul (δ y) (φ y)
        (s.spinorDiracChartOperator a b θ y)).symm
    have heq : (∫ y, spinorHermitian (φ y) (q y) ∂ν) =
        ∫ y, spinorHermitian (φ y) (p y) ∂ν := by
      calc
        _ = ∫ y, spinorHermitian (s.spinorDiracChartOperator a b φ y) (w y) ∂ν :=
          hibp.2.2.symm
        _ = ∫ y, f₁ y ∂ν := integral_congr_ae (Filter.Eventually.of_forall fun y =>
          hsmul (δ y) (s.spinorDiracChartOperator a b φ y) (θ y))
        _ = ∫ y, f₂ y ∂ν := hfull
        _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun y =>
          (hsmul (δ y) (φ y) (s.spinorDiracChartOperator a b θ y)).symm)
    simp only [map_sub]
    rw [integral_sub hibp.2.1 hright, heq, sub_self]
  change Set.EqOn q p Ω
  intro y hy
  exact sub_eq_zero.mp (hzero hy)

end Smoothability.TangentSpinLift
