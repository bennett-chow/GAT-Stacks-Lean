/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.Variation.MetricRicci
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.MFDerivAlongCurve
import DifferentialGeometry.Geometry.Connection.ParallelTransport.AffineReparam

/-!
# Fixed-curve length under a smooth metric family

The Ricci variation corollaries use the evolution equation only at the contact
time. The metric family may therefore be a smooth coefficient extension of a
closed time slab, without extending the Ricci-flow equation outside that slab.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped Topology ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
  (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
  (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
  (hvel : ∀ r, mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ) ≠ 0)
  (a b : ℝ) {t : ℝ} (ht : t ∈ J)

include hJ hg hγ hvel ht
/-- Actual time derivative of fixed-curve length for a smooth metric family. -/
theorem hasDerivAt_arcLength_metricFamily :
    HasDerivAt (fun s => arcLength (g s) γ a b)
      (∫ r in a..b, deriv (fun s => (g s).inner (γ r)
        (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))) t /
          (2 * Real.sqrt ((g t).inner (γ r)
            (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))))) t := by
  let Q := fun p : ℝ × ℝ => (g p.1).inner (γ p.2)
    (mfderiv 𝓘(ℝ, ℝ) I γ p.2 (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ p.2 (1 : ℝ))
  have hQ : ContDiffOn ℝ ∞ Q (J ×ˢ univ) :=
    curveEnergyDensity_contDiffOn_metricFamily g hg
      (fun p : ℝ × ℝ => γ p.2) (hγ.comp contDiff_snd.contMDiff)
  have hQpos (s r : ℝ) : 0 < Q (s,r) :=
    (g s).pos (γ r) _ (hvel r)
  have hF := hQ.sqrt (fun p _ => (hQpos p.1 p.2).ne')
  have hi := Analysis.Calculus.hasDerivAt_paramIntervalIntegral _ hJ isOpen_univ
    (a := a) (b := b) (subset_univ _) ht (hF.of_le (by simp))
  have hd (r : ℝ) : deriv (fun s => Real.sqrt (Q (s,r))) t =
      deriv (fun s => Q (s,r)) t / (2 * Real.sqrt (Q (t,r))) := by
    have hq : DifferentiableAt ℝ (fun s => Q (s,r)) t :=
      ((hQ.contDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ r⟩)).comp t
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    exact (hq.hasDerivAt.sqrt (hQpos t r).ne').deriv
  simp_rw [hd] at hi
  simpa only [arcLength, Q, curveVelocity] using hi
end DifferentialGeometry.Geometry.Riemannian.Variation
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
  (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
  (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
  (hvel : ∀ r, mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ) ≠ 0)
  (a b : ℝ) {t : ℝ} (ht : t ∈ J)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  (hEq : ∀ p (v : TangentSpace I p), deriv (fun s => (g s).inner p v v) t =
    -2 * ricciTensor (g t) p v v)
include hJ hg hγ hvel ht hEq
theorem hasDerivAt_arcLength_of_ricci_equation_at :
    HasDerivAt (fun s => arcLength (g s) γ a b)
      (∫ r in a..b, -ricciTensor (g t) (γ r)
        (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r) /
        Real.sqrt ((g t).inner (γ r)
          (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r))) t := by
  convert hasDerivAt_arcLength_metricFamily g hJ hg γ hγ hvel a b ht using 1
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [hEq]
  dsimp only [curveVelocity]
  ring
end DifferentialGeometry.Geometry.Riemannian.Variation


namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
theorem continuous_ricciTensor_velocity (g : SmoothRiemannianMetric I M)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    Continuous (fun r => ricciTensor g (γ r)
      (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r)) := by
  have hV : Continuous (fun r : ℝ =>
      TotalSpace.mk' E (E := fun y : M => TangentSpace I y) (γ r)
        (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))) := by
    have hv := MFDerivAlongCurve.continuous_tangentMap_unitLift
      (I := I) (M := M) (γ := γ) (n := 1) (by norm_num) (hγ.of_le (by simp))
    simpa only [tangentMap] using hv
  have hRic := (ricciTensor_contMDiff g).continuous.comp hγ.continuous
  have htotal := Continuous.clm_bundle_apply₂ (𝕜 := ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := fun _ : M => ℝ)
    (b := γ) (ψ := fun r => ricciTensor g (γ r))
    (v := fun r => mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))
    (w := fun r => mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) hRic hV hV
  exact (continuous_snd.comp (Trivial.homeomorphProd M ℝ).continuous).comp htotal
end DifferentialGeometry.Geometry.Riemannian.Variation

namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
  (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
  (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
  (hvel : ∀ r, mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ) ≠ 0)
  (a b : ℝ) {t : ℝ} (ht : t ∈ J)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
include hJ hg hγ ht

/-- Actual unit-speed length variation under the super-Ricci contact inequality. -/
theorem deriv_arcLength_ge_ricci_of_unit_super_ricci_at
    (hSR : ∀ p (v : TangentSpace I p), -2 * ricciTensor (g t) p v v ≤
      deriv (fun s => (g s).inner p v v) t)
    (hab : a ≤ b)
    (hunit : ∀ r, (g t).inner (γ r)
      (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r) = 1) :
    -(∫ r in a..b, ricciTensor (g t) (γ r)
      (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r)) ≤
        deriv (fun s => arcLength (g s) γ a b) t := by
  have hv (r : ℝ) : curveVelocity (I := I) γ r ≠ 0 := by
    intro hz
    have h := hunit r
    rw [hz, map_zero] at h
    exact zero_ne_one h
  have hd := hasDerivAt_arcLength_metricFamily g hJ hg γ hγ hv a b ht
  have he := deriv_curveEnergy_ge_ricci g hJ hg ht hSR γ hγ hab
  rw [(hasDerivAt_curveEnergy_metricFamily g hJ hg γ hγ a b ht).deriv] at he
  rw [hd.deriv]
  change -(∫ r in a..b, ricciTensor (g t) (γ r)
    (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r)) ≤
    ∫ r in a..b, deriv (fun s => (g s).inner (γ r)
      (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r)) t /
      (2 * Real.sqrt ((g t).inner (γ r)
        (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r)))
  simp_rw [hunit, Real.sqrt_one, mul_one]
  rw [intervalIntegral.integral_div]
  change -2 * (∫ r in a..b, ricciTensor (g t) (γ r)
      (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r)) ≤
    (∫ r in a..b, deriv (fun s => (g s).inner (γ r)
      (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r)) t) at he
  linarith

/-- A local Ricci upper bound bounds unit-speed length from below under super-Ricci flow. -/
theorem deriv_arcLength_ge_of_unit_ricci_le_of_super_ricci_at
    (hSR : ∀ p (v : TangentSpace I p), -2 * ricciTensor (g t) p v v ≤
      deriv (fun s => (g s).inner p v v) t)
    {K : ℝ} (hab : a ≤ b)
    (hunit : ∀ r, (g t).inner (γ r)
      (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r) = 1)
    (hRic : ∀ r ∈ Icc a b, ricciTensor (g t) (γ r)
      (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r) ≤ K) :
    -K * (b-a) ≤ deriv (fun s => arcLength (g s) γ a b) t := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab
    ((continuous_ricciTensor_velocity (g t) γ hγ).intervalIntegrable a b)
    (intervalIntegrable_const (a := a) (b := b) (c := K)) hRic
  rw [intervalIntegral.integral_const] at hi
  have hd := deriv_arcLength_ge_ricci_of_unit_super_ricci_at g hJ hg γ hγ a b ht
    hSR hab hunit
  simp only [smul_eq_mul] at hi
  nlinarith

variable (hEq : ∀ p (v : TangentSpace I p), deriv (fun s => (g s).inner p v v) t =
    -2 * ricciTensor (g t) p v v)
include hJ hg hγ ht hEq
theorem deriv_arcLength_ge_of_unit_ricci_le {K : ℝ} (hab : a ≤ b)
    (hunit : ∀ r, (g t).inner (γ r)
      (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r) = 1)
    (hRic : ∀ r ∈ Icc a b, ricciTensor (g t) (γ r)
      (curveVelocity (I := I) γ r) (curveVelocity (I := I) γ r) ≤ K) :
    -K * (b-a) ≤ deriv (fun s => arcLength (g s) γ a b) t := by
  exact deriv_arcLength_ge_of_unit_ricci_le_of_super_ricci_at g hJ hg γ hγ a b ht
    (fun p v => (hEq p v).ge) hab hunit hRic
end DifferentialGeometry.Geometry.Riemannian.Variation
