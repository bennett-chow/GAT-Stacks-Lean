import Continuation.DiracHigherAmplitude.RadialDomain
import Continuation.DiracHigherAmplitude.TransportedIntegral

/-! The intrinsic radial transport integral in the original spinor bundle. -/

noncomputable section

open Bundle MeasureTheory Set IndexTheory.Index TauCeti.Manifold
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

private local instance intrinsicSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance intrinsicSpinorRealSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance intrinsicSpinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance intrinsicSpinorTower (x : M) :
    IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) := inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance intrinsicSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance intrinsicSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance intrinsicSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance intrinsicSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The literal original radial pullback integral, followed by the supplied forward map. -/
def spinorRadialTransportIntegral (ρ : ℝ) (k : ℕ)
    (A F : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (q : M × M) : s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2 :=
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let γ : ℝ → M := fun r => riemannianExp I M q.1
    (r • riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)
  (A q).comp (∫ r in (0 : ℝ)..1, (r ^ k •
    ((A (q.1, γ r)).inverse.comp (F (q.1, γ r))) :
      s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.1))

/-- The intrinsic integral equals its literal expression in every retained original chart. -/
theorem spinorRadialTransportIntegral_eq_framed (c : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (a : M) (ρ : ℝ) (χ : OpenPartialHomeomorph (M × E4) (M × M)),
      χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ) →
      (∀ p, χ p = (p.1, riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      (∀ q ∈ χ.target, IsNormalDomain I M q.1 (Metric.ball 0 (8 * ρ))) →
      ∀ (k : ℕ)
        (A F : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2),
      ∀ p ∈ χ.source,
        spinorRadialTransportIntegral s ρ k A F (p.1, (χ p).2) =
          (A (p.1, (χ p).2)).comp (radialIntegral k
            (fun v => (A (p.1, (χ (p.1, v)).2)).inverse.comp
              (F (p.1, (χ (p.1, v)).2))) p.2) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro a ρ χ hs hf hn k A F p hp
  unfold spinorRadialTransportIntegral radialIntegral
  dsimp only
  apply congrArg (A (p.1, (χ p).2)).comp
  apply intervalIntegral.integral_congr
  intro r _
  have h := congrArg Prod.snd (framedExponential_smul_eq_radialCurve c a ρ χ hs hf hn p hp r)
  have hfirst : (χ p).1 = p.1 := congrArg Prod.fst (hf p)
  rw [hfirst] at h
  dsimp only at h ⊢
  rw [h]

/-- At the diagonal, the actual normal radial curve is constant and gives the exact weight. -/
theorem spinorRadialTransportIntegral_diag [I.Boundaryless] [T2Space M]
    (ρ : ℝ) (k : ℕ)
    (A F : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (x : M)
    (hA : A (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    IsNormalDomain I M x (Metric.ball 0 (8 * ρ)) →
      spinorRadialTransportIntegral s ρ k A F (x, x) =
        ((k + 1 : ℕ) : ℝ)⁻¹ • F (x, x) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro hn
  unfold spinorRadialTransportIntegral
  dsimp only
  rw [hA, ContinuousLinearMap.id_comp]
  calc
    _ = ∫ r in (0 : ℝ)..1, r ^ k • F (x, x) := by
      apply intervalIntegral.integral_congr
      intro r _
      have hc : riemannianExp I M x
          (r • riemannianLog I M x (Metric.ball 0 (8 * ρ)) x) = x := by
        rw [hn.riemannianLog_self, smul_zero, riemannianExp_zero]
      let C : M → (s.spinorCore.Fiber x →L[ℂ] s.spinorCore.Fiber x) :=
        fun y => (A (x, y)).inverse.comp (F (x, y))
      have hh := congrArg C hc
      dsimp only [C] at hh
      rw [hA, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_comp] at hh
      exact congrArg (fun T => r ^ k • T) hh
    _ = _ := radialIntegral_zero (E := ℝ)
      (F := s.spinorCore.Fiber x →L[ℂ] s.spinorCore.Fiber x) k (fun _ => F (x, x))

end Smoothability.SpinSpinCCompatibility
