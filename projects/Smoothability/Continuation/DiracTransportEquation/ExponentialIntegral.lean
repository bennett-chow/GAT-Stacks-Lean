import Continuation.DiracHigherAmplitude.IntrinsicIntegral

/-! The intrinsic integral in the actual tangent-space exponential coordinates. -/

noncomputable section

open Bundle MeasureTheory Set IndexTheory.Index TauCeti.Manifold
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

private local instance expSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance expSpinorRealSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance expSpinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance expSpinorTower (x : M) :
    IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) := inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance expSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance expSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance expSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance expSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The intrinsic integral agrees with its actual tangent-space radial formula. -/
theorem spinorRadialTransportIntegral_exp :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (ρ : ℝ) (x : M), IsNormalDomain I M x (Metric.ball 0 (8 * ρ)) →
      ∀ (k : ℕ)
        (A F : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2),
      ∀ v ∈ Metric.ball (0 : TangentSpace I x) (8 * ρ),
        spinorRadialTransportIntegral s ρ k A F (x, riemannianExp I M x v) =
          (A (x, riemannianExp I M x v)).comp (radialIntegral k
            (fun w : TangentSpace I x => (A (x, riemannianExp I M x w)).inverse.comp
              (F (x, riemannianExp I M x w))) v) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro ρ x hn k A F v hv
  unfold spinorRadialTransportIntegral radialIntegral
  dsimp only
  rw [hn.riemannianLog_riemannianExp hv]
  rfl

end Smoothability.SpinSpinCCompatibility
