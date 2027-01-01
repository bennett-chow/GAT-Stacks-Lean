import Continuation.DiracLaplacianProduct.All
import Smoothability.Topology.TangentSpinConnectionRegularity

/-! External consumers on the original spinor bundle and in dimension zero. -/
noncomputable section
open Bundle TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ


variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)

private local instance localSpinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance localSpinorSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance localSpinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance localSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance localSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

example {f : M → ℝ} {ψ : ∀ y, s.spinorCore.Fiber y} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hψ : ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2 (fun y => TotalSpace.mk' S y (ψ y)) x) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    rawBundleConnLap s.metric s.spinConnection (fun y => f y • ψ y) x =
      f x • rawBundleConnLap s.metric s.spinConnection ψ x +
      (2 : ℝ) • s.spinConnection ψ x (mgradient I f x) + laplaceBeltrami I f x • ψ x := by
  let _ := s.spinConnection_contMDiff
  exact rawBundleConnLap_smul s.metric s.spinConnection hf hψ

example {f : M → ℝ} {ψ : ∀ y, s.spinorCore.Fiber y} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hψ : ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2 (fun y => TotalSpace.mk' S y (ψ y)) x) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    rawBundleConnLap s.metric s.spinConnection (fun y => Real.exp (f y) • ψ y) x =
      Real.exp (f x) • (rawBundleConnLap s.metric s.spinConnection ψ x +
        (2 : ℝ) • s.spinConnection ψ x (mgradient I f x) +
        (laplaceBeltrami I f x + inner ℝ (mgradient I f x) (mgradient I f x)) • ψ x) := by
  let _ := s.spinConnection_contMDiff
  exact rawBundleConnLap_exp_smul s.metric s.spinConnection hf hψ

end Smoothability.SpinSpinCCompatibility

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (hrank : Module.finrank ℝ E = 0)
    (f : M → ℝ) (x : M) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    mgradient I f x = 0 := by
  let _ : IsEmpty (Fin (Module.finrank ℝ E)) := by rw [hrank]; infer_instance
  simpa only [Finset.univ_eq_empty, Finset.sum_empty] using mgradient_eq_sum_smoothOrthoFrame g f x
