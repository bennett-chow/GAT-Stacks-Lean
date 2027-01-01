import Continuation.DiracResidualL2.All
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Joint continuity of actual smooth sections controls their original integrated L2 norm. -/

noncomputable section
open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

private local instance familySpinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance familySpinorSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance familySpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance familySpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance familySpinorComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
private local instance familySpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private theorem continuous_pairing :
    Continuous (fun p : S × S => spinorHermitian p.1 p.2) := by
  change Continuous (fun p : S × S => ∑ i : Fin 4, star (p.1 i) * p.2 i)
  fun_prop

variable {P : Type*} [TopologicalSpace P]

/-- Continuity of the original Hermitian pairing along any two continuous maps with
values in the same varying original fiber. -/
theorem continuousAt_spinorHermitianFiber_totalSpace
    {b : P → M} {ψ φ : ∀ p, s.spinorCore.Fiber (b p)} {p : P}
    (hψ : ContinuousAt (fun q => TotalSpace.mk' S (b q) (ψ q)) p)
    (hφ : ContinuousAt (fun q => TotalSpace.mk' S (b q) (φ q)) p) :
    ContinuousAt (fun q => s.spinorHermitianFiber (b q) (ψ q) (φ q)) p := by
  have hp := (FiberBundle.continuousAt_totalSpace S _).mp hψ
  have hq := (FiberBundle.continuousAt_totalSpace S _).mp hφ
  have hh := continuous_pairing.continuousAt.comp (hp.2.prodMk hq.2)
  apply hh.congr_of_eventuallyEq
  have hnear : ∀ᶠ q in 𝓝 p, b q ∈ s.smoothFrameLiftCover.cover (b p) :=
    hp.1 ((s.smoothFrameLiftCover.cover (b p)).isOpen.mem_nhds
      (s.smoothFrameLiftCover.mem_cover (b p)))
  filter_upwards [hnear] with q hmem
  exact (s.spinorHermitianFiber_connectionChart (b p) (b q) hmem (ψ q) (φ q)).symm

/-- Jointly continuous original bundle-valued maps have continuous original pairing. -/
theorem continuous_spinorHermitianFiber_totalSpace
    {b : P → M} {ψ φ : ∀ p, s.spinorCore.Fiber (b p)}
    (hψ : Continuous (fun q => TotalSpace.mk' S (b q) (ψ q)))
    (hφ : Continuous (fun q => TotalSpace.mk' S (b q) (φ q))) :
    Continuous (fun q => s.spinorHermitianFiber (b q) (ψ q) (φ q)) :=
  continuous_iff_continuousAt.mpr fun _ =>
    s.continuousAt_spinorHermitianFiber_totalSpace hψ.continuousAt hφ.continuousAt

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [FirstCountableTopology P] [LocallyCompactSpace P]

/-- Joint continuity in parameter and target implies continuity in the original L2
completion, using the actual metric volume and original Hermitian norm. -/
theorem continuous_spinorL2Embedding_of_joint_continuous
    (a : P → s.SmoothSpinorL2)
    (ha : Continuous (fun q : P × M =>
      TotalSpace.mk' S q.2 (s.toSpinorSection (a q.1) q.2))) :
    Continuous (fun p => s.spinorL2Embedding (a p)) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hfixed : Continuous (fun q : P × M =>
      TotalSpace.mk' S q.2 (s.toSpinorSection (a p) q.2)) :=
    (s.toSpinorSection (a p)).contMDiff.continuous.comp continuous_snd
  have henergy : Continuous (fun q : P × M =>
      (s.spinorHermitianFiber q.2
        (s.toSpinorSection (a q.1) q.2 - s.toSpinorSection (a p) q.2)
        (s.toSpinorSection (a q.1) q.2 - s.toSpinorSection (a p) q.2)).re) := by
    have h₁ := s.continuous_spinorHermitianFiber_totalSpace ha ha
    have h₂ := s.continuous_spinorHermitianFiber_totalSpace hfixed ha
    have h₃ := s.continuous_spinorHermitianFiber_totalSpace ha hfixed
    have h₄ := s.continuous_spinorHermitianFiber_totalSpace hfixed hfixed
    simpa only [map_sub, LinearMap.sub_apply, Function.comp_def, Pi.sub_apply] using
      Complex.continuous_re.comp ((h₁.sub h₂).sub (h₃.sub h₄))
  have hint := continuous_parametric_integral_of_continuous
    (X := P) (Y := M) (μ := s.metricVolume)
    (f := fun q y => (s.spinorHermitianFiber y
      (s.toSpinorSection (a q) y - s.toSpinorSection (a p) y)
      (s.toSpinorSection (a q) y - s.toSpinorSection (a p) y)).re)
    henergy isCompact_univ
  have hsq : Continuous (fun q =>
      ‖s.spinorL2Embedding (a q) - s.spinorL2Embedding (a p)‖ ^ 2) := by
    convert hint using 1
    ext q
    rw [← map_sub, s.norm_spinorL2Embedding_sq, Measure.restrict_univ]
    rfl
  have hnorm := Real.continuous_sqrt.comp hsq
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm] at hnorm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [ContinuousAt, sub_self, norm_zero] using hnorm.continuousAt (x := p)

/-- The same family is continuous already in the original smooth-section L2 norm tag. -/
theorem continuous_smoothSpinorL2_of_joint_continuous
    (a : P → s.SmoothSpinorL2)
    (ha : Continuous (fun q : P × M =>
      TotalSpace.mk' S q.2 (s.toSpinorSection (a q.1) q.2))) : Continuous a := by
  apply s.spinorL2Embedding.isometry.isEmbedding.continuous_iff.mpr
  exact s.continuous_spinorL2Embedding_of_joint_continuous a ha

end Smoothability.TangentSpinLift
