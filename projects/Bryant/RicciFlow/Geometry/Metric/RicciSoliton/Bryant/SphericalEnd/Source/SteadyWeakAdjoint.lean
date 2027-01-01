/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyKernelGenerator

/-! # Weak adjoint evolution for arbitrary conjugate probability flows

Integrating the uniform pointwise generator remainder against the later
probability gives a backward Taylor estimate on every interval of actual
times. Three backward differences recover the two-sided derivative at
interior times, without presupposing absolute continuity of any measure.
-/
noncomputable section
open Set Filter MeasureTheory Function Manifold Bamler
open scoped ProbabilityTheory ENNReal NNReal Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)

private theorem hasDerivAt_of_backward_remainder {J : Set ℝ} {F D : ℝ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (h : ∀ s ∈ J, ∀ t ∈ J, s < t → |F s - F t - (t - s) * D t| ≤ C * (t - s) ^ 2)
    {t : ℝ} (ht : t ∈ interior J) : HasDerivAt F (-D t) t := by
  have hm : Tendsto (fun x : ℝ => 2*t - x) (𝓝 t) (𝓝 t) := by
    have hc : Continuous (fun x : ℝ => 2*t - x) := by fun_prop
    simpa only [show 2*t-t=t by ring] using (hc.continuousAt (x := t)).tendsto
  have hj := mem_interior_iff_mem_nhds.mp ht
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hzero : Tendsto (fun r : ℝ => (7*C)*|r-t|) (𝓝 t) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => (7*C)*|r-t|) := by fun_prop
    simpa using (hc.continuousAt (x := t)).tendsto
  filter_upwards [hj,hm hj,hzero.eventually_le_const hε] with r hr hr' hεr
  change |F r - F t - (r-t)*(-D t)| ≤ ε * |r-t|
  have hest : |F r - F t - (r-t)*(-D t)| ≤ (7*C)*(r-t)^2 := by
    rcases lt_trichotomy r t with hrt | rfl | htr
    · have h₁ := abs_le.mp (h r hr t (interior_subset ht) hrt)
      apply abs_le.mpr
      constructor <;> nlinarith only [h₁.1,h₁.2,mul_nonneg _hC (sq_nonneg (r-t))]
    · simp
    · have h₁ := abs_le.mp (h t (interior_subset ht) r hr htr)
      have h₂ := abs_le.mp (h (2*t-r) hr' t (interior_subset ht) (by linarith))
      have h₃ := abs_le.mp (h (2*t-r) hr' r hr (by linarith))
      apply abs_le.mpr
      constructor <;> nlinarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
  apply hest.trans
  calc (7*C)*(r-t)^2 = ((7*C)*|r-t|)*|r-t| := by rw [mul_assoc (7 * C), ← sq, sq_abs]
       _ ≤ _ := mul_le_mul_of_nonneg_right hεr (abs_nonneg _)

universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates M G} {d : Iio (0 : ℝ) → M → M → ℝ≥0∞}

/-- Pair the actual slice law with a test in stationary coordinates. Values
outside the time set serve only to state the real-time derivative. -/
def stationaryConjugateTest {J : Set ℝ} (hJ : J ⊆ Iio (0 : ℝ))
    (e : SliceCoordinates M G) (μ : (G.restrict hJ).ConjugateHeatFlow)
    (φ : M → ℝ) (r : ℝ) : ℝ := by
  classical
  exact if hr : r ∈ J then ∫ z, φ ((e ⟨r,hJ hr⟩).symm z) ∂(μ.probability ⟨r,hr⟩).toMeasure
    else 0

/-- Every actual conjugate probability family solves the distributional
adjoint equation against bounded smooth tests with bounded generator
iterates. Absolute continuity is unnecessary for this conclusion. -/
theorem SmoothCylindricalModel.hasDerivAt_stationaryConjugateTest (H : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
    {J : Set ℝ} (hJ : J ⊆ Iio (0 : ℝ)) (μ : (G.restrict hJ).ConjugateHeatFlow)
    (φ ψ : C^∞⟮I₄, M; ℝ⟯) (hψ : ∀ x, weightedLaplacian g (-f) φ x = ψ x)
    {A B C : ℝ} (hφ : ∀ x, |φ x| ≤ A) (h₁ : ∀ x, |ψ x| ≤ B)
    (h₂ : ∀ x, |weightedLaplacian g (-f) ψ x| ≤ C) {t : ℝ} (ht : t ∈ interior J) :
    HasDerivAt (stationaryConjugateTest hJ e μ φ) (-stationaryConjugateTest hJ e μ ψ t) t := by
  classical
  let ν (s : J) := (μ.probability s : Measure ((G.restrict hJ).Slice s))
  have hC : 0 ≤ C := by
    let : ConnectedSpace M := H.connected
    let z : M := Classical.ofNonempty
    exact (abs_nonneg _).trans (h₂ z)
  apply hasDerivAt_of_backward_remainder (C := C / 2) (by positivity) _ ht
  intro r hr s hs hrs
  let a : Iio (0 : ℝ) := ⟨r,hJ hr⟩
  let b : Iio (0 : ℝ) := ⟨s,hJ hs⟩
  let ρ := G.kernel a b hrs.le
  let φ₀ := fun z => φ ((e a).symm z)
  let φ₁ := fun z => φ ((e b).symm z)
  let ψ₁ := fun z => ψ ((e b).symm z)
  let ν₀ : Measure (G.Slice a) := ν ⟨r,hr⟩
  let ν₁ : Measure (G.Slice b) := ν ⟨s,hs⟩
  let : IsProbabilityMeasure ν₀ := (μ.probability ⟨r,hr⟩).prop
  let : IsProbabilityMeasure ν₁ := (μ.probability ⟨s,hs⟩).prop
  let δ := s-r
  have hiφ : Integrable φ₁ ν₁ := Integrable.of_bound
    (φ.contMDiff.continuous.comp (e b).symm.continuous).aestronglyMeasurable A
      (.of_forall fun z => hφ _)
  have hiψ : Integrable ψ₁ ν₁ := Integrable.of_bound
    (ψ.contMDiff.continuous.comp (e b).symm.continuous).aestronglyMeasurable B
      (.of_forall fun z => h₁ _)
  have hi : Integrable φ₀ ν₀ := Integrable.of_bound
    (φ.contMDiff.continuous.comp (e a).symm.continuous).aestronglyMeasurable A
      (.of_forall fun z => hφ _)
  have hre : ν₀ = ρ ∘ₘ ν₁ := μ.reproduction ⟨r,hr⟩ ⟨s,hs⟩ hrs.le
  rw [hre] at hi
  have hrint := Measure.integral_kernel_comp ν₁ ρ φ₀ hi
  have hiter : Integrable (fun y => ∫ z, φ₀ z ∂ρ y) ν₁ := Integrable.of_bound
    (G.continuous_heat_of_bounded a b hrs φ₀
      (φ.contMDiff.continuous.comp (e a).symm.continuous).measurable A
      (fun z => hφ _)).aestronglyMeasurable A
    (.of_forall fun y => by
      simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
        (μ := G.kernel a b hrs.le y) (f := φ₀) (C := A) (.of_forall fun z => hφ _))
  have hb (y) : |(∫ z, φ₀ z ∂ρ y) - φ₁ y - δ*ψ₁ y| ≤ C*δ^2/2 := by
    have h := H.abs_integral_sub_generator_le he φ ψ hψ hφ h₁ h₂ b ⟨r,hrs⟩ ((e b).symm y)
    rw [integral_backwardProbabilityIn e b _ _ φ.contMDiff.continuous] at h
    simpa only [kernelEvolutionIn,a,b,φ₀,φ₁,ψ₁,δ,hJ hs,hrs.le,and_self,true_and,↓reduceDIte,
      Homeomorph.apply_symm_apply] using h
  have h := norm_integral_le_of_norm_le_const (μ := ν₁)
    (f := fun y => (∫ z, φ₀ z ∂ρ y) - φ₁ y - δ*ψ₁ y) (C := C*δ^2/2) (.of_forall hb)
  have hsub : Integrable (fun y => (∫ z, φ₀ z ∂ρ y) - φ₁ y) ν₁ := hiter.sub hiφ
  have hmul : Integrable (fun y => δ*ψ₁ y) ν₁ := hiψ.const_mul δ
  rw [integral_sub hsub hmul,integral_sub hiter hiφ,integral_const_mul] at h
  have h₀ : stationaryConjugateTest hJ e μ φ r = ∫ y, φ₀ y ∂ν₀ := by
    rw [stationaryConjugateTest,dite_eq_left hr]
    rfl
  have h₁ : stationaryConjugateTest hJ e μ φ s = ∫ y, φ₁ y ∂ν₁ := by
    rw [stationaryConjugateTest,dite_eq_left hs]
    rfl
  have hψ₁ : stationaryConjugateTest hJ e μ ψ s = ∫ y, ψ₁ y ∂ν₁ := by
    rw [stationaryConjugateTest,dite_eq_left hs]
    rfl
  rw [h₀,h₁,hψ₁,hre,hrint]
  simp only [probReal_univ,mul_one,Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

end BryantBlueprint
