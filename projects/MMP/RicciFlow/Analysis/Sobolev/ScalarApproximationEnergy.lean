/-
Copyright (c) 2026 Bennett Chow, Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarMinimalForm
import RicciFlow.Analysis.Sobolev.ScalarH1Approximation
import RicciFlow.Analysis.Sobolev.VanishingEnergyCutoffDensity
import RicciFlow.Analysis.Sobolev.BoundedSmoothApproximation

/-!
# Scalar energy of the original weak gradient

The limit of a supplied smooth compact approximation has the energy of its
original weak gradient. Injectivity of the scalar realization makes the limit
independent of the approximation, while the full supplied sequence converges.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The supplied approximation converges to the unique scalar form element, whose
energy is that of the original weak gradient rather than a replacement witness. -/
theorem HasWeakRiemannianGradLp.exists_unique_scalarMinimalEnergy_of_metricL2_approx
    {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (v : ℕ → M → ℝ)
    (hv : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (v n) ∧ HasCompactSupport (v n))
    (hscalar : Tendsto (fun n => eLpNorm (fun x => v n x - u x) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0))
    (hmetric : Tendsto (fun n => eLpNorm (fun x => Real.sqrt
      (g.inner x (gradFun g (v n) x - G x) (gradFun g (v n) x - G x))) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0)) :
    ∃! a : TensorH1Compl g 0 0,
      scalarH1ToL2 g a = hu.toLp u ∧
      Tendsto (fun n => smoothToTensorH1Compl g 0 0
        (⟨SmoothCcTensor.ofScalar g (v n) (hv n).1 (hv n).2⟩ :
          SmoothCcTensorH1 g 0 0)) atTop (𝓝 a) ∧
      Integrable (fun x => g.inner x (G x) (G x)) (riemannianVolumeMeasure I M g) ∧
      scalarMinimalEnergy g a a =
        ∫ x, g.inner x (G x) (G x) ∂riemannianVolumeMeasure I M g := by
  obtain ⟨a, ha, hj, hGG, hn⟩ :=
    hG.exists_tendsto_tensorH1Compl_of_metricL2_approx hu hGn v hv hscalar hmetric
  change scalarH1ToL2 g a = hu.toLp u at hj
  refine ⟨a, ⟨hj, ha, hGG, ?_⟩, ?_⟩
  · have he := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g a
    rw [hj] at he
    linarith
  · intro b hb
    exact scalarH1ToL2_injective g (hb.1.trans hj.symm)

/-- Actual cutoff and bounded-saturation producers give a supported, uniformly bounded
full approximation and the unique form element with the original gradient energy. -/
theorem HasWeakRiemannianGradLp.exists_bounded_scalarMinimalEnergy_approximation_of_cutoffs
    {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (C : ℝ) (hC : 0 ≤ C) (hub : ∀ x, |u x| ≤ C)
    (χ : ℕ → M → ℝ)
    (hχ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k))
    (hχc : ∀ k, HasCompactSupport (χ k))
    (hχb : ∀ k x, χ k x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Tendsto (fun k => χ k x) atTop (𝓝 1))
    (hχenergy : Tendsto (fun k => eLpNorm
      (fun x => Real.sqrt (g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x))) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0))
    (D : Set M) (hD : IsOpen D) (huD : tsupport u ⊆ D)
    (η : ℝ) (hη : 0 < η) :
    ∃ (v : ℕ → M → ℝ)
      (hv : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (v k) ∧ HasCompactSupport (v k)),
      (∀ k, tsupport (v k) ⊆ D ∧ ∀ x, |v k x| ≤ C + η) ∧
      Tendsto (fun k => eLpNorm (fun x => v k x - u x) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => Real.sqrt
        (g.inner x (gradFun g (v k) x - G x) (gradFun g (v k) x - G x))) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
      ∃! a : TensorH1Compl g 0 0,
        scalarH1ToL2 g a = hu.toLp u ∧
        Tendsto (fun k => smoothToTensorH1Compl g 0 0
          (⟨SmoothCcTensor.ofScalar g (v k) (hv k).1 (hv k).2⟩ :
            SmoothCcTensorH1 g 0 0)) atTop (𝓝 a) ∧
        Integrable (fun x => g.inner x (G x) (G x)) (riemannianVolumeMeasure I M g) ∧
        scalarMinimalEnergy g a a =
          ∫ x, g.inner x (G x) (G x) ∂riemannianVolumeMeasure I M g := by
  obtain ⟨w, hw, hwL2, hwG⟩ :=
    hG.exists_smooth_compactSupport_metricL2_approx_of_cutoffs_in_open
      hu hGn ⟨C, hub⟩ χ hχ hχc hχb hχlim hχenergy D hD huD
  obtain ⟨F, _, _, _, _, _, _, _, hFw, hFL2, hFG⟩ :=
    exists_bounded_smooth_saturation_of_metricL2_approx g u G hG hu hGn C hC hub
      w (fun k => ⟨(hw k).1, (hw k).2.1⟩) hwL2 hwG η hη
  let v : ℕ → M → ℝ := fun k x => F (w k x)
  have hv (k : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (v k) ∧ HasCompactSupport (v k) :=
    ⟨(hFw k).1, (hFw k).2.1⟩
  refine ⟨v, hv, ?_, hFL2, hFG, ?_⟩
  · intro k
    exact ⟨(hFw k).2.2.1.trans (hw k).2.2, (hFw k).2.2.2.1⟩
  · exact hG.exists_unique_scalarMinimalEnergy_of_metricL2_approx hu hGn v hv hFL2 hFG

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
