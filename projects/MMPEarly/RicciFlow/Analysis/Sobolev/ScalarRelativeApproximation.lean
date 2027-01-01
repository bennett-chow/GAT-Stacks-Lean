/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1Approximation
import RicciFlow.Analysis.Sobolev.ScalarRelativeForm
import RicciFlow.Analysis.Sobolev.VanishingEnergyCutoffDensity

/-!
# Supported scalar approximation in the native relative H¹ domain

Actual scalar and metric-gradient L² approximation places the original weak
scalar pair in the closed relative test domain. Vanishing-energy cutoffs produce
the supported approximants. Both results retain the original scalar class and
metric-gradient energy, with uniqueness determined by the scalar class alone.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal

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

/-- Supported smooth compact approximation converges in the native relative H¹ domain,
with the original scalar class and exact metric energy. The scalar class alone
determines the limit among all native H¹ elements. -/
theorem HasWeakRiemannianGradLp.exists_tendsto_scalarRelativeFormDomain_of_metricL2_approx
    {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (D : Set M) (v : ℕ → M → ℝ)
    (hv : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (v n) ∧ HasCompactSupport (v n) ∧
      tsupport (v n) ⊆ D)
    (hscalar : Tendsto (fun n => eLpNorm (fun x => v n x - u x) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0))
    (hmetric : Tendsto (fun n => eLpNorm (fun x => Real.sqrt
      (g.inner x (gradFun g (v n) x - G x) (gradFun g (v n) x - G x))) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0)) :
    let S : ℕ → SmoothCcTensorH1 g 0 0 := fun n =>
      ⟨SmoothCcTensor.ofScalar g (v n) (hv n).1 (hv n).2.1⟩
    ∃ a ∈ scalarRelativeFormDomain g D,
      Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a) ∧
      scalarH1ToL2 g a = hu.toLp u ∧
      Integrable (fun x => g.inner x (G x) (G x)) (riemannianVolumeMeasure I M g) ∧
      ‖a‖ ^ 2 = ‖hu.toLp u‖ ^ 2 +
        ∫ x, g.inner x (G x) (G x) ∂riemannianVolumeMeasure I M g ∧
      ∀ b : TensorH1Compl g 0 0, scalarH1ToL2 g b = hu.toLp u → b = a := by
  dsimp only
  obtain ⟨a, ha, hclass, hint, hnorm⟩ :=
    hG.exists_tendsto_tensorH1Compl_of_metricL2_approx hu hGn v
      (fun n => ⟨(hv n).1, (hv n).2.1⟩) hscalar hmetric
  change scalarH1ToL2 g a = hu.toLp u at hclass
  refine ⟨a, ?_, ha, hclass, hint, hnorm, ?_⟩
  · apply scalarRelativeFormDomain_mem_of_tendsto g D _ a ?_ ha
    intro n
    rw [← SetLike.mem_coe, scalarRelativeFormDomain_coe]
    exact subset_closure ⟨v n, (hv n).1, (hv n).2.1, (hv n).2.2, rfl⟩
  · intro b hb
    exact scalarH1ToL2_injective g (hb.trans hclass.symm)

/-- Vanishing-energy smooth compact cutoffs produce supported actual scalar and
metric-gradient approximants and their scalar-class-unique relative H¹ limit. -/
theorem HasWeakRiemannianGradLp.exists_tendsto_scalarRelativeFormDomain_of_cutoffs_in_open
    {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (hub : ∃ C : ℝ, ∀ x, |u x| ≤ C)
    (χ : ℕ → M → ℝ)
    (hχ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k))
    (hχc : ∀ k, HasCompactSupport (χ k))
    (hχb : ∀ k x, χ k x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Tendsto (fun k => χ k x) atTop (𝓝 1))
    (hχenergy : Tendsto (fun k => eLpNorm
      (fun x => Real.sqrt (g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x))) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0))
    (D : Set M) (hD : IsOpen D) (huD : tsupport u ⊆ D) :
    ∃ (v : ℕ → M → ℝ)
      (hv : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (v k) ∧ HasCompactSupport (v k) ∧
        tsupport (v k) ⊆ D),
      Tendsto (fun k => eLpNorm (fun x => v k x - u x) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => Real.sqrt
        (g.inner x (gradFun g (v k) x - G x) (gradFun g (v k) x - G x))) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
      let S : ℕ → SmoothCcTensorH1 g 0 0 := fun k =>
        ⟨SmoothCcTensor.ofScalar g (v k) (hv k).1 (hv k).2.1⟩
      ∃ a ∈ scalarRelativeFormDomain g D,
        Tendsto (fun k => smoothToTensorH1Compl g 0 0 (S k)) atTop (𝓝 a) ∧
        scalarH1ToL2 g a = hu.toLp u ∧
        Integrable (fun x => g.inner x (G x) (G x)) (riemannianVolumeMeasure I M g) ∧
        ‖a‖ ^ 2 = ‖hu.toLp u‖ ^ 2 +
          ∫ x, g.inner x (G x) (G x) ∂riemannianVolumeMeasure I M g ∧
        ∀ b : TensorH1Compl g 0 0, scalarH1ToL2 g b = hu.toLp u → b = a := by
  obtain ⟨v, hv, hscalar, hmetric⟩ :=
    hG.exists_smooth_compactSupport_metricL2_approx_of_cutoffs_in_open
      hu hGn hub χ hχ hχc hχb hχlim hχenergy D hD huD
  exact ⟨v, hv, hscalar, hmetric,
    hG.exists_tendsto_scalarRelativeFormDomain_of_metricL2_approx
      hu hGn D v hv hscalar hmetric⟩

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
