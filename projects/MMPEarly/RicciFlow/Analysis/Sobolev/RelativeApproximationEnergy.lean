/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarMinimalForm
import RicciFlow.Analysis.Sobolev.ScalarRelativeApproximation

/-!
# Energy of native relative scalar approximation

The native relative domain inherits the exact scalar minimal-form norm and full
form-Cauchy closedness. Supported scalar and metric-gradient approximation
identifies the energy of its whole native H¹ limit with the original weak
gradient integral. Vanishing-energy cutoffs supply the actual supported sequence.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- Use the native Borel structure for actual-volume scalar integration. -/
private local instance : MeasurableSpace M := borel M
/-- The chosen measurable structure is the Borel structure. -/
private local instance : BorelSpace M := ⟨rfl⟩

/-- The relative form norm is exactly the inherited native H¹ norm. -/
theorem norm_scalarH1ToL2_sq_add_scalarMinimalEnergy_relative
    (g : SmoothRiemannianMetric I M) (D : Set M)
    (a : scalarRelativeFormDomain g D) :
    ‖scalarH1ToL2 g a‖ ^ 2 + scalarMinimalEnergy g a a = ‖a‖ ^ 2 := by
  exact norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g (a : TensorH1Compl g 0 0)

/-- A relative form-Cauchy sequence with a scalar L² limit converges as a whole
native H¹ sequence and in the form norm, retaining relative membership. -/
theorem scalarMinimalEnergy_closed_relative
    (g : SmoothRiemannianMetric I M) (D : Set M)
    (s : ℕ → TensorH1Compl g 0 0)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hs : ∀ n, s n ∈ scalarRelativeFormDomain g D)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖scalarH1ToL2 g (s m - s n)‖ ^ 2 +
        scalarMinimalEnergy g (s m - s n) (s m - s n) < ε)
    (hu : Tendsto (fun n => scalarH1ToL2 g (s n)) atTop (𝓝 u)) :
    ∃ b ∈ scalarRelativeFormDomain g D,
      scalarH1ToL2 g b = u ∧ Tendsto s atTop (𝓝 b) ∧
      Tendsto (fun n => ‖scalarH1ToL2 g (s n - b)‖ ^ 2 +
        scalarMinimalEnergy g (s n - b) (s n - b)) atTop (𝓝 0) := by
  obtain ⟨b, hb, hlim, hform⟩ := scalarMinimalEnergy_closed g s u hc hu
  exact ⟨b, scalarRelativeFormDomain_mem_of_tendsto g D s b hs hlim, hb, hlim, hform⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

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

/-- Use the native Borel structure for actual-volume scalar integration. -/
private local instance : MeasurableSpace M := borel M
/-- The chosen measurable structure is the Borel structure. -/
private local instance : BorelSpace M := ⟨rfl⟩

/-- Supported approximation converges as the whole canonical sequence in the
relative native H¹ domain, with the original scalar class and exact original
weak-gradient energy. Its scalar class determines the limit among all native H¹ elements. -/
theorem HasWeakRiemannianGradLp.exists_tendsto_scalarRelativeFormDomain_energy_of_metricL2_approx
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
      scalarMinimalEnergy g a a =
        ∫ x, g.inner x (G x) (G x) ∂riemannianVolumeMeasure I M g ∧
      ∀ b : TensorH1Compl g 0 0, scalarH1ToL2 g b = hu.toLp u → b = a := by
  dsimp only
  obtain ⟨a, haD, ha, hclass, hint, hnorm, huniq⟩ :=
    hG.exists_tendsto_scalarRelativeFormDomain_of_metricL2_approx
      hu hGn D v hv hscalar hmetric
  have henergy : scalarMinimalEnergy g a a =
      ∫ x, g.inner x (G x) (G x) ∂riemannianVolumeMeasure I M g := by
    have hn := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g a
    rw [hclass] at hn
    linarith
  exact ⟨a, haD, ha, hclass, hint, hnorm, henergy, huniq⟩

/-- Actual vanishing-energy cutoffs produce supported smooth approximants and
their whole relative native H¹ limit with the original weak-gradient energy. -/
theorem HasWeakRiemannianGradLp.exists_tendsto_scalarRelativeFormDomain_energy_of_cutoffs_in_open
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
        scalarMinimalEnergy g a a =
          ∫ x, g.inner x (G x) (G x) ∂riemannianVolumeMeasure I M g ∧
        ∀ b : TensorH1Compl g 0 0, scalarH1ToL2 g b = hu.toLp u → b = a := by
  obtain ⟨v, hv, hscalar, hmetric⟩ :=
    hG.exists_smooth_compactSupport_metricL2_approx_of_cutoffs_in_open
      hu hGn hub χ hχ hχc hχb hχlim hχenergy D hD huD
  exact ⟨v, hv, hscalar, hmetric,
    hG.exists_tendsto_scalarRelativeFormDomain_energy_of_metricL2_approx
      hu hGn D v hv hscalar hmetric⟩

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
