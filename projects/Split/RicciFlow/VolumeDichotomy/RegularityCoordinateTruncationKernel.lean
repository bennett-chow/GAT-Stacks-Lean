/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityCoordinateTruncationSpacetime
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # The actual kernel-time measure and the iterated truncation budget -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- A finite time measure and probability kernels turn the native slice and
integrated Gram-defect assumptions into integrability of the actual spacetime
energy. No coordinate moment is needed. -/
theorem integrable_kernel_energy_of_defect
    {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (τ : Measure A) [IsFiniteMeasure τ] (κ : Kernel A X) [IsMarkovKernel κ]
    (e : A × X → ℝ) (he : AEStronglyMeasurable e (τ ⊗ₘ κ))
    (hslice : ∀ᵐ t ∂τ, Integrable (fun x => |e (t, x) - 1|) (κ t))
    (htime : Integrable (fun t => ∫ x, |e (t, x) - 1| ∂κ t) τ) :
    Integrable e (τ ⊗ₘ κ) ∧
      Integrable (fun z => |e z - 1|) (τ ⊗ₘ κ) := by
  have hm : AEStronglyMeasurable (fun z => |e z - 1|) (τ ⊗ₘ κ) :=
    continuous_abs.comp_aestronglyMeasurable (he.sub aestronglyMeasurable_const)
  have hd : Integrable (fun z => |e z - 1|) (τ ⊗ₘ κ) :=
    (Measure.integrable_compProd_iff hm).mpr ⟨hslice, by
      simpa only [Real.norm_eq_abs, abs_abs] using htime⟩
  refine ⟨(hd.add (integrable_const (1 : ℝ))).mono' he
    (ae_of_all _ fun z => ?_), hd⟩
  rw [Real.norm_eq_abs]
  calc
    |e z| = |(e z - 1) + 1| := by rw [sub_add_cancel]
    _ ≤ |e z - 1| + |(1 : ℝ)| := abs_add_le _ _
    _ = _ := by norm_num

section Spacetime
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]

omit [I.Boundaryless] in
/-- The bounded value truncation controls the genuine iterated kernel integral.
Its energy integrability is derived from the native slice/time defect inputs.
This applies before any spatial cutoff or joint smoothing of the coordinate. -/
theorem exists_regularityValueTruncation_kernel_error
    {A : Type*} [MeasurableSpace A] (time : A → ℝ)
    (G : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (hJ : UniqueDiffOn ℝ J)
    (hJmeas : MeasurableSet {t : A | time t ∈ J}) (u : ℝ → M → ℝ)
    (hs : ∀ t ∈ J, ContMDiff I 𝓘(ℝ) ∞ (u t))
    (hh : ∀ t ∈ J, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (G t)) (G t) (u t) x) t)
    (τ : Measure A) [IsFiniteMeasure τ] (κ : Kernel A M) [IsMarkovKernel κ]
    (hband : ∀ᵐ t ∂τ, time t ∈ J)
    (hu : AEStronglyMeasurable (fun z : A × M => u (time z.1) z.2) (τ ⊗ₘ κ))
    (he : AEStronglyMeasurable
      (fun z : A × M => normGradSqFun (G (time z.1)) (u (time z.1)) z.2) (τ ⊗ₘ κ))
    (hslice : ∀ᵐ t ∂τ, Integrable (fun x => |normGradSqFun (G (time t)) (u (time t)) x - 1|) (κ t))
    (htime : Integrable (fun t => ∫ x, |normGradSqFun (G (time t)) (u (time t)) x - 1| ∂κ t) τ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℝ, 0 < m ∧
      (∀ t x, |regularityValueTruncation m (u t x)| ≤ m * (Real.pi / 2)) ∧
      let error := fun (t : A) x =>
        |derivWithin (fun s => regularityValueTruncation m (u s x)) J (time t) -
          laplacian (LeviCivita (G (time t))) (G (time t))
            (fun y => regularityValueTruncation m (u (time t) y)) x| +
        |normGradSqFun (G (time t)) (fun y => regularityValueTruncation m (u (time t) y)) x - 1|
      Integrable (Function.uncurry error) (τ ⊗ₘ κ) ∧
      (∫ t, ∫ x, error t x ∂κ t ∂τ) ≤
        (∫ t, ∫ x, |normGradSqFun (G (time t)) (u (time t)) x - 1| ∂κ t ∂τ) + ε := by
  obtain ⟨henergy, hdefect⟩ := integrable_kernel_energy_of_defect τ κ _ he hslice htime
  have hb : ∀ᵐ z ∂τ ⊗ₘ κ, time z.1 ∈ J := Measure.ae_compProd_of_ae_fst κ hJmeas hband
  obtain ⟨m, hm, hbounded, herr, hle⟩ := exists_regularityValueTruncation_integrated_error
    time G u J hJ hs hh (τ ⊗ₘ κ) hb hu henergy hε
  refine ⟨m, hm, hbounded, herr, ?_⟩
  simpa only [Measure.integral_compProd herr, Measure.integral_compProd hdefect] using hle

end Spacetime
end RicciFlow.VolumeDichotomy
