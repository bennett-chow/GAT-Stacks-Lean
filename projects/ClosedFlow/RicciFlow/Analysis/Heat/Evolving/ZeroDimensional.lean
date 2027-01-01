/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.ZeroDimensional
import RicciFlow.Analysis.Heat.Evolving.KernelUniqueness
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel

/-!
# Full actual heat kernels in dimension zero

On a compact connected zero-dimensional manifold the constant density one
satisfies all fifteen fields of the evolving heat-kernel contract for any
metric family. This includes the actual adjoint volume rate and uniqueness
in the finite-regularity heat-solution class. No positive-dimensional kernel
construction, flow equation or time extension is used.

Every supplied actual full kernel equals one at each admitted positive gap.
Values outside that domain remain unconstrained.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Measure
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem volumeRateWithin_eq_zero
    (g : ℝ → SmoothRiemannianMetric I M) (hn : Module.finrank ℝ E = 0)
    (a b t : ℝ) (x : M) : volumeRateWithin g a b t x = 0 := by
  let : IsEmpty (Fin (Module.finrank ℝ E)) := by rw [hn]; infer_instance
  rw [volumeRateWithin, Matrix.trace_eq_zero_of_isEmpty, mul_zero]

/-- The constant density one is a full actual evolving heat kernel in
dimension zero, including both closed-slab endpoint equations. -/
theorem isEvolvingHeatKernel_one_of_finrank_eq_zero [ConnectedSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) (hn : Module.finrank ℝ E = 0) (a b : ℝ) :
    IsEvolvingHeatKernel g a b (fun _ _ _ _ => 1) := by
  let : Subsingleton M := subsingleton_of_preconnected_of_finrank_eq_zero I hn
  let p : M := Classical.choice inferInstance
  have hvol (s : ℝ) : sliceVolume g s = Measure.dirac p :=
    riemannianVolumeMeasure_eq_dirac_of_finrank_eq_zero (g s) hn p
  have hφ (φ : M → ℝ) : φ = fun _ => φ p :=
    funext fun x => congrArg φ (Subsingleton.elim x p)
  have hevol (s : ℝ) (φ : M → ℝ) :
      kernelEvolution g (fun _ _ _ _ => 1) s φ = fun _ _ => φ p := by
    funext t x
    simp only [kernelEvolution, hvol, one_mul, integral_dirac]
    split_ifs
    · exact congrArg φ (Subsingleton.elim x p)
    · rfl
  have hsol (s : ℝ) (φ : M → ℝ) :
      IsHeatSolution g s b φ (kernelEvolution g (fun _ _ _ _ => 1) s φ) := by
    rw [hevol]
    refine ⟨continuous_const.continuousOn, fun _ _ => contMDiff_const, ?_, ?_⟩
    · intro t _ x
      simpa only [sliceLaplacian, laplacian_const] using hasDerivAt_const t (φ p)
    · intro x
      exact congrArg φ (Subsingleton.elim p x)
  refine {
    smooth := ?_
    positive := ?_
    forward := ?_
    adjoint := ?_
    integrableEarlier := ?_
    integrableLater := ?_
    mass := ?_
    composition := ?_
    solvesContinuousData := fun s _ φ _ => hsol s φ
    uniqueContinuousData := fun s _ φ _ _ hu => hu.unique (hsol s φ)
    smoothPositiveTimeData := ?_
    uniformInitial := ?_
    smoothInitial := ?_
    weakEarlier := ?_
    weakLater := ?_ }
  · intro q _
    exact ⟨univ, univ_mem, fun _ => 1, contMDiffOn_const, fun _ _ => rfl⟩
  · intro s t _ _ _ x y
    exact zero_lt_one
  · intro s t _ _ _ x y
    simpa only [sliceLaplacian, laplacian_const] using
      (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt (s := Icc s b)
  · intro s t _ _ _ x y
    simpa only [sliceLaplacian, laplacian_const,
      volumeRateWithin_eq_zero g hn, neg_zero, zero_mul, sub_zero] using
      (hasDerivAt_const s (1 : ℝ)).hasDerivWithinAt (s := Icc a t)
  · intro s t _ _ _ x φ _
    rw [hvol]
    simp only [one_mul]
    exact integrable_dirac (by simp)
  · intro s t _ _ _ y φ _
    rw [hvol]
    simp only [one_mul]
    exact integrable_dirac (by simp)
  · intro s t _ _ _ x
    rw [hvol, integral_dirac]
  · intro s r t _ _ _ _ x y
    rw [hvol, integral_dirac, one_mul]
  · intro s _ φ _
    rw [hevol]
    exact contMDiffOn_const
  · intro s _ φ _
    rw [hevol, hφ φ]
    exact (tendsto_const_nhds : Tendsto (fun _ : ℝ => φ p)
      (𝓝[Ioc s b] s) (𝓝 (φ p))).tendstoUniformly_const
  · intro s _ φ _
    rw [hevol]
    exact contMDiffOn_const
  · intro t _ x φ _
    simp only [one_mul, hvol, integral_dirac]
    rw [Subsingleton.elim x p]
    exact tendsto_const_nhds
  · intro s _ y φ _
    simp only [one_mul, hvol, integral_dirac]
    rw [Subsingleton.elim y p]
    exact tendsto_const_nhds

/-- One constant density satisfies the full kernel contract on every
admitted closed restriction of any original time set in dimension zero. -/
theorem isEvolvingHeatKernelOn_one_of_finrank_eq_zero [ConnectedSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) (hn : Module.finrank ℝ E = 0) (J : Set ℝ) :
    IsEvolvingHeatKernelOn g J (fun _ _ _ _ => 1) :=
  fun a b _ _ => isEvolvingHeatKernel_one_of_finrank_eq_zero g hn a b

/-- Every supplied full kernel has density one on the actual positive-gap
domain of a preconnected zero-dimensional manifold. -/
theorem IsEvolvingHeatKernel.eq_one_of_finrank_eq_zero [PreconnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hn : Module.finrank ℝ E = 0)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M) : K x t y s = 1 := by
  have hm := hK.mass s t has hst htb x
  rw [sliceVolume, riemannianVolumeMeasure_eq_dirac_of_finrank_eq_zero (g s) hn y,
    integral_dirac] at hm
  exact hm

end RicciFlow.Analysis.Heat.Evolving
