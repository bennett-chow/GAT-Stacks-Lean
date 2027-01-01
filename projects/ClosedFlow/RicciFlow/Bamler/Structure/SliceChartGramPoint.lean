/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartC1ApproximationGramPoint

/-! # Pointwise Gram closeness from oscillation and kernel mass

Planned reduction of `SliceChartGramPointStatement` (Bamler III,
arXiv:2009.03243v2, Lemma `Lem_almost_eucl_slice_loc` (b)) to two analytic
children, by the direct route. Only the final integration step,
`splittingGramError_lower_of_window`, is in this file; the two children named
below are planned and not yet stated. Write `G_ij(x', t')` for the time-`t'` gradient pairing of the
transformed coordinates `ŷ = B (y - y(q, t))`.

* `SliceChartGramPointOscillationStatement`: near the pole, `G_ij` is
  Lipschitz at scale `s` in space (time-`t` distance) and at scale `s²` in
  time, with a constant depending only on `A`.
* `SliceChartGramPointKernelMassStatement`: the conjugate kernel of `(q, t)`
  gives every time-`t` ball of radius `ρ s` about a point of `B_t(q, s/5)` mass
  at least `c(A, ρ, h) > 0` at the times `t' ∈ [t - h s², t - h s²/2]`.

If `|G_ij(x, t) - δ_ij| > ε`, the oscillation bound keeps the Gram error above
`ε/2` on `B_t(x, ρ s) × [t - h s², t - h s²/2]`, a window inside the splitting
band. Integrating against the conjugate kernel bounds the integrated Gram error
below by `ε c h / 4`, contradicting the strong splitting bound for small `η`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

section Window

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A pointwise Gram error `≥ e` on an open set of conjugate mass `≥ c` at
every time of a window `[a, b]` inside the band bounds the integrated Gram
error below by `r⁻² e c (b - a)`. -/
theorem splittingGramError_lower_of_window
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T ε r : ℝ) (p : M) {k : ℕ} (y : Fin k → ℝ → M → ℝ) (i j : Fin k)
    {a b c e : ℝ} (S : Set M) (hS : IsOpen S) (he : 0 ≤ e) (hc : 0 ≤ c)
    (hab : Icc a b ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (hmass : ∀ t ∈ Icc a b, ENNReal.ofReal c ≤ conjugateKernelMeasure g K T p t S)
    (hpt : ∀ t ∈ Icc a b, ∀ x ∈ S, e ≤ |(g t).inner x
        (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) -
        (if i = j then 1 else 0)|) :
    ENNReal.ofReal (r⁻¹ ^ 2 * (e * c * (b - a))) ≤ splittingGramError g K T ε r p y i j := by
  unfold splittingGramError
  rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' le_rfl ?_
  have hSm : MeasurableSet S := hS.measurableSet
  calc ENNReal.ofReal (e * c * (b - a))
      = ∫⁻ _ in Icc a b, ENNReal.ofReal (e * c) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∫⁻ t in Icc a b, ∫⁻ x, ENNReal.ofReal |(g t).inner x
          (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) -
          (if i = j then 1 else 0)| ∂conjugateKernelMeasure g K T p t := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        calc ENNReal.ofReal (e * c) = ENNReal.ofReal e * ENNReal.ofReal c :=
              ENNReal.ofReal_mul he
          _ ≤ ENNReal.ofReal e * conjugateKernelMeasure g K T p t S := by
              gcongr; exact hmass t ht
          _ = ∫⁻ _ in S, ENNReal.ofReal e ∂conjugateKernelMeasure g K T p t :=
              (setLIntegral_const S _).symm
          _ ≤ ∫⁻ x in S, ENNReal.ofReal |(g t).inner x
                (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) -
                (if i = j then 1 else 0)| ∂conjugateKernelMeasure g K T p t :=
              setLIntegral_mono' hSm fun x hx => ENNReal.ofReal_le_ofReal (hpt t ht x hx)
          _ ≤ _ := setLIntegral_le_lintegral _ _
    _ ≤ _ := lintegral_mono_set hab

end Window

end RicciFlow.Bamler.Structure
