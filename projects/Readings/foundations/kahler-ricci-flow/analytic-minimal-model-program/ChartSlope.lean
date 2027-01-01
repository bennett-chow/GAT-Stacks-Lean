/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Convolution.SharpRepresentative
import RicciFlow.Analysis.Metric.LocalSlope

/-! # The sharp representative on a regular locus and its completion

The ambient distance on the labels is pulled back by `a`. The measure on
the labels is independent of this distance. Chart data are required only
near each center and may depend on the requested distortion.
-/

open Filter Set Metric
open scoped Topology NNReal

namespace MeasureTheory

variable {E X Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [TopologicalSpace X] [MeasurableSpace X] [MetricSpace Z]

/-- Local coordinate data for a weak limit of positive blocks. A spatial
chart sends the center to zero. Its inverse is only used as an inverse on
the indicated neighborhood. The coefficient field and the functions in
coordinates can be extended outside the chart, with the block tests confined
to `U`. No estimates on pointwise differences of the weak limit are inputs. -/
def HasChartBlockBounds (ν : Measure X) (μ : Measure E) (a : X → Z)
    (w : ℕ → X → ℝ) (u : X → ℝ) (B : ℝ) : Prop :=
  ∀ x : X, ∀ C : ℝ, 1 < C →
    ∃ (W : Set X) (c : X → E) (ι : E → X) (U : Set E) (g : E → E →L[ℝ] E →L[ℝ] ℝ),
      IsOpen W ∧ x ∈ W ∧ c x = 0 ∧ ContinuousOn c W ∧ LeftInvOn ι c W ∧
      Measure.QuasiMeasurePreserving c (ν.restrict W) μ ∧
      (∀ y ∈ W, ∀ z ∈ W, dist (c y) (c z) ≤ C * dist (a y) (a z)) ∧
      U ∈ 𝓝 (0 : E) ∧ Continuous g ∧ (∀ v, g 0 v v ≤ ‖v‖ ^ 2) ∧
      LocallyIntegrable (u ∘ ι) μ ∧
      HasPositiveBlockLimit μ U (fun i => w i ∘ ι) (u ∘ ι) g B

variable [FiniteDimensional ℝ E] [HasContDiffBump E] [BorelSpace E] [BorelSpace X]
    {ν : Measure X} {μ : Measure E} [μ.IsAddHaarMeasure]
    {a : X → Z} {w : ℕ → X → ℝ} {u : X → ℝ} {B : ℝ}

namespace HasChartBlockBounds

/-- On some neighborhood of each point one factor of `C` comes from the
frozen metric, and the other from the coordinate map. -/
theorem local_version (data : HasChartBlockBounds ν μ a w u B) (hB : 0 ≤ B)
    (x : X) {C : ℝ} (hC : 1 < C) :
    ∃ (V : Set X) (f : X → ℝ), IsOpen V ∧ x ∈ V ∧ ContinuousOn f V ∧
      (u =ᵐ[ν.restrict V] f) ∧
      ∀ y ∈ V, ∀ z ∈ V, dist (f y) (f z) ≤ √B * C ^ 2 * dist (a y) (a z) := by
  obtain ⟨W, c, ι, U, g, op, mem, center, cont, inv, quasi, near, hU, hg, h₀, hu, h⟩ :=
    data x C hC
  obtain ⟨r, f, hr, eq, lip⟩ := h.exists_lipschitz_version hU hu hg h₀ hB hC
  have nb : c ⁻¹' ball (0 : E) r ∈ 𝓝 x :=
    (cont.continuousAt (op.mem_nhds mem)) (by rw [center]; exact ball_mem_nhds 0 hr)
  obtain ⟨V, sub, openV, memV⟩ := mem_nhds_iff.mp (inter_mem (op.mem_nhds mem) nb)
  have incl : V ⊆ W := sub.trans inter_subset_left
  refine ⟨V, f ∘ c, openV, memV, lip.continuous.comp_continuousOn (cont.mono incl), ?_, ?_⟩
  · have htest : ∀ᵐ y ∂ν.restrict W, c y ∈ ball (0 : E) r → u (ι (c y)) = f (c y) :=
      quasi.ae (ae_imp_of_ae_restrict eq)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset incl htest,
      ae_restrict_mem (μ := ν) openV.measurableSet] with y hy hyV
    simpa only [inv (incl hyV), Function.comp_apply] using hy (sub hyV).2
  · intro y hy z hz
    apply (lip.dist_le_mul (c y) (c z)).trans
    change √B * C * dist (c y) (c z) ≤ _
    calc
      _ ≤ √B * C * (C * dist (a y) (a z)) :=
        mul_le_mul_of_nonneg_left (near y (incl hy) z (incl hz)) (by positivity)
      _ = _ := by ring

variable [SecondCountableTopology X] [ν.IsOpenPosMeasure]

/-- The sharp estimate is for the same continuous representative for every
excess. The short curves need not remain in one coordinate patch. -/
theorem exists_sharp_version (data : HasChartBlockBounds ν μ a w u B) (hB : 0 ≤ B)
    (paths : HasShortCurves a) :
    ∃ f : X → ℝ, Continuous f ∧ (u =ᵐ[ν] f) ∧
      ∀ x y, dist (f x) (f y) ≤ √B * dist (a x) (a y) := by
  have coarse (x : X) : ∃ (V : Set X) (f : X → ℝ),
      IsOpen V ∧ x ∈ V ∧ ContinuousOn f V ∧ u =ᵐ[ν.restrict V] f := by
    obtain ⟨V, f, op, mem, cont, eq, _⟩ := data.local_version hB x (by norm_num : (1 : ℝ) < 2)
    exact ⟨V, f, op, mem, cont, eq⟩
  obtain ⟨f, hf, eq⟩ := exists_continuous_version_of_locally coarse
  refine ⟨f, hf, eq, ?_⟩
  intro x y
  have lim : Tendsto (fun C : ℝ => √B * C ^ 2 * dist (a x) (a y)) (𝓝[>] 1)
      (𝓝 (√B * dist (a x) (a y))) := by
    simpa using ((((show Tendsto (fun C : ℝ => C) (𝓝[>] 1) (𝓝 1) from
      nhdsWithin_le_nhds).pow 2).const_mul (√B)).mul_const (dist (a x) (a y)))
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with C hC
  refine paths.dist_le_of_local hf (by positivity) ?_ x y
  intro z
  obtain ⟨V, v, op, mem, cont, eqV, localBound⟩ := data.local_version hB z hC
  have same : EqOn f v V := Measure.eqOn_open_of_ae_eq
    ((show f =ᵐ[ν.restrict V] u from ae_restrict_of_ae eq.symm).trans eqV) op hf.continuousOn cont
  refine ⟨V, op.mem_nhds mem, ?_⟩
  intro z' hz'
  rw [same mem, same hz']
  exact localBound z mem z' hz'

/-- Extend to every point of the completed space. If the labels have dense
image, this extension is determined by the weak limit up to equality. -/
theorem exists_lipschitz_extension (data : HasChartBlockBounds ν μ a w u B) (hB : 0 ≤ B)
    (paths : HasShortCurves a) :
    ∃ F : Z → ℝ, LipschitzWith ⟨√B, Real.sqrt_nonneg _⟩ F ∧ u =ᵐ[ν] F ∘ a := by
  obtain ⟨f, _, eq, bound⟩ := data.exists_sharp_version hB paths
  obtain ⟨F, lip, same⟩ := exists_lipschitz_factor
    (K := ⟨√B, Real.sqrt_nonneg _⟩) (a := a) (f := f) bound
  exact ⟨F, lip, eq.trans (Eventually.of_forall fun x => (same x).symm)⟩

end HasChartBlockBounds

end MeasureTheory
