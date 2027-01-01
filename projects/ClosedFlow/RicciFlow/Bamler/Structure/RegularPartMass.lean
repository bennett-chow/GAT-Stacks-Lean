/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularPartEngine
import RicciFlow.Bamler.Structure.CodimTwoAlmostStaticGeneric
import RicciFlow.Bamler.Regularity.CurvatureRadiusContinuity
import RicciFlow.Bamler.Structure.RegularPartMassMeasurable

/-! # The single-time mass of the small-radius set on the regular part

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 5911 and 5946–5949, with
`Cor_RRstar_RR` (line 5264): at an age `a > 0` with `ν^∞_{-a}(𝒮_{-a}) = 0`, a compact
`K ⊆ ℛ_{-a}` carries almost all `ν^∞_{-a}`-mass, and the row points of curvature radius at
least `r₀` at time `Tᵢ - a` carry, in the limit, at least the mass of `K`.

The frozen `RegularPartSmallRadiusMassStatement E n` is closed here
(`regularPartSmallRadiusMass_of_capture`) over one named child:

* `RegularPartCompactCaptureStatement E n` (**Paper II, Theorem 9.31, with `ℛ* = ℛ`**): for a
  compact `K ⊆ ℛ_{-a}` there is `r₀ > 0` such that, for every `ε > 0`, eventually
  `ν^∞_{-a}(K) ≤ νᵢ_{Tᵢ - a}{r_Rm ≥ r₀} + ε`.

Proved here: the inner regularity of `ν^∞_{-a}` on the Polish slice (a compact subset of the
complement of a measurable null hull of `𝒮_{-a}` of mass `> 1 - η/2`), that this compact set
lies in `ℛ_{-a}`, that the row measures at `Tᵢ - a` are probability measures once
`a ≤ toleranceᵢ⁻¹`, that `{r_Rm ≥ r₀}` is closed in the row (`continuousOn_curvatureRadius`),
and the complement arithmetic.

With the measurability in time (`rowSmallRadiusMassMeasurable`, proved) this gives
`regularPartSmallRadiusAtAge_of_capture` and `regularPartSmoothConvergence_of_capture`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

variable (E) in
/-- **Child (compact capture on the regular part; Paper II, Theorem 9.31, with `ℛ* = ℛ` from
Bamler III `Cor_RRstar_RR`, l.5264; used at lines 5911 and 5946–5949).** Along an `𝔽`-limit
`(φ, R, C)` of bad rows with tolerances tending to zero, at an age `a > 0`, for every compact
set `K` of regular points of the slice `R_{-a}` there is a radius `r₀ > 0` such that for every
`ε > 0`, eventually `ν^∞_{-a}(K) ≤ νᵢ_{Tᵢ - a}{r_Rm ≥ r₀} + ε`.

*Why true.* `K` has an open neighbourhood `U` with compact closure in `ℛ_{-a} = ℛ*_{-a}`.
Theorem 9.31 gives diffeomorphisms `ψᵢ` from a space-time neighbourhood of `Ū × {-a}` into
the rows with `C^∞_loc` convergence of the pulled back metrics and of the conjugate heat
kernels. The curvature bound on that neighbourhood, and the fact that row balls of a small
uniform radius about `ψᵢ(Ū)` stay in the chart images, give `r_Rm ≥ r₀` on `ψᵢ(Ū)`; the
densities and the volume forms converge uniformly on `Ū`, so
`νᵢ(ψᵢ(Ū)) → ν^∞_{-a}(Ū) ≥ ν^∞_{-a}(K)`. -/
def RegularPartCompactCaptureStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a : ℝ, 0 < a → ∀ ht : -a ∈ R.times,
      ∀ K : Set (R.flow.Slice ⟨-a, ht⟩), IsCompact K →
        (∀ y ∈ K, (⟨⟨-a, ht⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) →
        ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
          (R.conjugate.probability ⟨-a, ht⟩ : Measure (R.flow.Slice ⟨-a, ht⟩)) K ≤
            (X (φ k)).sliceMeasure ((X (φ k)).T - a)
              {x | ENNReal.ofReal r₀ ≤ curvatureRadius (X (φ k)).S x ((X (φ k)).T - a)} +
              ENNReal.ofReal ε

namespace CodimTwoBadRowGen

variable {n : ℕ} {Y : ℝ}

/-- Once `a ≤ tolerance⁻¹`, the row measure at time `T - a` is a probability measure and the
points of curvature radius at least `r₀` form a measurable set. -/
theorem sliceMeasure_prob_and_measurable (Z : CodimTwoBadRowGen.{u} E n Y) {a : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ Z.tolerance⁻¹) (r₀ : ℝ) :
    IsProbabilityMeasure (Z.sliceMeasure (Z.T - a)) ∧
      MeasurableSet {x : Z.M | ENNReal.ofReal r₀ ≤ curvatureRadius Z.S x (Z.T - a)} := by
  have hs : splittingStart Z.T Z.tolerance 1 ≤ Z.T - a := by
    simp only [splittingStart, one_pow, mul_one]
    linarith
  refine ⟨Z.heatKernel.isProbabilityMeasure_conjugate hs (by linarith) le_rfl Z.p, ?_⟩
  have htD : Z.T - a ∈ Z.D.carrier := Z.window ⟨hs, by linarith⟩
  have hc : Continuous fun x : Z.M => curvatureRadius Z.S x (Z.T - a) := by
    have h := (continuousOn_curvatureRadius Z.S Z.isSolutionOn Z.interval
      Z.regular).comp_continuous (Continuous.prodMk_right (Z.T - a))
      (fun x => ⟨htD, mem_univ x⟩)
    exact h
  exact (isClosed_le continuous_const hc).measurableSet

end CodimTwoBadRowGen

/-- **`RegularPartSmallRadiusMassStatement` over the compact capture child.** -/
theorem regularPartSmallRadiusMass_of_capture {n : ℕ}
    (hcap : RegularPartCompactCaptureStatement.{u} E n) :
    RegularPartSmallRadiusMassStatement.{u} E n := by
  intro _ hdim Y X hlim φ R C hX a ha hnull η hη
  have ht : -a ∈ R.times := by
    rw [hX.2.1]
    exact mem_Iic.2 (by linarith)
  let ν : Measure (R.flow.Slice ⟨-a, ht⟩) := (R.conjugate.probability ⟨-a, ht⟩ : Measure _)
  let S : Set (R.flow.Slice ⟨-a, ht⟩) :=
    {x | (⟨⟨-a, ht⟩, x⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart}
  have hS : ν S = 0 := hnull ht
  have hS'm := measurableSet_toMeasurable ν S
  have hS'0 : ν (toMeasurable ν S) = 0 := by rw [measure_toMeasurable]; exact hS
  have hcompl : ν (toMeasurable ν S)ᶜ = 1 := by
    rw [measure_compl hS'm (measure_ne_top ν _), hS'0, measure_univ, tsub_zero]
  have hη2 : (0 : ℝ) < η / 2 := by linarith
  obtain ⟨K, hKsub, hKc, hlt⟩ := hS'm.compl.exists_isCompact_lt_add (μ := ν)
    (measure_ne_top ν _) (ENNReal.ofReal_pos.2 hη2).ne'
  have hKreg : ∀ y ∈ K, (⟨⟨-a, ht⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart := by
    intro y hy
    by_contra h
    exact hKsub hy (subset_toMeasurable ν S h)
  obtain ⟨r₀, hr₀, hev⟩ := hcap hdim Y X hlim φ R C hX a ha ht K hKc hKreg
  refine ⟨r₀, hr₀, ?_⟩
  have htol : ∀ᶠ k in atTop, (X (φ k)).tolerance < a⁻¹ :=
    (hlim.comp hX.1.tendsto_atTop).eventually (gt_mem_nhds (inv_pos.2 ha))
  filter_upwards [hev (η / 2) hη2, htol] with k hk hk'
  have hat : a ≤ (X (φ k)).tolerance⁻¹ :=
    ((lt_inv_comm₀ (X (φ k)).tolerance_mem.1 ha).1 hk').le
  obtain ⟨hprob, hGm⟩ := (X (φ k)).sliceMeasure_prob_and_measurable ha.le hat r₀
  have hset : {x | curvatureRadius (X (φ k)).S x ((X (φ k)).T - a) < ENNReal.ofReal r₀} =
      {x | ENNReal.ofReal r₀ ≤ curvatureRadius (X (φ k)).S x ((X (φ k)).T - a)}ᶜ := by
    ext x
    exact (not_le (α := ℝ≥0∞)).symm
  rw [hset, measure_compl hGm (measure_ne_top _ _), measure_univ]
  refine tsub_le_iff_right.2 ?_
  have hhalf : ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) = ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_add hη2.le hη2.le]
    ring_nf
  calc (1 : ℝ≥0∞) = ν (toMeasurable ν S)ᶜ := hcompl.symm
    _ ≤ ν K + ENNReal.ofReal (η / 2) := hlt.le
    _ ≤ (X (φ k)).sliceMeasure ((X (φ k)).T - a)
          {x | ENNReal.ofReal r₀ ≤ curvatureRadius (X (φ k)).S x ((X (φ k)).T - a)} +
          ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by gcongr
    _ = _ := by rw [add_assoc, hhalf, add_comm]

/-- **`RegularPartSmallRadiusAtAgeStatement` over the compact capture child.** -/
theorem regularPartSmallRadiusAtAge_of_capture {n : ℕ}
    (hM : RegularPartCompactCaptureStatement.{u} E n) :
    RegularPartSmallRadiusAtAgeStatement.{u} E n :=
  regularPartSmallRadiusAtAge_of_children (regularPartSmallRadiusMass_of_capture hM)

/-- **`RegularPartSmoothConvergenceStatement` over the scalar capture and the compact capture
children** (the measurability child is proved). -/
theorem regularPartSmoothConvergence_of_capture {n : ℕ}
    (hcap : RegularScaleScalarCaptureStatement.{u} E n)
    (hM : RegularPartCompactCaptureStatement.{u} E n) :
    RegularPartSmoothConvergenceStatement.{u} E n :=
  regularPartSmoothConvergence_of_children hcap (regularPartSmallRadiusMass_of_capture hM)
    rowSmallRadiusMassMeasurable

end RicciFlow.Bamler.Structure
