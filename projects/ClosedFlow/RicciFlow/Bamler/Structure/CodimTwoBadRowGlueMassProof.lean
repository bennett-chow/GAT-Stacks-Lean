/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoBadRowGluePotentialProof
import RicciFlow.Bamler.Structure.LimitRowConvergentPointFloorProof

/-! # The bad-row slice mass and the density bound, over two named children (Lane C)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(a), (f),
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561.

* `codimTwoBadRowSliceMassAlong_of_child` proves `CodimTwoBadRowSliceMassAlongStatement E n`
  over the child `CodimTwoBadRowSliceDensityMassStatement E n` (`∫_{ℛ_{-a}} v^∞ dg^∞_{-a} ≤ 1`).
  *Proved here*: on the window `(-a - 1, 0)` (`exists_setting_restrict`) every point of
  `ℛ_{-a}` lies in `ℛ*` (`limitRowRegularStar`), so `v^∞ > 0` there
  (`limitRowStarDensityPos`) and `(4πa)^{-n/2} e^{-f∞} = v^∞`
  (`heatNormalizationGen_mul_exp_neg_rowSliceGlueLimitPotentialGen`).
* `codimTwoBadRowGlueMass_of_children` proves `CodimTwoBadRowGlueMassStatement E n` over the
  same child and `CodimTwoBadRowGlueMassBoundStatement E n` (the bound
  `νᵢ(ψᵢ(A)) ≤ ∫_A v^∞ + ε` for the explicit `f∞`, glued maps along any `κ`). *Proved here*: a
  `C^∞_loc` limit `f` of the potentials through the slices of `D` equals `f∞`
  (`MapCInfConvergenceOnCompacts.unique` against `codimTwoBadRowGluePotentialAlong` at
  `κ = id`, in the chart at each point).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-! ## The children -/

variable (E) in
/-- **Child (the mass of `v^∞` on `ℛ_{-a}` is at most one; Bamler II Theorem 9.31(a), (f),
journal Theorem 9.12(d)).** Along an `𝔽`-limit of bad rows, at an age `a ∈ (1, 2)`,
`∫_{ℛ_{-a}} v^∞ dg^∞_{-a} ≤ 1` with `v^∞ = limitRowStarDensity`.

Why true. In every regular chart `c` with `-a` relatively interior to its times,
`(c_{-a})^* ν^∞_{-a} = v^∞ dg_{-a}` (`limitRowStarDensity_density_eq`), and the slice map of `c`
into `ℛ_{-a}` is an injective local isometry (`isLocalDiffeomorph_toSliceManifold`,
`inner_sliceMetric_toSliceManifold`), so on its open image `U_c` the measure `v^∞ dg^∞_{-a}`
is the pull back of `ν^∞_{-a}` (`riemannianVolumeMeasure_image_eq_of_injective_local_isometry`,
`measure_image_slice_of_sigmaCompact`). Countably many `U_c` cover the σ-compact `ℛ_{-a}`;
on the disjoint pieces `U_{c_k} ∖ ⋃_{j<k} U_{c_j}` the images in the slice `𝒳_{-a}` are disjoint
and measurable (`measurableEmbedding_slice_of_sigmaCompact`), so the integral is at most
`ν^∞_{-a}(𝒳_{-a}) = 1`. -/
def CodimTwoBadRowSliceDensityMassStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      ∀ hRC : IsBadRowSlabLimit X φ R C, ∀ a ∈ Ioo (1 : ℝ) 2,
      haveI := sliceManifold_sigmaCompactSpace hRC.2.1 (-a) n
      (∫⁻ z, ENNReal.ofReal
          (limitRowStarDensity R hRC.2.1 (sliceManifoldInclusion R.flow (-a) n z))
          ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n)
            (MetricFlow.SliceManifold R.flow (-a) n)
            (MetricFlow.SliceManifold.metric R.flow (-a) n)) ≤ 1

variable (E) in
/-- **Child (the row measures of chart images are bounded by the limit density; Bamler II
Theorem 9.31(a), (f)).** In the situation of `CodimTwoBadRowGluePotentialAlongStatement`
(glued maps `D` along any `κ` whose `ℛ*` contains `ℛ_{-a}`), for every compact `K' ⊆ ℛ_{-a}` and
`ε > 0`, eventually, for every measurable `A ⊆ K'`,
`νᵢ_{Tᵢ - a}(ψᵢ(A)) ≤ ∫_A (4πa)^{-n/2} e^{-f∞} dg^∞_{-a} + ε`.

Why true. Eventually `K' ⊆ ι⁻¹(Uᵢ)` (`exhausts`); there `Fᵢ = ψᵢ ∘ ι` is smooth and injective
(`slice_smooth`, `injOn`) between manifolds of the same dimension `n = dim E`, with
`Fᵢ^* gᵢ(Tᵢ - a) → g^∞_{-a}` uniformly on `K'` (`slice_metric`), so `Fᵢ` is an injective local
diffeomorphism near `K'` and the area formula gives
`νᵢ(Fᵢ(A)) = ∫_A Kᵢ(pᵢ, Tᵢ; Fᵢ ·, Tᵢ - a) J(Fᵢ) dg^∞_{-a}` with Jacobian
`J(Fᵢ) = √det(g^∞⁻¹ Fᵢ^* gᵢ) → 1` uniformly on `K'`. The kernels converge uniformly on `K'` to
`v^∞ = (4πa)^{-n/2} e^{-f∞}` (`limitRowGlueSliceKernel_tendsto`), so the integrands converge
uniformly on `K'`, and since `vol(K') < ∞` the error is `≤ ε` uniformly in `A ⊆ K'`. -/
def CodimTwoBadRowGlueMassBoundStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      ∀ hRC : IsBadRowSlabLimit X φ R C, ∀ a ∈ Ioo (1 : ℝ) 2, ∀ (w : ℝ) (M : ℕ), w < -a →
      (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
      Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
        (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
        (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow (fun i => (X i).toLimitRow) φ R M w))
        (κ : ℕ → ℕ), StrictMono κ →
      ∀ D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat κ,
      (∀ z : MetricFlow.SliceManifold R.flow (-a) n, sliceManifoldInclusion R.flow (-a) n z ∈
        limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat) →
      haveI := sliceManifold_sigmaCompactSpace hRC.2.1 (-a) n
      ∀ K' : Set (MetricFlow.SliceManifold R.flow (-a) n), IsCompact K' →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
          ∀ A : Set (MetricFlow.SliceManifold R.flow (-a) n),
            @MeasurableSet _ (borel (MetricFlow.SliceManifold R.flow (-a) n)) A → A ⊆ K' →
            (X (φ (κ i))).sliceMeasure ((X (φ (κ i))).T - a)
                ((fun z => D.map i (sliceManifoldInclusion R.flow (-a) n z)) '' A) ≤
              (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n)
                (MetricFlow.SliceManifold R.flow (-a) n)
                (MetricFlow.SliceManifold.metric R.flow (-a) n)).withDensity
                (badRowSliceDensity n a (rowSliceGlueLimitPotentialGen R hRC.2.1 a n)) A +
                ENNReal.ofReal ε

/-! ## The density of the explicit potential -/

/-- **On `ℛ_{-a}` the density of `f∞` is `v^∞`**: along an `𝔽`-limit of bad rows, at an age
`a ∈ (1, 2)`, `(4πa)^{-n/2} e^{-f∞} = v^∞` at every point of `ℛ_{-a}`. -/
theorem badRowSliceDensity_rowSliceGlueLimitPotentialGen [NeZero (Module.finrank ℝ E)] {n : ℕ}
    {Y : ℝ} {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
    (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))}
    (hRC : IsBadRowSlabLimit X φ R C) {a : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2)
    (z : MetricFlow.SliceManifold R.flow (-a) n) :
    badRowSliceDensity n a (rowSliceGlueLimitPotentialGen R hRC.2.1 a n) z =
      ENNReal.ofReal
        (limitRowStarDensity R hRC.2.1 (sliceManifoldInclusion R.flow (-a) n z)) := by
  have hZ : IsLimitRowSlabLimit (fun i => (X i).toLimitRow) φ R C :=
    isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  have htolZ : Tendsto (fun i => ((X i).toLimitRow).tolerance) atTop (𝓝 0) := htol
  have ha0 : 0 < a := by linarith [ha.1]
  obtain ⟨N, hN⟩ := hZ.exists_setting_restrict htolZ (-a - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by linarith) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hstar : sliceManifoldInclusion R.flow (-a) n z ∈
      limitRowStar (fun i => (X i).toLimitRow) φ R C N (-a - 1) hI hIn hcompat :=
    mem_limitRowStar_of_regularStar (limitRowRegularStar.{u} E) htolZ hZ hS hI hIn hcompat
      (z : R.flow.regularPart).2
      (by
        rw [show ((sliceManifoldInclusion R.flow (-a) n z).time : ℝ) = -a from
          MetricFlow.SliceManifold.time_val z]
        exact ⟨by linarith, by linarith⟩)
  have hpos : 0 < limitRowStarDensity R hRC.2.1 (sliceInclusionGen R.flow (-a) n z) :=
    limitRowStarDensityPos Y (fun i => (X i).toLimitRow) htolZ φ R C hZ (-a - 1) N hlt hS hI
      hIn hcompat _ hstar
  have h := heatNormalizationGen_mul_exp_neg_rowSliceGlueLimitPotentialGen R hRC.2.1 ha0 n z
    hpos
  have h4 : 0 < 4 * Real.pi * a := by positivity
  have e : Real.exp (-rowSliceGlueLimitPotentialGen R hRC.2.1 a n z) /
      (4 * Real.pi * a) ^ ((n : ℝ) / 2) =
      heatNormalizationGen n a * Real.exp (-rowSliceGlueLimitPotentialGen R hRC.2.1 a n z) := by
    rw [heatNormalizationGen, Real.inv_rpow h4.le, div_eq_inv_mul]
  unfold badRowSliceDensity
  rw [e, h]
  rfl

/-! ## The parents -/

/-- **The finite mass of the explicit limit density** (`CodimTwoBadRowSliceMassAlongStatement`)
over the child `CodimTwoBadRowSliceDensityMassStatement`. -/
theorem codimTwoBadRowSliceMassAlong_of_child {n : ℕ}
    (hmass : CodimTwoBadRowSliceDensityMassStatement.{u} E n) :
    CodimTwoBadRowSliceMassAlongStatement.{u} E n := by
  intro _ hdim Y X htol φ R C hRC a ha
  have h1 := hmass hdim Y X htol φ R C hRC a ha
  refine ne_top_of_le_ne_top ENNReal.one_ne_top (le_of_eq_of_le ?_ h1)
  exact lintegral_congr fun z => badRowSliceDensity_rowSliceGlueLimitPotentialGen htol hRC ha z

/-- **The mass and density bound** (`CodimTwoBadRowGlueMassStatement`, clauses (2), (3)) over
the children `CodimTwoBadRowSliceDensityMassStatement` and
`CodimTwoBadRowGlueMassBoundStatement`. -/
theorem codimTwoBadRowGlueMass_of_children {n : ℕ}
    (hmass : CodimTwoBadRowSliceDensityMassStatement.{u} E n)
    (hbound : CodimTwoBadRowGlueMassBoundStatement.{u} E n) :
    CodimTwoBadRowGlueMassStatement.{u} E n := by
  intro _ hdim Y X htol φ R C hRC a ha w M hwa hlt hS hI hIn hcompat D hmem f _ hconv
  -- the limit `f` is the explicit `f∞`
  have hpot := codimTwoBadRowGluePotentialAlong.{u} (E := E) hdim Y X htol φ R C hRC a ha w M
    hwa hlt hS hI hIn hcompat id strictMono_id D hmem
  have hf : f = rowSliceGlueLimitPotentialGen R hRC.2.1 a n := by
    funext z
    set c := chartAt (EuclideanSpace ℝ (Fin n)) z
    have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) (MetricFlow.SliceManifold R.flow (-a) n) :=
      chart_mem_atlas _ z
    have hz : c z ∈ c.target := c.map_source (mem_chart_source _ z)
    have h := MapCInfConvergenceOnCompacts.unique (hconv c hc) (hpot c hc) ⟨hz, hz⟩
    simp only [c.left_inv (mem_chart_source _ z)] at h
    exact h
  subst hf
  refine ⟨codimTwoBadRowSliceMassAlong_of_child hmass hdim Y X htol φ R C hRC a ha, ?_⟩
  exact hbound hdim Y X htol φ R C hRC a ha w M hwa hlt hS hI hIn hcompat id strictMono_id D hmem

end RicciFlow.Bamler.Structure
