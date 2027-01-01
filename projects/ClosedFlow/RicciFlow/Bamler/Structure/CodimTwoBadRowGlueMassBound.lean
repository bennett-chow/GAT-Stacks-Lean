/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoBadRowGlueMassProof
import RicciFlow.Analysis.Manifold.EventualImageMeasureCover

/-! # The glue mass bound from the local bound (Lane C)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(a), (f),
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561.

* `CodimTwoBadRowGlueMassBoundLocalStatement E n` (child): every point `z₀` of `ℛ_{-a}` has an
  open neighbourhood `O` such that for every `ε > 0`, eventually, for every Borel `A ⊆ O`,
  `νᵢ_{Tᵢ - a}(ψᵢ(A)) ≤ ∫_A (4πa)^{-n/2} e^{-f∞} dg^∞_{-a} + ε`.
* `codimTwoBadRowGlueMassBound_of_local` proves `CodimTwoBadRowGlueMassBoundStatement E n` over
  it: cover the compact `K'` by finitely many such `O`
  (`eventually_measure_image_le_of_local`).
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

variable (E) in
/-- **Child (the local glue mass bound; Bamler II Theorem 9.31(a), (f)).** In the situation of
`CodimTwoBadRowGlueMassBoundStatement`, every point `z₀` of `ℛ_{-a}` has an open
neighbourhood `O` such that for every `ε > 0`, eventually, for every Borel `A ⊆ O`,
`νᵢ_{Tᵢ - a}(ψᵢ(A)) ≤ ∫_A (4πa)^{-n/2} e^{-f∞} dg^∞_{-a} + ε`.

Why true. `z₀ = φ(a₀, -a)` for a regular chart `φ` with `-a` relatively interior to its times;
take a ball `B` with closure in the target of the chart `c'` of `φ` at `a₀`, and
`O = φ(c'⁻¹(B), -a)`. The slice map of `φ` is an injective local isometry into `ℛ_{-a}`
(`inner_sliceMetric_toSliceManifold`), so both sides are integrals over the parameter set
`e⁻¹(c'(φ_{-a}⁻¹ A)) ⊆ e⁻¹ B̄` for a linear identification `e : E ≃ ℝⁿ`
(`lintegral_image_eq_lintegral_paramDensity_mul`), with integrands `√det Gᵢ · Kᵢ ∘ ψᵢ` and
`√det G^∞ · v^∞`. The Gram matrices converge uniformly on `B̄` (`slice_metric`), so do the
kernels (`limitRowGlueSliceKernel_tendsto`), and `B̄` has finite Haar measure. -/
def CodimTwoBadRowGlueMassBoundLocalStatement (n : ℕ) : Prop :=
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
      ∀ z₀ : MetricFlow.SliceManifold R.flow (-a) n,
        ∃ O : Set (MetricFlow.SliceManifold R.flow (-a) n), IsOpen O ∧ z₀ ∈ O ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
          ∀ A : Set (MetricFlow.SliceManifold R.flow (-a) n),
            @MeasurableSet _ (borel (MetricFlow.SliceManifold R.flow (-a) n)) A → A ⊆ O →
            (X (φ (κ i))).sliceMeasure ((X (φ (κ i))).T - a)
                ((fun z => D.map i (sliceManifoldInclusion R.flow (-a) n z)) '' A) ≤
              (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n)
                (MetricFlow.SliceManifold R.flow (-a) n)
                (MetricFlow.SliceManifold.metric R.flow (-a) n)).withDensity
                (badRowSliceDensity n a (rowSliceGlueLimitPotentialGen R hRC.2.1 a n)) A +
                ENNReal.ofReal ε

/-- **The glue mass bound** (`CodimTwoBadRowGlueMassBoundStatement`) over the local bound
`CodimTwoBadRowGlueMassBoundLocalStatement`: cover `K'` by finitely many of the neighbourhoods
(`eventually_measure_image_le_of_local`). -/
theorem codimTwoBadRowGlueMassBound_of_local {n : ℕ}
    (hloc : CodimTwoBadRowGlueMassBoundLocalStatement.{u} E n) :
    CodimTwoBadRowGlueMassBoundStatement.{u} E n := by
  intro _ hdim Y X htol φ R C hRC a ha w M hwa hlt hS hI hIn hcompat κ hκ D hmem
  have := sliceManifold_sigmaCompactSpace hRC.2.1 (-a) n
  let _ : MeasurableSpace (MetricFlow.SliceManifold R.flow (-a) n) := borel _
  have : BorelSpace (MetricFlow.SliceManifold R.flow (-a) n) := ⟨rfl⟩
  intro K' hK' ε hε
  exact RicciFlow.Analysis.Manifold.eventually_measure_image_le_of_local
    (fun i => (X (φ (κ i))).sliceMeasure ((X (φ (κ i))).T - a))
    (fun i z => D.map i (sliceManifoldInclusion R.flow (-a) n z)) _ hK'
    (fun z _ => hloc hdim Y X htol φ R C hRC a ha w M hwa hlt hS hI hIn hcompat κ hκ D hmem z)
    hε

end RicciFlow.Bamler.Structure
