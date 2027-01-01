/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenGlueMetricTimeVariationProof
import RicciFlow.Analysis.Calculus.CInfConvergenceOfBounds
import RicciFlow.Analysis.Calculus.PointwiseOfLocalL2

/-! # The Ricci decay child over interior bounds and `L²` decay

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561 (the rows are almost static
at scale one), with Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence`
(Theorem 9.31) for the glued maps.

`rowSliceGlueRicciDecayGen_of_children` proves `RowSliceGlueRicciDecayStatementGen E n k Δ`
(`RowSliceGenGlueMetricTimeVariationProof.lean`) over two children with the same binders. Write
`R_i(σ, z, v, w) = Ric_{g_i(-a + σ)}(dF_i v, dF_i w)(F_i z)` (`rowRicciCoord`), `F_i` the slice
`ψ_i(φ(c'⁻¹ ·, -a))` of the glued maps.

* `RowSliceGlueRicciBoundsStatementGen` (interior estimates, Hamilton/Shi): for every compact
  `K' ⊆ c'.target` there is `η > 0` such that on every compact subset of
  `[-η, η] × K' × ℝⁿ × ℝⁿ` the `R_i` are eventually smooth with every derivative eventually
  bounded.
* `RowSliceGlueRicciL2DecayStatementGen` (almost staticity, Bamler-specific): for every compact
  `K' ⊆ c'.target` there is `η > 0` with `∫_{[-η, η] × K' × B̄_ρ × B̄_ρ} R_i² → 0` for every `ρ`.

*Proved here.* Choose a compact `K'` with `K ⊆ int K' ⊆ K' ⊆ c'.target`, take the smaller of the
two `η`, and work on the open set `W = (-η, η) × int K' × ℝⁿ × ℝⁿ`. The generic
`RicciFlow.Analysis.tendsto_zero_of_lintegral_sq` (local `L²` decay plus a Lipschitz bound give
pointwise decay) gives `R_i → 0` pointwise on `W`; the generic
`RicciFlow.Analysis.mapCInfConvergenceOnCompacts_of_bounds` (Arzelà–Ascoli: pointwise limit plus
derivative bounds on compacta give `C^∞` convergence on compacta) gives `C^p` decay on the
compact `[-η/2, η/2] × K × B̄₁ × B̄₁ ⊆ W`.

## Why the children are true (paper)

*Bounds.* By `exhausts` the slice of `K'` at time `-a` eventually lies in the open domains
`U_i` of `ψ_i`, so `F_i ∘ c'⁻¹` is eventually smooth near `K'` (`slice_smooth`) and injective
(`injOn`). `radius_lower` (two-sided parabolic curvature radius `≥ r` at `(F_i z, -a)`) bounds
`|Rm|` on `F_i(K') × [-a - r², -a + r²]`, and `slice_metric` gives `C^∞` convergence of
`F_i^* g_i(-a)` to the positive limit `g^∞_{-a}`. Hamilton's coordinate lemma with Shi's
estimates (`ricciFlowChartMetricFamilyBound`, `HamiltonChartAssembly.lean`) then bounds every
derivative of the coordinate metrics `F_i^* g_i(-a + σ)` on compacta of `(-ρ², ρ²) × int K'`
(`ρ < r`), uniformly elliptic there; by naturality (`ricciTensor_pull_eq_ricciJetFormula`)
`R_i` is the smooth jet expression `ricciJetFormula` of their `2`-jets, bilinear in `(v, w)`.
Take `η < ρ²`, `η < 1`.

*`L²` decay.* The rows are `(δ_i, 1)`-static with `δ_i → 0` (`SplitStaticRows.static`), so
`∫_{-a-η}^{-a+η} ∫ |Ric|² dν_t dt → 0` (`[-a - η, -a + η] ⊆ [-δ_i⁻¹, -δ_i]` eventually; cf.
`thm1560RicciEnergyVanishes_of_static`). On `F_i(K')` at the times `-a + σ`, `|σ| ≤ η`, the
conjugate kernel density is `≥ c > 0` (`density_lower` on the compact slice of `K'`), the
Jacobian of `F_i` w.r.t. `g_i(-a + σ)` is bounded below and `|dF_i v|_{g_i(-a+σ)} ≤ Λ |v|` (the
uniform ellipticity and bounds above), and `F_i` is injective on `K'`. Hence
`R_i² ≤ Λ⁴ ρ⁴ |Ric|²(F_i z)` and `∫_{K'} |Ric|²(F_i z) dz ≤ C ∫ |Ric|² dν_{-a+σ}`, so the
integral is `≤ C' ρ⁴ |B̄_ρ|² ∫∫ |Ric|² dν dt → 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (interior bounds of the row Ricci coordinates).** Same binders as
`RowSliceGlueRicciDecayStatementGen`; for every compact `K' ⊆ c'.target` there is `η > 0` such
that on every compact `Q ⊆ [-η, η] × K' × ℝⁿ × ℝⁿ` the coordinate expressions
`R_i = rowRicciCoord` are eventually smooth, with every derivative eventually bounded.

Why it is true: see the module docstring (`exhausts`, `slice_smooth`, `slice_metric`,
`radius_lower`, Hamilton's coordinate lemma with Shi's estimates, naturality of `Ric`). -/
def RowSliceGlueRicciBoundsStatementGen (n k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = n, ∀ hn : 0 < n, WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  ∀ htime : (∀ i, (X i).time = 0),
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ R : MetricFlowPair.{u} (Iic (0 : ℝ)), R.times = Iic 0 →
    R.flow.IsFutureContinuous →
    (∀ J ⊆ Iic (0 : ℝ),
      R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) →
    R.HasSingletonSlice 0 →
  ∀ C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ)),
    (∀ s, CompleteSpace (C.Space s)) → (∀ s, TopologicalSpace.SeparableSpace (C.Space s)) →
    ConvergesWithinOnCompacts (rowSlabFamily X hrows.hasRegularKernelSlab φ R) C ∅ →
  ∀ a : ℝ, a ∈ Icc (1 : ℝ) 2 →
  ∀ (b : ℝ) (M : ℕ), b < -a → (∀ j, (hrows.limitRow (φ (j + M))).shiftStart < b) →
    Setting (limitRowWindow hrows.limitRow φ R M b)
      (limitRowWindowCorrespondence hrows.limitRow φ R (hrows.pkbCorrespondence htime C) M b)
      (∅ ∩ Ioo b 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o, (limitRowWindow hrows.limitRow φ R M b o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow hrows.limitRow φ R M b o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow hrows.limitRow φ R M b)),
  ∀ κ : ℕ → ℕ, StrictMono κ →
  ∀ D : LimitRowSpacetimeMapsAlong' hrows.limitRow φ R (hrows.pkbCorrespondence htime C)
    M b hI hIn hcompat κ,
  (∀ z : MetricFlow.SliceManifold R.flow (-a) n, sliceInclusionGen R.flow (-a) n z ∈
    limitRowStar hrows.limitRow φ R (hrows.pkbCorrespondence htime C) M b hI hIn hcompat) →
  ∀ (φc : R.flow.RegularChart) (ht : -a ∈ φc.openTimes), φc.dim = n →
  ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin φc.dim)) φc.Carrier,
    ∀ K ⊆ c'.target, IsCompact K → ∃ η : ℝ, 0 < η ∧
      ∀ Q : Set (ℝ × EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) ×
          EuclideanSpace ℝ (Fin φc.dim)),
        IsCompact Q → Q ⊆ Icc (-η) η ×ˢ (K ×ˢ univ) →
        (∀ᶠ i in atTop, ∀ q ∈ Q, ContDiffAt ℝ ∞ (rowRicciCoord (X (φ (κ i))) (-a)
          (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c') q) ∧
        ∀ r : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ q ∈ Q,
          ‖iteratedFDeriv ℝ r (rowRicciCoord (X (φ (κ i))) (-a)
          (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c') q‖ ≤ C

variable (E) in
/-- **Child (`L²` decay of the row Ricci coordinates).** Same binders as
`RowSliceGlueRicciDecayStatementGen`; for every compact `K' ⊆ c'.target` there is `η > 0` such
that `∫_{[-η, η] × K' × B̄_ρ × B̄_ρ} R_i² → 0` for every `ρ`, with `R_i = rowRicciCoord`.

Why it is true: see the module docstring (almost staticity at scale one with `δ_i → 0`, the
kernel floor `density_lower`, injectivity `injOn`, and the metric bounds of the bounds child).
-/
def RowSliceGlueRicciL2DecayStatementGen (n k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = n, ∀ hn : 0 < n, WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  ∀ htime : (∀ i, (X i).time = 0),
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ R : MetricFlowPair.{u} (Iic (0 : ℝ)), R.times = Iic 0 →
    R.flow.IsFutureContinuous →
    (∀ J ⊆ Iic (0 : ℝ),
      R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) →
    R.HasSingletonSlice 0 →
  ∀ C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ)),
    (∀ s, CompleteSpace (C.Space s)) → (∀ s, TopologicalSpace.SeparableSpace (C.Space s)) →
    ConvergesWithinOnCompacts (rowSlabFamily X hrows.hasRegularKernelSlab φ R) C ∅ →
  ∀ a : ℝ, a ∈ Icc (1 : ℝ) 2 →
  ∀ (b : ℝ) (M : ℕ), b < -a → (∀ j, (hrows.limitRow (φ (j + M))).shiftStart < b) →
    Setting (limitRowWindow hrows.limitRow φ R M b)
      (limitRowWindowCorrespondence hrows.limitRow φ R (hrows.pkbCorrespondence htime C) M b)
      (∅ ∩ Ioo b 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o, (limitRowWindow hrows.limitRow φ R M b o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow hrows.limitRow φ R M b o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow hrows.limitRow φ R M b)),
  ∀ κ : ℕ → ℕ, StrictMono κ →
  ∀ D : LimitRowSpacetimeMapsAlong' hrows.limitRow φ R (hrows.pkbCorrespondence htime C)
    M b hI hIn hcompat κ,
  (∀ z : MetricFlow.SliceManifold R.flow (-a) n, sliceInclusionGen R.flow (-a) n z ∈
    limitRowStar hrows.limitRow φ R (hrows.pkbCorrespondence htime C) M b hI hIn hcompat) →
  ∀ (φc : R.flow.RegularChart) (ht : -a ∈ φc.openTimes), φc.dim = n →
  ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin φc.dim)) φc.Carrier,
    ∀ K ⊆ c'.target, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ ρ : ℝ,
      Tendsto (fun i => ∫⁻ q in Icc (-η) η ×ˢ (K ×ˢ
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin φc.dim)) ρ ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin φc.dim)) ρ)),
        ENNReal.ofReal ((rowRicciCoord (X (φ (κ i))) (-a)
          (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c') q ^ 2)) atTop (𝓝 0)

/-! ## The parent -/

/-- **The Ricci decay child over the bounds and `L²` decay children.** -/
theorem rowSliceGlueRicciDecayGen_of_children {n k Δ : ℕ}
    (hB : RowSliceGlueRicciBoundsStatementGen.{u} E n k Δ)
    (hL : RowSliceGlueRicciL2DecayStatementGen.{u} E n k Δ) :
    RowSliceGlueRicciDecayStatementGen.{u} E n k Δ := by
  intro hdim hn0 hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv a
    ha b M hb hlt hS hI hIn hcompat κ hκ D hmem φc ht hn c' hc' K hKc hK
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨K', hK'c, hKK', hK't⟩ := exists_compact_between hK c'.open_target hKc
  obtain ⟨η₁, hη₁, hB'⟩ := hB hdim hn0 hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C
    hCc hCs hconv a ha b M hb hlt hS hI hIn hcompat κ hκ D hmem φc ht hn c' hc' K' hK't hK'c
  obtain ⟨η₂, hη₂, hL'⟩ := hL hdim hn0 hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C
    hCc hCs hconv a ha b M hb hlt hS hI hIn hcompat κ hκ D hmem φc ht hn c' hc' K' hK't hK'c
  set η := min η₁ η₂ with hηdef
  have hη : 0 < η := lt_min hη₁ hη₂
  set Rf := fun i => rowRicciCoord (X (φ (κ i))) (-a)
    (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) c' with hRf
  set W : Set (ℝ × EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim) ×
      EuclideanSpace ℝ (Fin φc.dim)) :=
    Ioo (-η) η ×ˢ (interior K' ×ˢ univ) with hWdef
  have hWo : IsOpen W := isOpen_Ioo.prod (isOpen_interior.prod isOpen_univ)
  have hW₁ : W ⊆ Icc (-η₁) η₁ ×ˢ (K' ×ˢ univ) := by
    rintro q ⟨hσ, hz, -⟩
    exact ⟨⟨by linarith [hσ.1, min_le_left η₁ η₂], by linarith [hσ.2, min_le_left η₁ η₂]⟩,
      interior_subset hz, mem_univ _⟩
  have hsm : ∀ Q ⊆ W, IsCompact Q → ∀ᶠ i in atTop, ∀ q ∈ Q, ContDiffAt ℝ ∞ (Rf i) q :=
    fun Q hQW hQ => (hB' Q hQ (hQW.trans hW₁)).1
  have hbd : ∀ Q ⊆ W, IsCompact Q → ∀ r : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ q ∈ Q,
      ‖iteratedFDeriv ℝ r (Rf i) q‖ ≤ C :=
    fun Q hQW hQ r => (hB' Q hQ (hQW.trans hW₁)).2 r
  have h0 : ∀ q ∈ W, Tendsto (fun i => Rf i q) atTop (𝓝 0) := by
    have i1 : (volume : Measure (EuclideanSpace ℝ (Fin φc.dim))).IsOpenPosMeasure :=
      inferInstance
    have i1' : SFinite (volume : Measure (EuclideanSpace ℝ (Fin φc.dim))) := inferInstance
    have i2 : (volume : Measure (EuclideanSpace ℝ (Fin φc.dim) ×
      EuclideanSpace ℝ (Fin φc.dim))).IsOpenPosMeasure := inferInstance
    have i2' : SFinite (volume : Measure (EuclideanSpace ℝ (Fin φc.dim) ×
      EuclideanSpace ℝ (Fin φc.dim))) := inferInstance
    have i3 : (volume : Measure (EuclideanSpace ℝ (Fin φc.dim) ×
      EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim))).IsOpenPosMeasure :=
      inferInstance
    have i3' : SFinite (volume : Measure (EuclideanSpace ℝ (Fin φc.dim) ×
      EuclideanSpace ℝ (Fin φc.dim) × EuclideanSpace ℝ (Fin φc.dim))) := inferInstance
    refine RicciFlow.Analysis.tendsto_zero_of_lintegral_sq volume hWo
      (fun Q hQW hQ => (hsm Q hQW hQ).mono fun i hi q hq => (hi q hq).differentiableAt
        (by simp)) (fun Q hQW hQ => ?_) (fun q hq => ?_)
    · obtain ⟨L, hL⟩ := hbd Q hQW hQ 1
      exact ⟨L, hL.mono fun i hi q hq => by rw [← norm_iteratedFDeriv_one]; exact hi q hq⟩
    · set ρ := ‖q.2.2.1‖ + ‖q.2.2.2‖ + 1 with hρ
      refine ⟨Icc (-η₂) η₂ ×ˢ (K' ×ˢ (Metric.closedBall 0 ρ ×ˢ Metric.closedBall 0 ρ)), ?_, ?_⟩
      · refine prod_mem_nhds (Icc_mem_nhds ?_ ?_) (prod_mem_nhds
          (mem_interior_iff_mem_nhds.1 hq.2.1) (prod_mem_nhds ?_ ?_))
        · linarith [hq.1.1, min_le_right η₁ η₂]
        · linarith [hq.1.2, min_le_right η₁ η₂]
        · refine Metric.closedBall_mem_nhds_of_mem (Metric.mem_ball.2 ?_)
          rw [dist_zero_right]
          linarith [norm_nonneg q.2.2.2]
        · refine Metric.closedBall_mem_nhds_of_mem (Metric.mem_ball.2 ?_)
          rw [dist_zero_right]
          linarith [norm_nonneg q.2.2.1]
      · have h := hL' ρ
        simp only [Real.norm_eq_abs, sq_abs]
        exact h
  have hC := RicciFlow.Analysis.mapCInfConvergenceOnCompacts_of_bounds hWo
    (g := fun _ => (0 : ℝ)) hsm hbd h0
  refine ⟨η / 2, half_pos hη, fun p => hC _ ?_ ?_ p⟩
  · exact isCompact_Icc.prod (hK.prod ((isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _)))
  · rintro q ⟨hσ, hz, -⟩
    exact ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, hKK' hz, mem_univ _⟩

end RicciFlow.Bamler.Structure
