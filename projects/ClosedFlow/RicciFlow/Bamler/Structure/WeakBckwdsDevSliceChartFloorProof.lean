/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevCaptureSliceAnchorProof

/-! # The slice chart floor of 3b-1′, split into a curvature and a potential floor

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7240–7242 (step (i) of 3b-1).

`weakBckwdsDevSliceChartFloor_of_children` proves the floor child
`WeakBckwdsDevSliceChartFloorStatement` (`WeakBckwdsDevCaptureSliceAnchorProof.lean`) over two
open children with the same binders:

* **curvature** `WeakBckwdsDevSliceChartCurvFloorStatement`: a uniform floor `r_Rm ≥ ρ` at the
  chart images `chart w`, `w ∈ closure V`, at the slice time;
* **potential** `WeakBckwdsDevSliceChartPotentialFloorStatement`: a uniform bound `f ≤ B` of the
  pole-kernel potential at the same points and time.

The floor `min ρ (max B 1)⁻¹` then serves both clauses of `LimitRow.RegularScaleFloor'`.
The potential child is proved (`weakBckwdsDevSliceChartPotentialFloor`, from
`potential_converges` and compactness of `closure V`), so
`weakBckwdsDevSliceChartFloor_of_curvFloor` closes the floor child over the curvature child alone.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis is a binder; neither
`ℛ = ℛ*` nor an endpoint radius floor is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (curvature floor at the slice chart images)** (Bamler III, lines 7240–7242). In the
situation of `WeakBckwdsDevSliceChartFloorStatement`: there is `ρ > 0` such that eventually in
`j` every `chart w`, `w ∈ closure V`, has `r_Rm ≥ ρ` in the slab row at the slice time
`Tᵢ - (Tᵢ - tᵢ)` (`i = L.subsequence (ξ j)`).

*Why true (route).* `closure V` is compact in `L.Limit`; cover it by finitely many compact
pieces `Kₘ ⊆ cₘ.target` of limit charts and enlarge each to a compact neighbourhood. On these,
`metric_converges` (parabolic `C^p` convergence on `[-η, η]` about the slices) gives
`|Rm| ≤ A + 1` for large `i`, `A` the limit bound on the compact neighbourhood, at all times
within `η` of `tᵢ`; the pulled-back metrics are uniformly equivalent to the limit metric, so a row
ball of a fixed radius about `chart w` stays inside the chart image of the neighbourhood (path
lifting, as in `chartBallCapture'`). Hence `r_Rm ≥ min(√η, (A + 1)^{-1/2}, radius)`. Flatness of
the cone is not used.

*Refute verdict.* Not vacuous: static flat rows, `L` the flat limit, `r_Rm = ∞`. Near the sector
boundary: `closure V` is a compact subset of `L.Limit` (a smooth manifold), so its points have
compact neighbourhoods there whether or not they are near the edge of the sector or the axis; the
bound uses only `closure V ⊆ L.Limit` compact. Time edges: the parabolic window of
`curvatureRadius` is intersected with the slab interval, which only helps, and
`Tᵢ - tᵢ ∈ [1, 2]`. -/
def WeakBckwdsDevSliceChartCurvFloorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ,
  ∀ (θ₀ : L.Link) (V : Set L.Limit), IsCompact (closure V) → closure V ⊆ L.sector θ₀ →
  ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ w ∈ closure V,
      ENNReal.ofReal ρ ≤ curvatureRadius (weakBckwdsDevSlabRows h L hξ hD j).S
        (L.chart (ξ j) w) ((weakBckwdsDevSlabRows h L hξ hD j).T -
          ((X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j))))

variable (E) in
/-- **Child (potential bound at the slice chart images)** (Bamler III, lines 7240–7242). In the
situation of `WeakBckwdsDevSliceChartFloorStatement`: there is `B` such that eventually in `j`
the pole-kernel potential of the slab row at `chart w`, `w ∈ closure V`, at the slice time is at
most `B`.

*Why true (route).* The slab row carries the kernel, pole and final time of `X i`, and its slice
time `Tᵢ - (Tᵢ - tᵢ)` is `tᵢ`, so the potential is the one in `potential_converges`. That field
gives `C^∞` (in particular uniform) convergence on compact subsets of chart targets to the smooth
limit potential `f∞`; covering `closure V` by finitely many compact chart pieces,
`f ≤ max_{closure V} f∞ + 1` eventually.

*Refute verdict.* Not vacuous: static flat rows, `f` the Gaussian potential
`W∞ + |x|²/(4 age)`, bounded on compacta. Near the sector boundary: only compactness of
`closure V` in `L.Limit` and continuity of `f∞` there are read. Time edges: ages in `[1, 2]`;
the slice time is `tᵢ` exactly (`sub_sub_cancel`). The bound is one-sided (an upper bound on `f`),
which is what `RegularScaleFloor'` reads. -/
def WeakBckwdsDevSliceChartPotentialFloorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ,
  ∀ (θ₀ : L.Link) (V : Set L.Limit), IsCompact (closure V) → closure V ⊆ L.sector θ₀ →
  ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
    ∃ B : ℝ, ∀ᶠ j in atTop, ∀ w ∈ closure V,
      kernelPotential (weakBckwdsDevSlabRows h L hξ hD j).S.base.metric
        (weakBckwdsDevSlabRows h L hξ hD j).K
        ((weakBckwdsDevSlabRows h L hξ hD j).T -
          ((X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j))))
        (weakBckwdsDevSlabRows h L hξ hD j).T (weakBckwdsDevSlabRows h L hξ hD j).p
        (L.chart (ξ j) w) ≤ B

/-! ## The closure -/

/-- **The slice chart floor over the curvature and potential children.** With `ρ` from the
curvature child and `B` from the potential child, `min ρ (max B 1)⁻¹` is a floor for both
clauses. Conditional on both children. -/
theorem weakBckwdsDevSliceChartFloor_of_children
    (hcv : WeakBckwdsDevSliceChartCurvFloorStatement.{u} E)
    (hpo : WeakBckwdsDevSliceChartPotentialFloorStatement.{u} E) :
    WeakBckwdsDevSliceChartFloorStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t ht L ξ hξ θ₀ V hcl hsub hD
  obtain ⟨ρ, hρ, hev1⟩ := hcv n hdim h2n Y X D ε y U ψ h t ht L ξ hξ θ₀ V hcl hsub hD
  obtain ⟨B, hev2⟩ := hpo n hdim h2n Y X D ε y U ψ h t ht L ξ hξ θ₀ V hcl hsub hD
  have hB1 : 0 < max B 1 := lt_max_of_lt_right one_pos
  have hρ' : 0 < min ρ (max B 1)⁻¹ := lt_min hρ (inv_pos.mpr hB1)
  have hinv : B ≤ (min ρ (max B 1)⁻¹)⁻¹ := by
    have h1 : ((max B 1)⁻¹)⁻¹ ≤ (min ρ (max B 1)⁻¹)⁻¹ :=
      inv_anti₀ hρ' (min_le_right _ _)
    rw [inv_inv] at h1
    exact (le_max_left _ _).trans h1
  refine ⟨min ρ (max B 1)⁻¹, hρ', ?_⟩
  filter_upwards [hev1, hev2] with j h1 h2 w hw
  exact ⟨(ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (h1 w hw), (h2 w hw).trans hinv⟩

/-! ## The potential child -/

/-- **The potential child, proved.** About each `w ∈ L.Limit`, on a compact coordinate ball
`closedBall (c w) (r / 2) ⊆ c.target` of `c = chartAt w`, the `C⁰` part of
`potential_converges` gives `|fᵢ - f∞| ≤ 1` for large `i`, and `f∞ ∘ c.symm` is bounded there; so
`fᵢ ≤ B_w + 1` on the open set `c.source ∩ c⁻¹(ball (c w) (r / 2))`. Finitely many such sets
cover `closure V`, and `∑ |B_w|` bounds them all. The slab row carries the metric, kernel, pole
and final time of `X i`, and its slice time is `Tᵢ - (Tᵢ - tᵢ) = tᵢ`. -/
theorem weakBckwdsDevSliceChartPotentialFloor :
    WeakBckwdsDevSliceChartPotentialFloorStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t ht L ξ hξ θ₀ V hcl hsub hD
  have hloc : ∀ w : L.Limit, ∃ O : Set L.Limit, IsOpen O ∧ w ∈ O ∧ ∃ B : ℝ,
      ∀ᶠ i in atTop, ∀ w' ∈ O, kernelPotential (X (L.subsequence i)).data.S.base.metric
        (X (L.subsequence i)).kernel (t (L.subsequence i)) (X (L.subsequence i)).time
        (X (L.subsequence i)).data.basepoint (L.chart i w') ≤ B := by
    intro w
    have hc : chartAt (EuclideanSpace ℝ (Fin n)) w ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit :=
      chart_mem_atlas _ w
    obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.mp (chartAt (EuclideanSpace ℝ (Fin n)) w).open_target
      _ ((chartAt (EuclideanSpace ℝ (Fin n)) w).map_source (mem_chart_source _ w))
    have hKt : Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin n)) w w) (r / 2) ⊆
        (chartAt (EuclideanSpace ℝ (Fin n)) w).target :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrt
    have hKc : IsCompact (Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin n)) w w) (r / 2)) :=
      isCompact_closedBall _ _
    have hcont : ContinuousOn
        (fun z => L.potential ((chartAt (EuclideanSpace ℝ (Fin n)) w).symm z))
        (Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin n)) w w) (r / 2)) :=
      L.potential_smooth.continuous.comp_continuousOn
        ((chartAt (EuclideanSpace ℝ (Fin n)) w).continuousOn_symm.mono hKt)
    obtain ⟨B₀, hB₀⟩ := hKc.exists_bound_of_continuousOn hcont
    obtain ⟨k0, hk0⟩ := L.potential_converges _ hc _ hKc hKt 0 1 one_pos
    refine ⟨(chartAt (EuclideanSpace ℝ (Fin n)) w).source ∩
        (chartAt (EuclideanSpace ℝ (Fin n)) w) ⁻¹'
          Metric.ball (chartAt (EuclideanSpace ℝ (Fin n)) w w) (r / 2),
      (chartAt (EuclideanSpace ℝ (Fin n)) w).isOpen_inter_preimage Metric.isOpen_ball,
      ⟨mem_chart_source _ w, Metric.mem_ball_self (half_pos hr)⟩, B₀ + 1, ?_⟩
    filter_upwards [eventually_ge_atTop k0] with i hi w' hw'
    have h1 := hk0 i hi 0 le_rfl _ (Metric.ball_subset_closedBall hw'.2)
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    rw [(chartAt (EuclideanSpace ℝ (Fin n)) w).left_inv hw'.1] at h1
    have h2 := hB₀ _ (Metric.ball_subset_closedBall hw'.2)
    rw [(chartAt (EuclideanSpace ℝ (Fin n)) w).left_inv hw'.1, Real.norm_eq_abs] at h2
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).2]
  choose O hOo hwO B hB using hloc
  obtain ⟨T, hT⟩ := hcl.elim_finite_subcover (fun w : closure V => O w) (fun w => hOo w)
    (fun w hw => mem_iUnion.2 ⟨⟨w, hw⟩, hwO w⟩)
  refine ⟨∑ i ∈ T, |B i|, ?_⟩
  have hall : ∀ᶠ k in atTop, ∀ i ∈ T, ∀ w' ∈ O i,
      kernelPotential (X (L.subsequence k)).data.S.base.metric
        (X (L.subsequence k)).kernel (t (L.subsequence k)) (X (L.subsequence k)).time
        (X (L.subsequence k)).data.basepoint (L.chart k w') ≤ B i :=
    (eventually_all_finset T).2 fun i _ => hB i
  filter_upwards [hξ.tendsto_atTop.eventually hall] with j hj w hw
  obtain ⟨i, hiT, hwi⟩ := mem_iUnion₂.1 (hT hw)
  have e : (weakBckwdsDevSlabRows h L hξ hD j).T -
      ((X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j))) = t (L.subsequence (ξ j)) := by
    change (X (L.subsequence (ξ j))).time - _ = _
    ring
  rw [e]
  exact (hj i hiT w hwi).trans
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun k : closure V => |B k|)
      (fun k _ => abs_nonneg _) hiT))

/-- **The slice chart floor over the curvature child alone**, with the potential child proved
(`weakBckwdsDevSliceChartPotentialFloor`). Conditional on the curvature child. -/
theorem weakBckwdsDevSliceChartFloor_of_curvFloor
    (hcv : WeakBckwdsDevSliceChartCurvFloorStatement.{u} E) :
    WeakBckwdsDevSliceChartFloorStatement.{u} E :=
  weakBckwdsDevSliceChartFloor_of_children hcv weakBckwdsDevSliceChartPotentialFloor

end RicciFlow.Bamler.Structure
