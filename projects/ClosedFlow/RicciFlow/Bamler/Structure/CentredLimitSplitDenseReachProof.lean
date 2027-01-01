/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSplitPointwiseProof
import RicciFlow.Bamler.Structure.CentredLimitSpaceTimeChartFamilyChildren

/-! # Child 7a-1a(i), the reached dense family, over the reach bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7127–7129 (`Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`); Bamler II,
arXiv:2008.09298v2, Theorem 9.31(c).

`centredLimitSplitDenseReach_of_bound` proves the frozen `CentredLimitSplitDenseReachStatement`
(`CentredLimitSplitPointwiseProof.lean`) over one named child,
`CentredLimitSplitReachBoundStatement`: the normalized coordinates along any row sequence
converging within `C` along `κ` at shifted time `-1/2` are eventually bounded.

*Route.*

1. (Separability.) The slice `R_{-1/2}` of the limit is a separable metric space (a field of
   `MetricFlow`), hence second countable; its subset of regular chart points at `-1/2` (with
   `-1/2` interior to the chart times, dimension `4`) has a dense sequence `dₖ`, nonempty by
   `c₀(q₀, -1/2)`. The slice inclusion is continuous into space-time
   (`MetricFlow.continuous_sliceInclusion`, every time is a left-accumulation time), so every
   such chart point lies in the space-time closure of `{xₖ}`, `xₖ = (-1/2, dₖ)`.
2. (Reach.) The glued maps `Dg` of Theorem 9.31 along the whole sequence on the window `(-1, 0)`
   (as in `centredLimitSpaceTimeChartFamily_of_children`); `xₖ ∈ ℛ*` through
   `mem_limitRowStar_of_regularStar` with `limitRowRegularStar`, and `Dg.point_tendsto` at the
   constant time `-1/2`, restricted to `κ`, gives `Dg.map (κ n) xₖ → xₖ` within `C`.
3. (Bound.) The child gives an eventual bound along `r k = Dg.map (κ ·) xₖ`; the finitely many
   earlier rows are absorbed into the constant.

No binder is `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, a Nash
transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity,
`prop161_frontier`, `cor162_canonical_frontier`, a 15.80 Gen file, an all-`φ`/all-`Δ`
hypothesis, 7a or an assembly of it, 7a-3, 7a-4, 7a-5, P2, `CentredPastRadiusFloor`,
`WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child -/

/-- **Child 7a-1a(i)(b): the coordinates are eventually bounded along a reached sequence**
(Bamler III lines 7127–7129, `Lem_splitting_map_HE_control_beyond` with `Lem_conv_P_star`).
With all binders of 7a-1a, if row points `r n` of `X (φ (κ n))` at row time `zᵢ` (shifted time
`-1/2`) converge within `C` along `κ` to a point `x` of the limit, then the normalized
coordinates `Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))` at `r n` (row time `zᵢ`) are eventually bounded.

*Why true (route).* The centres `pᵢ` converge within `C` along `κ` to `c₀(q₀, -1/2)` (binder),
and `x` lies in the same limit slice `-1/2`, at finite slice distance `d` from it. The limit
kernels of the two points are `W₁`-within `d` at every earlier time (kernel contraction). By
convergence within `C` of both sequences, at almost every shifted time `τ ∈ (-1, -1/2)` the row
kernels of `r n` and `p (φ (κ n))` are eventually `W₁`-within `d + 1` (isometric embeddings and
the triangle inequality in `C.Space τ`), and by monotonicity of `W₁` under the conjugate heat
flow also at the shifted time `-1`, i.e. row time `zᵢ - 1/2`. So `(r n, zᵢ)` eventually lies in
`P*(pᵢ, zᵢ; d + 2, -1/2, 1/2)` of the supplied kernel (it agrees with the slab kernel on the
common slab, `atRegularPole_kernel_eq`), and the proved
`ClosedUnitRicciSource.abs_centredCoord_le_pstarHalf` (eventually `δᵢ⁻¹` is large) bounds the
coordinates by `C(A) (d + 3)`.

*Refute note.* Not vacuous: static flat `ℝ⁴` rows with linear `y`, `r n` constant; the bound
is the linear value. The statement is eventual only (junk rows before the convergence sets in
are not constrained). It reads pointwise bounds from a convergence and carries the
regular-window row binder `h` (`CentredPastRows`) and the centre convergence. -/
def CentredLimitSplitReachBoundStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ (x : R.flow.SpaceTime) (r : ∀ n, (X (φ (κ n))).data.M),
      CentredLimitPointsConverge C κ (fun _ => -1 / 2) r x →
      ∃ M : ℝ, ∀ᶠ n in atTop, ∀ a, |centredSplitCoord (B (φ (κ n))) (y (φ (κ n)))
        (z (φ (κ n))).time (p (φ (κ n))) a (r n)| ≤ M

/-! ## Helpers -/

/-- An eventually bounded sequence of finitely many real coordinates is bounded. -/
private theorem exists_forall_abs_le_of_eventually' {f : ℕ → Fin 2 → ℝ} {M : ℝ}
    (hf : ∀ᶠ n in atTop, ∀ a, |f n a| ≤ M) : ∃ M' : ℝ, ∀ n a, |f n a| ≤ M' := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hf
  refine ⟨max M (∑ m ∈ Finset.range N, ∑ b, |f m b|), fun n a => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · refine le_max_of_le_right ?_
    calc |f n a| ≤ ∑ b, |f n b| :=
          Finset.single_le_sum (f := fun b => |f n b|) (fun b _ => abs_nonneg _)
            (Finset.mem_univ a)
      _ ≤ ∑ m ∈ Finset.range N, ∑ b, |f m b| :=
          Finset.single_le_sum (f := fun m => ∑ b, |f m b|)
            (fun m _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_range.2 hn)
  · exact le_max_of_le_left (hN n hn a)

/-! ## The assembly -/

/-- **Child 7a-1a(i) over the reach bound** (`CentredLimitSplitDenseReachStatement`; see the
module docstring). -/
theorem centredLimitSplitDenseReach_of_bound
    (hbd : CentredLimitSplitReachBoundStatement.{u} E) :
    CentredLimitSplitDenseReachStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
  have htol := h.limitRow_tolerance_tendsto Y hent
  -- the glued maps of Theorem 9.31 along the whole sequence, on the window `(-1, 0)`
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim (-1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y (h.limitRow Y hent) htol φ R C hlim
    (-1) N hlt hS hI hIn hcompat fun σ hσ => by
      obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y (h.limitRow Y hent) htol φ R C hlim (-1) N hlt hS
        hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D', fun x hx s hs hsm =>
        hpt x (D'.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  -- the good chart points at `-1/2`
  set G : Set R.flow.SpaceTime := {x | ∃ (c : R.flow.RegularChart)
    (hc : (-1 / 2 : ℝ) ∈ c.times), (-1 / 2 : ℝ) ∈ interior c.times ∧ c.dim = 4 ∧
      ∃ q' : c.Carrier, c.toSpaceTime (q', ⟨-1 / 2, hc⟩) = x} with hGdef
  have hRt : (-1 / 2 : ℝ) ∈ R.times := by rw [hlim.2.1]; norm_num
  set t₀ : R.times := ⟨-1 / 2, hRt⟩ with ht₀
  have htime : ∀ x ∈ G, x.time = t₀ := by
    rintro _ ⟨c, hc, -, -, q', rfl⟩
    exact Subtype.ext rfl
  have hstar : ∀ x ∈ G, x ∈ limitRowStar (h.limitRow Y hent) φ R C N (-1) hI hIn hcompat := by
    rintro _ ⟨c, hc, hint, -, q', rfl⟩
    exact mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
      ⟨c, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hint),
        ⟨(q', ⟨-1 / 2, hc⟩), rfl⟩⟩ (show (-1 / 2 : ℝ) ∈ Ioo (-1) 0 by norm_num)
  -- the slice inclusion
  let ι : R.flow.Slice t₀ → R.flow.SpaceTime := fun q => ⟨t₀, q⟩
  have hacc : IsLeftAccumulationTime R.times (t₀ : ℝ) := by
    have hmem : ∀ a : ℝ, a ∈ R.times ↔ a ≤ 0 := fun a => Set.ext_iff.1 hlim.2.1 a
    have ht : (t₀ : ℝ) = -1 / 2 := rfl
    intro ε hε
    exact ⟨(t₀ : ℝ) - ε / 2, (hmem _).2 (by linarith), by linarith, by linarith⟩
  have hι : Continuous ι := R.flow.continuous_sliceInclusion t₀ hacc
  have hfib : ∀ x ∈ G, ∃ q : R.flow.Slice t₀, ι q = x := by
    intro x hx
    have ht := htime x hx
    obtain ⟨t, q⟩ := x
    change t = t₀ at ht
    subst ht
    exact ⟨q, rfl⟩
  -- separability of the good slice points
  have hx₀ : c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) ∈ G := by
    refine ⟨c₀, hq₀, interior_mono hc₀t ?_, hc₀d, q₀, rfl⟩
    rw [interior_Ioo]
    norm_num
  obtain ⟨q₁, hq₁⟩ := hfib _ hx₀
  set P : Set (R.flow.Slice t₀) := ι ⁻¹' G with hPdef
  have hP : Nonempty P := ⟨⟨q₁, show ι q₁ ∈ G by rw [hq₁]; exact hx₀⟩⟩
  have : SecondCountableTopology (R.flow.Slice t₀) :=
    UniformSpace.secondCountable_of_separable _
  have : TopologicalSpace.SeparableSpace P := inferInstance
  set d := TopologicalSpace.denseSeq P with hddef
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq P
  have hxG : ∀ k, ι (d k).1 ∈ G := fun k => (d k).2
  -- the reach
  have hreach : ∀ k, CentredLimitPointsConverge C κ (fun _ => -1 / 2)
      (fun n => Dg.map (κ n) (ι (d k).1)) (ι (d k).1) := by
    intro k
    have hpt := Dg.point_tendsto _ (hstar _ (hxG k)) (fun _ => -1 / 2) tendsto_const_nhds
      fun j => by
        refine ⟨?_, by norm_num⟩
        rw [h.limitRow_shiftStart]
        have := h.inv_ge (φ (id j))
        linarith
    exact hpt.comp' hκ
  refine ⟨fun k => ι (d k).1, fun k n => Dg.map (κ n) (ι (d k).1), hreach, fun k => ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hbd hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀
      hc₀d hc₀t hconv _ _ (hreach k)
    exact exists_forall_abs_le_of_eventually' hM
  · intro c hc hint hcd q'
    have hx : c.toSpaceTime (q', ⟨-1 / 2, hc⟩) ∈ G := ⟨c, hc, hint, hcd, q', rfl⟩
    obtain ⟨q, hq⟩ := hfib _ hx
    have hqP : q ∈ P := show ι q ∈ G by rw [hq]; exact hx
    rw [← hq]
    exact map_mem_closure (f := fun v : P => ι v.1) (hι.comp continuous_subtype_val)
      (hd ⟨q, hqP⟩) (by rintro _ ⟨k, rfl⟩; exact ⟨k, rfl⟩)

end RicciFlow.Bamler.Structure
