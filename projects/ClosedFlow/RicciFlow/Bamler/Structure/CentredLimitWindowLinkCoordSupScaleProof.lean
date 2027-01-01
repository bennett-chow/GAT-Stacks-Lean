/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkCoordSupScaleChildren
import RicciFlow.Bamler.Structure.CentredFlatCorePStarProof
import RicciFlow.Bamler.Structure.CentredChartFamilyCoordSupClosed
import RicciFlow.Bamler.Structure.RowSliceGoodPointsFloorRoute

/-! # (κ1b-1b′) and its `P*` transport child, proved; (κ1b-1) closed

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_splitting_map_HE_control_beyond`
(TeX l.6454); HK paper arXiv:2008.07093v3, `Prop_Var_location_Ric_bound`, `Cor_P_sub_Pvar`(a).

**OFF-ROUTE:** the original (κ1b-1b) `CentredLimitWindowLinkCoordSupStatement` (fixed ball
`1/4`, fixed window `1/8`): it needs a row conjugate-kernel variance bound that is not in the
tree. The route is (κ1b-1b′) `CentredLimitWindowLinkCoordSupStatement'` at the curvature scale.

* `closedUnitRicciSourcePStarScaleTransport` proves the child
  `ClosedUnitRicciSourcePStarScaleTransportStatement` from the generic scale-`τ` transport
  `wcs_mem_pstar_scale` (the backward half of `mem_kernelParabolicNeighborhood_of_local_ricci`
  with the window `τ` in place of `1/8`): `W₁` triangle inequality, `W₁`-monotonicity, and the
  terminal worldline moment bound `kernel_terminal_worldline_moment_le`.
* `centredLimitWindowLinkCoordSup'` proves (κ1b-1b′): glued maps on `(-1, 0)`; the link segment
  is a compact subset of `ℛ*`, so `centredChartFamilyPStarRadius` puts its images
  `Qₙ,ₛ = Dg.map (c'(b, s))` into `P*(pₙ, zₙ; Λ, 1/2, 1/2)`; `d(xₙ, Qₙ,ₛ) < ρ/4` eventually (static
  floor and forward distortion, as in `centredLimitWindowLinkRmScale`); the child puts `Qₙ,ₛ`
  and the cylinder into `P*(xₙ, Tₙ + s; A₀, ρ²/8, ρ²/8)`; the overlap containment
  (`kernelParabolicNeighborhood_subset_of_overlap_of_time_bounds`, for the kernel restricted to
  the regular slab `[zₙ - 1, zₙ + 1]`) gives `P*(pₙ, zₙ; 2A₀ + Λ, 1/2, 1/2)`, where
  `abs_centredCoord_le_pstarHalf` bounds `|Y|`.
* `centredLimitWindowLinkTimeLipschitz` closes the frozen (κ1b-1).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The generic scale-`τ` transport -/

section Generic

variable {F H M : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NeZero (Module.finrank ℝ F)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Backward `P*` transport at window `τ ≤ 1/8` under a local Ricci bound.** If
`d_T(p, x) ≤ d` and `|Ric| ≤ Λ` on `B(x, T, R)` over `[T - τ, T]`, then for `t ∈ [T - τ, T]` the
point `(x, t)` lies in `P*(p, T; A, τ, τ)` whenever `d + L(R/√τ, Λτ) √τ < A`. -/
theorem wcs_mem_pstar_scale {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b : ℝ} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    {T : ℝ} (ha : a ≤ T - 1) (hb : T + 1 ≤ b) (hreg : Icc (T - 1) (T + 1) ⊆ D.regular)
    {p x : M} {τ d R Λ t : ℝ} {A : ℝ≥0} (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 8) (hR : 0 < R)
    (hΛ : 0 ≤ Λ) (hd0 : 0 ≤ d) (ht : t ∈ Icc (T - τ) T)
    (hd : riemannianEDistOf (S.base.metric T) p x ≤ ENNReal.ofReal d)
    (hRic : ∀ s ∈ Icc (T - τ) T, ∀ y,
      riemannianEDistOf (S.base.metric T) x y < ENNReal.ofReal R →
        Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤ Λ)
    (hA : d + localKernelLocationConstant (Module.finrank ℝ F) (R / Real.sqrt τ) (Λ * τ) *
      Real.sqrt τ < A) :
    (x, t) ∈ kernelParabolicNeighborhood hK (p, T) A (Real.toNNReal τ) (Real.toNNReal τ) := by
  let g := S.base.metric
  have hgT := hS.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hK' : IsEvolvingHeatKernel g (T - 1 / 2) (T + 1) K :=
    hK.restrict_of_collar hgT ha (by linarith) (by linarith) hb
  have hreg2 : Icc (T - 1 / 2) (T + 1) ⊆ D.regular :=
    fun s hs => hreg ⟨by linarith [hs.1], hs.2⟩
  have hg' : MetricFamilyLocallySmoothOn g (T - 1 / 2) (T + 1) :=
    hS.smoothMetric.locallySmoothOn_of_subset_regular hreg2
  have hcar : Icc (T - 1 / 2) (T + 1) ⊆ D.carrier := hreg2.trans D.regular_subset
  have hreg' : Ioo (T - 1 / 2) (T + 1) ⊆ D.regular := Ioo_subset_Icc_self.trans hreg2
  have hSR : ∀ r ∈ Ioo (T - 1 / 2) (T + 1), ∀ (z : M) (v : TangentSpace I z),
      -2 * ricciTensor (g r) z v v ≤ deriv (fun u => (g u).inner z v v) r := by
    intro r hr z v
    have hh := (metricDerivAt S hS ⟨r, hreg' hr⟩ z v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hSRle {s τ' : ℝ} (hs : T - 1 / 2 ≤ s) (hτ' : τ' ≤ T + 1) : ∀ r ∈ Ioo s τ', ∀ (z : M)
      (v : TangentSpace I z), -2 * ricciTensor (g r) z v v ≤
        deriv (fun u => (g u).inner z v v) r :=
    fun r hr => hSR r ⟨hs.trans_lt hr.1, hr.2.trans_le hτ'⟩
  have eτ : ((Real.toNNReal τ : ℝ≥0) : ℝ) = τ := Real.coe_toNNReal _ hτ0.le
  set s₀ : ℝ := T - ((Real.toNNReal τ : ℝ≥0) : ℝ) with hs₀
  have hs₀' : s₀ = T - τ := by rw [hs₀, eτ]
  set C := localKernelLocationConstant (Module.finrank ℝ F) (R / Real.sqrt τ) (Λ * τ) with hCdef
  have hCpos : 0 < C := localKernelLocationConstant_pos _ (by positivity)
  have has0 : T - 1 / 2 ≤ s₀ := by linarith
  have hs0T : s₀ ≤ T := by linarith
  have hTb : T ≤ T + 1 := by linarith
  have hs0t : s₀ ≤ t := by linarith [ht.1]
  have htT : t ≤ T := ht.2
  have htb : t ≤ T + 1 := by linarith
  have htri := riemannianWassersteinOne_toReal_triangle (g s₀)
    (conjugateKernelProbability g K hK' has0 hs0T hTb p)
    (conjugateKernelProbability g K hK' has0 hs0T hTb x)
    (conjugateKernelProbability g K hK' has0 hs0t htb x)
  have hP1 := hK'.wassersteinOne_two_poles_toReal_mono hg' has0 hs0T le_rfl hTb le_rfl hTb
    (hSRle has0 hTb) p x
  rw [conjugateKernelProbability_self, conjugateKernelProbability_self,
    riemannianWassersteinOne_dirac_dirac] at hP1
  have hP1' := hP1.trans (ENNReal.toReal_le_of_le_ofReal hd0 hd)
  have hP2 : (riemannianWassersteinOne (g s₀)
      (conjugateKernelProbability g K hK' has0 hs0T hTb x)
      (conjugateKernelProbability g K hK' has0 hs0t htb x)).toReal ≤ C * Real.sqrt τ := by
    have hm := hK'.wassersteinOne_two_poles_toReal_mono hg' has0 hs0t htT hTb le_rfl htb
      (hSRle has0 htb) x x
    rw [conjugateKernelProbability_self] at hm
    have hmom := kernel_terminal_worldline_moment_le S hS (a₀ := T - 1 / 2) (b₀ := T + 1)
      (θ := s₀) (b := T) (R := R) (Λ := Λ) (by linarith) hR hΛ hcar hreg' hg' has0 hTb x
      (fun s hs y hy => hRic s ⟨by linarith [hs.1], hs.2⟩ y hy) K hK' t ⟨hs0t, htT⟩
    rw [show T - s₀ = τ by linarith] at hmom
    refine hm.trans (hmom.trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [ht.1])) hCpos.le
  have key := htri.trans (add_le_add hP1' hP2)
  have hbase : a ≤ s₀ := by linarith
  refine ⟨hbase, by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith,
    by dsimp only; rw [eτ]; linarith, ?_⟩
  exact key.trans_lt hA

end Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **The `P*` transport child, proved.** `wcs_mem_pstar_scale` with `τ = ρ²/8`, `R = ρ/4`,
`Λ = 4n²ρ⁻²` (`floorRoute_sqrt_ricci_le` on `B(x, T, ρ/2) ⊇ B(x', T, ρ/4)`) and `d = ρ/4`; then
`R/√τ = (1/4)/√(1/8)` and `Λτ = 4n²/8` are fixed, and `√τ = ρ √(1/8) ≤ √(1/8)`. -/
theorem closedUnitRicciSourcePStarScaleTransport :
    ClosedUnitRicciSourcePStarScaleTransportStatement.{u} E := by
  intro _
  have hq0 : 0 < Real.sqrt (1 / 8) := Real.sqrt_pos.2 (by norm_num)
  obtain ⟨Lc, hLcdef⟩ : ∃ Lc : ℝ, Lc = localKernelLocationConstant (Module.finrank ℝ E)
      ((1 / 4) / Real.sqrt (1 / 8)) (4 * (Module.finrank ℝ E : ℝ) ^ 2 * (1 / 8)) := ⟨_, rfl⟩
  have hLc : 0 < Lc := hLcdef ▸ localKernelLocationConstant_pos _ (by positivity)
  refine ⟨Real.toNNReal (1 / 4 + Lc * Real.sqrt (1 / 8) + 1), ?_⟩
  intro X T ρ t x x' ha hb hreg hρ0 hρ1 hrad hx ht
  have hcar : Icc (T - 1) (T + 1) ⊆ X.domain.carrier := hreg.trans X.domain.regular_subset
  have hrad' : IsCurvatureRadius X.data.S x T (ρ / 2) :=
    isCurvatureRadius_of_lt X.data.S (half_pos hρ0)
      (((ENNReal.ofReal_lt_ofReal_iff hρ0).2 (half_lt_self hρ0)).trans_le hrad)
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0.le hρ1
  have hsq : Real.sqrt (ρ ^ 2 / 8) = ρ * Real.sqrt (1 / 8) := by
    rw [show ρ ^ 2 / 8 = ρ ^ 2 * (1 / 8) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hρ0.le]
  have hRic : ∀ s ∈ Icc (T - ρ ^ 2 / 8) T, ∀ y,
      riemannianEDistOf (X.data.S.base.metric T) x' y < ENNReal.ofReal (ρ / 4) →
        Real.sqrt (normSq0S (X.data.S.base.metric s) y 2 (X.data.S.ricciAt s y)) ≤
          4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 := by
    intro s hs y hy
    have hy' : riemannianEDistOf (X.data.S.base.metric T) x y < ENNReal.ofReal (ρ / 2) :=
      calc riemannianEDistOf (X.data.S.base.metric T) x y
          ≤ riemannianEDistOf (X.data.S.base.metric T) x x' +
              riemannianEDistOf (X.data.S.base.metric T) x' y :=
            riemannianEDistOf_triangle _ x x' y
        _ < ENNReal.ofReal (ρ / 4) + ENNReal.ofReal (ρ / 4) :=
            ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx) hx hy
        _ = ENNReal.ofReal (ρ / 2) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
    have hst : |s - T| ≤ (ρ / 2) ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [hs.1, hs.2]
    exact floorRoute_sqrt_ricci_le X.data.S hrad'
      (hcar ⟨by nlinarith [hs.1], by linarith [hs.2]⟩) hst hy'
  refine wcs_mem_pstar_scale X.data.S X.data.isSolution X.isKernel ha hb hreg
    (by positivity) (by nlinarith) (by positivity) (by positivity) (by positivity) ht hx hRic ?_
  have e1 : ρ / 4 / (ρ * Real.sqrt (1 / 8)) = 1 / 4 / Real.sqrt (1 / 8) := by
    field_simp
  have e2 : 4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 * (ρ ^ 2 / 8) =
      4 * (Module.finrank ℝ E : ℝ) ^ 2 * (1 / 8) := by
    field_simp
  rw [hsq, e1, e2, ← hLcdef, Real.coe_toNNReal _ (by positivity)]
  have hmul : Lc * (ρ * Real.sqrt (1 / 8)) ≤ Lc * Real.sqrt (1 / 8) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hLc.le
  linarith

/-- The slab `[T + t', T + t]` of a row whose translated slab starts before `t' ≤ t < 0`. -/
private theorem wcs_slab {Y : ℝ} (X : LimitRow.{u} E Y) {t t' : ℝ} (hX : X.shiftStart < t')
    (ht : t < 0) :
    Icc (X.T + t') (X.T + t) ⊆ X.D.carrier ∧ Ioo (X.T + t') (X.T + t) ⊆ X.D.regular := by
  rw [LimitRow.shiftStart_eq] at hX
  exact ⟨(Icc_subset_Icc (by linarith) (by linarith)).trans X.window,
    (Ioo_subset_Ioo (by linarith) (by linarith)).trans X.regularSlab⟩

/-- `P*` membership does not see the kernel's slab beyond its own time clauses: moving between
two slabs of the same kernel. -/
private theorem wcs_pstar_transfer (X : ClosedUnitRicciSource.{u} E) {a b c d : ℝ}
    (hK₁ : IsEvolvingHeatKernel X.data.S.base.metric a b X.kernel)
    (hK₂ : IsEvolvingHeatKernel X.data.S.base.metric c d X.kernel)
    {x₀ w : X.data.M × ℝ} {A Tm Tp : ℝ≥0}
    (hw : w ∈ kernelParabolicNeighborhood hK₁ x₀ A Tm Tp) (hc : c ≤ x₀.2 - Tm)
    (hd : x₀.2 ≤ d) (hwd : w.2 ≤ d) :
    w ∈ kernelParabolicNeighborhood hK₂ x₀ A Tm Tp := by
  obtain ⟨_, _, h3, _, h5, h6⟩ := hw
  exact ⟨hc, hd, h3, hwd, h5, h6⟩

/-- **(κ1b-1b′), proved** (see the module docstring). -/
theorem centredLimitWindowLinkCoordSup' : CentredLimitWindowLinkCoordSupStatement'.{u} E := by
  intro _ _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim _ κ hκ c₀ q₀ hq₀ hc₀d hc₀t _ κ' hκ'
    c q hq yinf _ hint _ _ _ _ _ _ _ Lc hreach ψ hψ yS _ _ _ Φ _ _ _ _ x q' hl ρ hρ0 hρ1 hρev a
  obtain ⟨A₀, hA₀⟩ := closedUnitRicciSourcePStarScaleTransport (E := E)
  obtain ⟨c', b, h₁, h₂, hI', h12, h58⟩ := hl
  have htol := h.limitRow_tolerance_tendsto Y hent
  have hR : R.times = Iic 0 := hlim.2.1
  -- the link interval is interior to the chart times (as in (κ1a))
  have hreg12 : R.flow.IsRegularPoint (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) :=
    c.isRegularPoint (q', ⟨-1 / 2, hq⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint))
  have ho12 : (-1 / 2 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-1 / 2, h₁⟩) (h12 ▸ hreg12)
  have ho58 : (-5 / 8 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-5 / 8, h₂⟩)
      (h58 ▸ ((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart).2)
  have hIcc : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times := by
    rw [← uIcc_of_le (by norm_num)]
    exact hI'
  have hint' : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ interior c'.times := by
    intro t ht
    have hRt : R.times ∈ 𝓝 t := by
      rw [hR]
      exact Iic_mem_nhds (by linarith [ht.2])
    have hot : t ∈ c'.openTimes := by
      rcases eq_or_lt_of_le ht.1 with e1 | e1
      · exact e1 ▸ ho58
      rcases eq_or_lt_of_le ht.2 with e2 | e2
      · exact e2 ▸ ho12
      exact ⟨hIcc ht, mem_nhdsWithin_of_mem_nhds
        (Filter.mem_of_superset (Icc_mem_nhds e1 e2) hIcc)⟩
    have hh := hot.2
    rw [nhdsWithin_eq_nhds.2 hRt] at hh
    exact mem_interior_iff_mem_nhds.2 hh
  -- glued maps on the window `(-1, 0)`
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
      obtain ⟨ns, hns, D, -, hpt⟩ := hglue Y (h.limitRow Y hent) htol φ R C hlim (-1) N
        hlt hS hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D, fun x hx s hs hsm =>
        hpt x (D.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  have hstar : ∀ (s : ℝ) (hs : s ∈ c'.times), s ∈ Icc (-5 / 8 : ℝ) (-1 / 2) →
      c'.toSpaceTime (b, ⟨s, hs⟩) ∈
        limitRowStar (h.limitRow Y hent) φ R C N (-1) hI hIn hcompat :=
    fun s hs hsI =>
      mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
        (c'.isRegularPoint (b, ⟨s, hs⟩)
          (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hint' hsI))))
        (show s ∈ Ioo (-1) 0 from ⟨by linarith [hsI.1], by linarith [hsI.2]⟩)
  -- the compact link segment and its `P*` radius
  set Tt : Set c'.times := Subtype.val ⁻¹' Icc (-5 / 8 : ℝ) (-1 / 2) with hTt
  have hTc : IsCompact Tt := by
    rw [Subtype.isCompact_iff, hTt, Subtype.image_preimage_coe, inter_eq_right.2 hIcc]
    exact isCompact_Icc
  set Sg : Set R.flow.SpaceTime := c'.toSpaceTime '' ({b} ×ˢ Tt) with hSg
  have hSc : IsCompact Sg :=
    (isCompact_singleton.prod hTc).image c'.isOpenEmbedding_toSpaceTime.continuous
  have hSstar : Sg ⊆ limitRowStar (h.limitRow Y hent) φ R C N (-1) hI hIn hcompat := by
    rintro _ ⟨⟨b', s⟩, ⟨hb', hs⟩, rfl⟩
    rw [mem_singleton_iff] at hb'
    subst hb'
    exact hstar s s.2 hs
  obtain ⟨Λ, hΛ⟩ := centredChartFamilyPStarRadius (E := E) hdim A X e y w T₀ L z p B δ D h Y
    hent φ R C hlim N hS hI hIn hcompat Dg Sg hSc hSstar
  -- the reach along `σ = κ ∘ κ' ∘ ψ`
  set σ : ℕ → ℕ := κ ∘ κ' ∘ ψ with hσdef
  have hσ : StrictMono σ := hκ.comp (hκ'.comp hψ)
  have hconv : CentredLimitPointsConverge C σ (fun _ => -5 / 8)
      (fun n => Lc.chart (σ n) x) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩)) := by
    rw [h58]
    exact (hreach x).comp hψ
  have h1 := limitRowConvergeImageClose htol hlim hlt Dg
    (hstar (-5 / 8) h₂ ⟨le_rfl, by norm_num⟩) hσ hconv
  -- the floor along the static points `Pₖ = Dg.map k (c'(b, -1/2))`
  obtain ⟨ρP, hρP, hflP⟩ := limitRowImageWorldlineFloor_of_static limitRowImageWorldlineStatic Y
    (h.limitRow Y hent) htol φ R C hlim (-1) N hlt hS hI hIn hcompat
    Dg.toLimitRowSpacetimeMapsAlong' c' b (-1 / 2) (-5 / 8) h₁ h₂ (by norm_num) hint' hstar
  set Kc : ℝ := 4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρP ^ 2 with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set Lf : ℝ := Real.exp (Kc * (1 / 8)) with hLf
  have hLf0 : 0 < Lf := Real.exp_pos _
  have hLf1 : 1 ≤ Lf := Real.one_le_exp (by positivity)
  set R₀ : ℝ := ρP / 4 * Real.exp (-(Kc * (1 / 8))) with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  set ε : ℝ := ρ / 8 with hε
  have hε0 : 0 < ε := by positivity
  set e₀ : ℝ := min R₀ (ε / Lf) with he₀
  have he₀0 : 0 < e₀ := lt_min hR₀0 (by positivity)
  have he₀ε : e₀ ≤ ε := (min_le_right _ _).trans (div_le_self hε0.le hLf1)
  have hst := limitRowImageWorldlineStatic (E := E) Y (h.limitRow Y hent) htol φ R C hlim
    (-1) N hlt hS hI hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' c' b (-1 / 2) (-5 / 8)
    h₁ h₂ (by norm_num) hint' hstar (e₀ / 2) (half_pos he₀0)
  -- `δ` eventually small for the `P*` bound with `Λ' = 2 A₀ + Λ`
  set Λ' : ℝ≥0 := 2 * A₀ + Λ with hΛ'
  have hpos : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.tendsto, Eventually.of_forall h.pos⟩
  have hδev : ∀ᶠ i in atTop, 2 * (4 * (pstarLinKappa (Module.finrank ℝ E) *
      (1 + (Λ' : ℝ)) ^ 2) + 2) ≤ (δ i)⁻¹ :=
    hpos.inv_tendsto_nhdsGT_zero.eventually (eventually_ge_atTop _)
  have hσt := hσ.tendsto_atTop
  have hφσ : Tendsto (fun n => φ (σ n)) atTop atTop := hlim.1.tendsto_atTop.comp hσt
  refine ⟨pstarHalfConstant (Module.finrank ℝ E) A * (1 + (Λ' : ℝ)), ?_⟩
  filter_upwards [hσt.eventually (eventually_ge_atTop N), hσt.eventually hflP,
    hσt.eventually hst, h1 (e₀ / 2) (half_pos he₀0), hσt.eventually hΛ, hφσ.eventually hδev,
    hρev] with n hnN hnfl hnst hnx hnΛ hnδ hnρ s hs t ht x' hx'
  have hT : (h.limitRow Y hent (φ (σ n))).T = (z (φ (σ n))).time + 1 / 2 := rfl
  have hXa : (h.limitRow Y hent (φ (σ n))).shiftStart < -1 := by
    have hh := hlt (σ n - N)
    rwa [Nat.sub_add_cancel hnN] at hh
  set P := Dg.map (σ n) (c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩)) with hP
  set xn := Lc.chart (σ n) x with hxn
  set Q := Dg.map (σ n) (c'.toSpaceTime (b, ⟨s, hIcc hs⟩)) with hQ
  -- closeness at `-5/8`
  have hc58 := hnst (-5 / 8) h₂ ⟨le_rfl, by norm_num⟩
  have hx58 : riemannianEDistOf
      ((h.limitRow Y hent (φ (σ n))).S.base.metric ((h.limitRow Y hent (φ (σ n))).T + -5 / 8))
      (Dg.map (σ n) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩))) xn < ENNReal.ofReal (e₀ / 2) := hnx
  have hPx : riemannianEDistOf
      ((h.limitRow Y hent (φ (σ n))).S.base.metric ((h.limitRow Y hent (φ (σ n))).T + -5 / 8)) P xn
          <
      ENNReal.ofReal e₀ := by
    calc riemannianEDistOf
          ((h.limitRow Y hent (φ (σ n))).S.base.metric ((h.limitRow Y hent (φ (σ n))).T + -5 / 8))
              P xn
        ≤ riemannianEDistOf
            ((h.limitRow Y hent (φ (σ n))).S.base.metric
                ((h.limitRow Y hent (φ (σ n))).T + -5 / 8)) P
            (Dg.map (σ n) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩))) +
          riemannianEDistOf
            ((h.limitRow Y hent (φ (σ n))).S.base.metric ((h.limitRow Y hent (φ (σ n))).T + -5 / 8))
            (Dg.map (σ n) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩))) xn :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (e₀ / 2) + ENNReal.ofReal (e₀ / 2) := by
          refine ENNReal.add_lt_add ?_ hx58
          rw [riemannianEDistOf_comm]
          exact hc58
      _ = ENNReal.ofReal e₀ := by
          rw [← ENNReal.ofReal_add (half_pos he₀0).le (half_pos he₀0).le, add_halves]
  -- forward static distortion up to `T + s`
  obtain ⟨hslab, hregs⟩ := wcs_slab (h.limitRow Y hent (φ (σ n))) (t := s) (t' := -5 / 8) (by
      linarith)
    (by linarith [hs.2])
  have hfl' : ∀ s' ∈ Icc ((h.limitRow Y hent (φ (σ n))).T + -5 / 8)
      ((h.limitRow Y hent (φ (σ n))).T + s),
      ENNReal.ofReal ρP ≤ curvatureRadius (h.limitRow Y hent (φ (σ n))).S P s' := by
    intro s' hs'
    have hh := hnfl (s' - (h.limitRow Y hent (φ (σ n))).T)
      ⟨le_sub_iff_add_le'.2 hs'.1, (sub_le_iff_le_add'.2 hs'.2).trans hs.2⟩
    rwa [show (h.limitRow Y hent (φ (σ n))).T + (s' - (h.limitRow Y hent (φ (σ n))).T) = s' by ring]
      at hh
  have hba : (h.limitRow Y hent (φ (σ n))).T + s - ((h.limitRow Y hent (φ (σ n))).T + -5 / 8) =
      s + 5 / 8 := by ring
  have hexp : Real.exp (-(Kc * (1 / 8))) ≤ Real.exp (-(Kc * (s + 5 / 8))) :=
    Real.exp_le_exp.2 (by nlinarith [hs.2])
  have hy : riemannianEDistOf
      ((h.limitRow Y hent (φ (σ n))).S.base.metric ((h.limitRow Y hent (φ (σ n))).T + -5 / 8)) P xn
          <
      ENNReal.ofReal (ρP / 4 * Real.exp (-(4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρP ^ 2 *
        ((h.limitRow Y hent (φ (σ n))).T + s - ((h.limitRow Y hent (φ (σ n))).T + -5 / 8))))) := by
    rw [hba]
    refine hPx.trans_le (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans ?_))
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hd := staticDistortionFwd_of_curvatureRadius_floor (h.limitRow Y hent (φ (σ n))).S
    (h.limitRow Y hent (φ (σ n))).isSolutionOn hρP
    (by linarith [hs.1]) hslab hregs P xn hfl' hy
  rw [hba] at hd
  have hEs : Real.exp (Kc * (s + 5 / 8)) ≤ Lf :=
    Real.exp_le_exp.2 (by nlinarith [hs.2])
  have hdist : riemannianEDistOf
      ((h.limitRow Y hent (φ (σ n))).S.base.metric ((h.limitRow Y hent (φ (σ n))).T + s)) P xn <
          ENNReal.ofReal ε := by
    refine hd.trans_lt ?_
    calc ENNReal.ofReal (Real.exp (Kc * (s + 5 / 8))) *
          riemannianEDistOf
            ((h.limitRow Y hent (φ (σ n))).S.base.metric
                ((h.limitRow Y hent (φ (σ n))).T + -5 / 8)) P xn
        < ENNReal.ofReal (Real.exp (Kc * (s + 5 / 8))) * ENNReal.ofReal (ε / Lf) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
            ENNReal.ofReal_ne_top (hPx.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
      _ ≤ ENNReal.ofReal Lf * ENNReal.ofReal (ε / Lf) := by gcongr
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_mul hLf0.le]
          congr 1
          field_simp
  -- `d(xₙ, Qₙ,ₛ) ≤ ρ/4`
  have hQP := hnst s (hIcc hs) hs
  have hxQ : riemannianEDistOf
      ((X (φ (σ n))).data.S.base.metric ((h.limitRow Y hent (φ (σ n))).T + s)) xn Q ≤
      ENNReal.ofReal (ρ / 4) := by
    have h2 : riemannianEDistOf
        ((h.limitRow Y hent (φ (σ n))).S.base.metric ((h.limitRow Y hent (φ (σ n))).T + s)) xn Q <
        ENNReal.ofReal ε + ENNReal.ofReal ε := by
      calc riemannianEDistOf
            ((h.limitRow Y hent (φ (σ n))).S.base.metric ((h.limitRow Y hent (φ (σ n))).T + s)) xn Q
          ≤ riemannianEDistOf
              ((h.limitRow Y hent (φ (σ n))).S.base.metric ((h.limitRow Y hent (φ (σ n))).T + s))
                  xn P +
            riemannianEDistOf
              ((h.limitRow Y hent (φ (σ n))).S.base.metric ((h.limitRow Y hent (φ (σ n))).T + s)) P
                  Q :=
            riemannianEDistOf_triangle _ _ _ _
        _ < ENNReal.ofReal ε + ENNReal.ofReal ε := by
            refine ENNReal.add_lt_add ?_ ?_
            · rw [riemannianEDistOf_comm]
              exact hdist
            · rw [riemannianEDistOf_comm]
              exact hQP.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    rw [← ENNReal.ofReal_add hε0.le hε0.le, show ε + ε = ρ / 4 by rw [hε]; ring] at h2
    exact h2.le
  -- the row data at `T' = Tₙ + s`
  have hst' := h.start_add (φ (σ n))
  have hks := h.kernelStart (φ (σ n))
  have htm := h.time (φ (σ n))
  have hreg' : Icc ((h.limitRow Y hent (φ (σ n))).T + s - 1) ((h.limitRow Y hent (φ (σ n))).T + s +
      1) ⊆
      (X (φ (σ n))).domain.regular := fun r hr =>
    h.regular (φ (σ n)) ⟨by rw [hT] at hr; linarith [hr.1, hs.1],
      by rw [hT] at hr; linarith [hr.2, hs.2]⟩
  have ha' : (X (φ (σ n))).kernelStart ≤ (h.limitRow Y hent (φ (σ n))).T + s - 1 := by
    rw [hT]; linarith [hs.1]
  have hb' : (h.limitRow Y hent (φ (σ n))).T + s + 1 ≤ (X (φ (σ n))).time := by
    rw [hT]; linarith [hs.2]
  have hfloor := hnρ s hs
  have hQ1 := hA₀ (X (φ (σ n))) ((h.limitRow Y hent (φ (σ n))).T + s) ρ
      ((h.limitRow Y hent (φ (σ n))).T + s) xn Q ha' hb'
    hreg' hρ0 hρ1 hfloor hxQ
    ⟨by nlinarith, le_rfl⟩
  have hx1 := hA₀ (X (φ (σ n))) ((h.limitRow Y hent (φ (σ n))).T + s) ρ t xn x' ha' hb' hreg' hρ0
      hρ1
    hfloor hx' ht
  have hQ2 := hnΛ (c'.toSpaceTime (b, ⟨s, hIcc hs⟩)) ⟨(b, ⟨s, hIcc hs⟩), ⟨rfl, hs⟩, rfl⟩
  -- the kernel on the regular slab `[zₙ - 1, zₙ + 1]`
  have hgW : MetricFamilyLocallySmoothOn (X (φ (σ n))).data.S.base.metric
      ((z (φ (σ n))).time - 2) ((z (φ (σ n))).time + 1) :=
    (X (φ (σ n))).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular
      (fun r hr => h.regular (φ (σ n)) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hK' : IsEvolvingHeatKernel (X (φ (σ n))).data.S.base.metric ((z (φ (σ n))).time - 1)
      ((z (φ (σ n))).time + 1) (X (φ (σ n))).kernel :=
    (X (φ (σ n))).isKernel.restrict_of_collar hgW (by linarith) (by linarith) (by linarith)
      (by linarith)
  have hregW : Icc ((z (φ (σ n))).time - 1) ((z (φ (σ n))).time + 1) ⊆
      (X (φ (σ n))).domain.regular :=
    fun r hr => h.regular (φ (σ n)) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hg' : MetricFamilyLocallySmoothOn (X (φ (σ n))).data.S.base.metric
      ((z (φ (σ n))).time - 1) ((z (φ (σ n))).time + 1) :=
    (X (φ (σ n))).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hregW
  have hSR : ∀ r ∈ Ioo ((z (φ (σ n))).time - 1) ((z (φ (σ n))).time + 1),
      ∀ (q₁ : (X (φ (σ n))).data.M)
      (v : TangentSpace 𝓘(ℝ, E) q₁), -2 * ricciTensor ((X (φ (σ n))).data.S.base.metric r) q₁ v v ≤
        deriv (fun u => ((X (φ (σ n))).data.S.base.metric u).inner q₁ v v) r := by
    intro r hr q₁ v
    have hh := (metricDerivAt (X (φ (σ n))).data.S (X (φ (σ n))).data.isSolution
      ⟨r, hregW (Ioo_subset_Icc_self hr)⟩ q₁ v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hτc : ((Real.toNNReal (ρ ^ 2 / 8) : ℝ≥0) : ℝ) = ρ ^ 2 / 8 :=
    Real.coe_toNNReal _ (by positivity)
  have h12c : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0.le hρ1
  have hsub := kernelParabolicNeighborhood_subset_of_overlap_of_time_bounds hK' hg' hSR
    (xn, (h.limitRow Y hent (φ (σ n))).T + s) (p (φ (σ n)), (z (φ (σ n))).time) A₀ Λ (Real.toNNReal
        (ρ ^ 2 / 8))
    (1 / 2)
    (Real.toNNReal (ρ ^ 2 / 8)) (1 / 2) Λ' (1 / 2) (1 / 2) le_rfl le_rfl
    (by dsimp only; rw [h12c, hτc]; linarith [hs.1, hρ2])
    (by dsimp only; rw [h12c, hτc]; linarith [hs.2, hρ2])
    (by dsimp only; rw [h12c]; linarith)
    ⟨(Q, (h.limitRow Y hent (φ (σ n))).T + s),
      wcs_pstar_transfer (X (φ (σ n))) (X (φ (σ n))).isKernel hK' hQ1
        (by dsimp only; rw [hτc]; linarith [hs.1, hρ2]) (by dsimp only; linarith [hs.2, hρ2])
        (by dsimp only; linarith [hs.2, hρ2]),
      wcs_pstar_transfer (X (φ (σ n))) (X (φ (σ n))).isKernel hK' hQ2
        (by dsimp only; rw [h12c]; linarith) (by dsimp only; linarith)
        (by dsimp only; linarith [hs.2, hρ2])⟩
  have hmem := wcs_pstar_transfer (X (φ (σ n))) hK' (X (φ (σ n))).isKernel
    (hsub (wcs_pstar_transfer (X (φ (σ n))) (X (φ (σ n))).isKernel hK' hx1
      (by dsimp only; rw [hτc]; linarith [hs.1, hρ2]) (by dsimp only; linarith [hs.2, hρ2])
      (by dsimp only; linarith [ht.2, hs.2])))
    (by dsimp only; rw [h12c]; linarith) (by dsimp only; linarith)
    (by dsimp only; linarith [ht.2, hs.2])
  exact (X (φ (σ n))).abs_centredCoord_le_pstarHalf (h.pos (φ (σ n))) (h.le (φ (σ n))) hnδ
    (h.regular (φ (σ n))) (h.kernelStart (φ (σ n))) (h.time (φ (σ n))) (h.smooth (φ (σ n)))
    (h.heat (φ (σ n))) (h.entropy (φ (σ n))) (h.split (φ (σ n))) a hmem

/-- **(κ1b-1), closed.** -/
theorem centredLimitWindowLinkTimeLipschitz : CentredLimitWindowLinkTimeLipschitzStatement.{u} E :=
  centredLimitWindowLinkTimeLipschitz_of_coordSup' centredLimitWindowLinkCoordSup'

end RicciFlow.Bamler.Structure
