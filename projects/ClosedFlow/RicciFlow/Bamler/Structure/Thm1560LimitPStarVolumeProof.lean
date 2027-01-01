/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560PStarSliceVolumeProof
import RicciFlow.Bamler.Structure.Thm1560RegularKernelApproxProof
import RicciFlow.Bamler.Structure.PStarSliceVolumeSource

/-! # Lemma 15.9(b) on the limit, over the row-to-limit P-star volume transfer

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_limit_HK_bound`(b) (l.4639–4656);
Bamler I, arXiv:2008.07093v3, `Thm_parab_time_slice_vol` (Theorem 9.8).

* `volume_parabolicNeighborhood_slice_le_of_ricciFlowOn_scale` (**proved**): Bamler I
  Theorem 9.8 at scale `r` on an actual Ricci flow, `|P*(q; A r, -Tm r², Tp r²) ∩ M_t| ≤ V rⁿ`
  with `V = transportSliceVolumeConstant n A Tm Tp α`, from the entropy form
  `volume_transportNeighborhood_slice_le_entropy` and `𝒩 ≤ 0`. No entropy lower bound is used.
* `LimitRow.sliceVolume_slabFlow_parabolicNeighborhood_le` (**proved**): the same on the
  translated slab flow of a limit row.
* child `Thm1560RowPStarVolumeLimitStatement`: a row P-star slice bound at doubled parameters,
  eventually along row points `aₖ → q`, passes to the limit P-star slice on `ℛ`.
* `thm1560LimitPStarVolume_of_children`: the frozen `Thm1560LimitPStarVolumeStatement` over this
  child, with `Cv = transportSliceVolumeConstant n 2 2 2 1`, independent of `x₀, A, Tm`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Transport RicciFlow.Bamler.Volume
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

section Generic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Bamler I, Theorem 9.8 at scale `r`** on an actual Ricci flow: with a past buffer
`α r²`, `|P*(q; A r, -Tm r², Tp r²) ∩ M_t| ≤ V rⁿ` for `V = transportSliceVolumeConstant n A Tm
Tp α`. The entropy factor `e^{𝒩_q(Tm r²)}` of the source is bounded by `1`. -/
theorem volume_parabolicNeighborhood_slice_le_of_ricciFlowOn_scale
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier)
    (A Tminus Tplus r : ℝ≥0) (hr : 0 < r) {α : ℝ} (hα : 0 < α) :
    let F := metricFlowOfRicciFlowOn hinterval hflow hK
    ∀ (q : SpaceTime F) (_ : (q.time : ℝ) ≤ b)
      (_ : a ≤ (q.time : ℝ) - ((Tminus : ℝ) + α) * (r : ℝ) ^ 2)
      (hb : (q.time : ℝ) - (Tminus * r ^ 2 : ℝ≥0) ∈ D.carrier)
      (t : D.carrier), (t : ℝ) ∈ Icc a b →
        sliceVolume S.base.metric t
          {y | (⟨t, y⟩ : SpaceTime F) ∈
            F.parabolicNeighborhood q (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2) hb} ≤
          ENNReal.ofReal
            (transportSliceVolumeConstant (Module.finrank ℝ E) A Tminus Tplus α *
              (r : ℝ) ^ Module.finrank ℝ E) := by
  intro F q hq hpast hb t ht
  let hKs := hK a b hab hslab
  have hS := hflow.isSolutionOn_of_ordConnected hinterval hab hslab
  have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab
  have hreg : Ioo a b ⊆ D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans hregular
  have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  have hqa : a ≤ (q.time : ℝ) := by
    nlinarith only [hpast, hα, Tminus.coe_nonneg, hr2]
  have hpast' : a ≤ (q.time : ℝ) - ((Tminus * r ^ 2 : ℝ≥0) : ℝ) := by
    push_cast
    nlinarith only [hpast, hα, hr2]
  let q' : SlabPoint M a b := (q.point, ⟨q.time, hqa, hq⟩)
  let t' : Icc a b := ⟨t, ht⟩
  let N := (Function.update
    (fun τ => pointedNashEntropy S.base.metric K ((q.time : ℝ) - τ) q.time q.point) 0 0)
      ((Tminus : ℝ) * (r : ℝ) ^ 2)
  have hN : N ≤ 0 := by
    by_cases hz : (Tminus : ℝ) * (r : ℝ) ^ 2 = 0
    · simp only [N, hz, Function.update_self, le_refl]
    · have hTm : (0 : ℝ) < (Tminus : ℝ) * (r : ℝ) ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hz)
      dsimp only [N]
      rw [Function.update_of_ne hz]
      have hpast'' : a ≤ (q.time : ℝ) - (Tminus : ℝ) * (r : ℝ) ^ 2 := by
        push_cast at hpast'
        exact hpast'
      exact pointedNashEntropy_nonpos S hS hKs hg hq
        (fun s hs => hreg ⟨hs.1, hs.2.trans_le hq⟩)
        (fun s hs => hslab ⟨hs.1, hs.2.trans hq⟩)
        ⟨hTm, by linarith only [hpast'']⟩ q.point
  have hvol := volume_transportNeighborhood_slice_le_entropy S hS hKs hg hreg hslab q'
    (r := r) (A := A) (Tminus := Tminus) (Tplus := Tplus)
    hr A.coe_nonneg Tminus.coe_nonneg hα hpast (NeZero.pos _) t'
  have he : Real.exp N ≤ 1 := Real.exp_le_one_iff.mpr hN
  have hC := one_lt_transportSliceVolumeConstant (Module.finrank ℝ E)
    (A : ℝ) Tminus Tplus hα
  have hrn : (0 : ℝ) ≤ (r : ℝ) ^ Module.finrank ℝ E := by positivity
  have e1 : ((A * r : ℝ≥0) : ℝ) = (A : ℝ) * r := NNReal.coe_mul _ _
  have e2 : ((Tminus * r ^ 2 : ℝ≥0) : ℝ) = (Tminus : ℝ) * (r : ℝ) ^ 2 := by push_cast; ring
  have e3 : ((Tplus * r ^ 2 : ℝ≥0) : ℝ) = (Tplus : ℝ) * (r : ℝ) ^ 2 := by push_cast; ring
  have hbound : (sliceVolume S.base.metric t).real
      {y : M | (y, t') ∈ transportNeighborhood S.base.metric K hKs q'
        ((A * r : ℝ≥0) : ℝ) ((Tminus * r ^ 2 : ℝ≥0) : ℝ) ((Tplus * r ^ 2 : ℝ≥0) : ℝ)} ≤
      transportSliceVolumeConstant (Module.finrank ℝ E) A Tminus Tplus α *
        (r : ℝ) ^ Module.finrank ℝ E := by
    rw [e1, e2, e3]
    refine hvol.trans ?_
    have h0 : (0 : ℝ) ≤ transportSliceVolumeConstant (Module.finrank ℝ E) A Tminus Tplus α :=
      (zero_lt_one.trans hC).le
    calc transportSliceVolumeConstant (Module.finrank ℝ E) A Tminus Tplus α * Real.exp N *
          (r : ℝ) ^ Module.finrank ℝ E
        ≤ transportSliceVolumeConstant (Module.finrank ℝ E) A Tminus Tplus α * 1 *
          (r : ℝ) ^ Module.finrank ℝ E := by gcongr
      _ = _ := by rw [mul_one]
  have hset : {y : M | (⟨t, y⟩ : SpaceTime F) ∈
      F.parabolicNeighborhood q (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2) hb} =
      {y : M | (y, t') ∈ transportNeighborhood S.base.metric K hKs q'
        ((A * r : ℝ≥0) : ℝ) ((Tminus * r ^ 2 : ℝ≥0) : ℝ) ((Tplus * r ^ 2 : ℝ≥0) : ℝ)} := by
    ext y
    exact mem_parabolicNeighborhood_evolvingMetricFlowOfSuperRicciFlowOn_iff
      hinterval _ _ _ hab.le (hslab ⟨le_rfl, hab.le⟩) (hslab ⟨hab.le, le_rfl⟩)
      q' (y, t') (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2) hpast'
  let : IsFiniteMeasure (sliceVolume S.base.metric t) :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  rw [hset]
  exact (ofReal_measureReal (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal hbound)

end Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-! ## Theorem 9.8 on the rows (proved) -/

/-- **Bamler I, Theorem 9.8 on one limit row**, on its translated slab flow: with a past buffer
`α r²` above the slab start, `|P*(q; A r, -Tm r², Tp r²) ∩ M_t| ≤ V rⁿ` at every slab time. -/
theorem LimitRow.sliceVolume_slabFlow_parabolicNeighborhood_le [NeZero (Module.finrank ℝ E)]
    {Y : ℝ} (Z : LimitRow.{u} E Y) (A Tminus Tplus r : ℝ≥0) (hr : 0 < r) {α : ℝ} (hα : 0 < α)
    (q : Z.slabFlow.SpaceTime)
    (hpast : Z.shiftStart ≤ (q.time : ℝ) - ((Tminus : ℝ) + α) * (r : ℝ) ^ 2)
    (hb : (q.time : ℝ) - (Tminus * r ^ 2 : ℝ≥0) ∈ Icc Z.shiftStart 0)
    (t : Icc Z.shiftStart 0) :
    sliceVolume Z.shiftMetric t
        {y | (⟨t, y⟩ : Z.slabFlow.SpaceTime) ∈
          Z.slabFlow.parabolicNeighborhood q (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2) hb} ≤
      ENNReal.ofReal (transportSliceVolumeConstant (Module.finrank ℝ E) A Tminus Tplus α *
        (r : ℝ) ^ Module.finrank ℝ E) := by
  let D : RealTimeInterval :=
    { carrier := Icc Z.shiftStart 0
      regular := interior (Icc Z.shiftStart 0)
      initial := 0
      initial_mem := ⟨Z.shiftStart_lt.le, le_rfl⟩
      regular_subset := interior_subset
      regular_isOpen := isOpen_interior
      regular_mem_nhds := fun ht => mem_interior_iff_mem_nhds.mp ht }
  let S : SolutionOn (I := 𝓘(ℝ, E)) (M := Z.M) D := ⟨⟨Z.shiftMetric⟩⟩
  exact volume_parabolicNeighborhood_slice_le_of_ricciFlowOn_scale S ordConnected_Icc
    (fun _ h => h) Z.shift_isRicciFlowOn Z.shift_isEvolvingHeatKernelOn Z.shiftStart_lt
    subset_rfl A Tminus Tplus r hr hα q q.time.2.2 hpast hb t t.2

/-! ## The child -/

variable (E) in
/-- **Child: row P-star slice volumes pass to the limit on `ℛ`** (Bamler III, proof of
`Lem_limit_HK_bound`(b), l.4650–4656, with `Lem_conv_P_star` and Bamler II, Theorem 9.31).
Assume `ℛ ⊆ ℛ*` (`LimitRowRegularStarStatement`). For a limit-row slab limit with tolerances
tending to zero, a limit point `q`, row points `aₖ → q` within `C`, `r > 0` with
`t_q - r² ∈ I`, a time `t` and `B`: if eventually every slice `P*(aₖ; 2r, -2r², 2r²) ∩ M_t` of
the translated row flow has `g_t`-volume `≤ B`, then `|P*(q; r, -r², r²) ∩ ℛ_t| ≤ B`.

*Why true.* If `t > 0` the left side is empty (`I = (-∞, 0]`); `ℛ_0 = ∅` since `𝒳_0` is the
point `x₀`. Let `t ≤ 0` and `K ⊆ P*(q; r) ∩ ℛ_t` compact; by inner regularity it suffices to
bound `|K|`. By `ℛ ⊆ ℛ*` and Bamler II, Theorem 9.31, on a window `(w, 0)`, `w < t_q - 2r²`,
of a far tail there are maps `ψₖ` of a neighbourhood of `K` into the rows at time `t`, with
`ψₖ(y) → y` within `C` uniformly on `K` and `ψₖ^* g_{k,t} → g_t` smoothly, so
`|ψₖ(K)| → |K|`. For `y ∈ K`: `t ∈ [t_q - r², t_q + r²]` and `d^{t_q - r²}_{W₁}(ν_q, ν_y) < r`;
as `t(aₖ) → t_q`, eventually `t ∈ [t(aₖ) - 2r², t(aₖ) + 2r²]` and `t(aₖ) - 2r² < t_q - r²`;
the row distance is monotone in the base time and `ν_{aₖ; s}, ν_{ψₖ(y); s} → ν_{q; s}, ν_{y; s}`
in `W₁` within `C` at `s = t_q - r²`; with the openness of `P*` and the compactness of `K` this
gives `ψₖ(K) ⊆ P*(aₖ; 2r, -2r², 2r²)` eventually (`Lem_conv_P_star`). Hence `|K| ≤ B`. In the
setting of Section 9.4 this is
`SmoothConvergence.sliceVolume_le_of_eventually_parabolicNeighborhood_sliceVolume_le`; the row
P-star of the support pair is the slab-flow P-star meeting the support, of no larger volume.
The rows' kernels are only used at the fixed base time `s`; no past continuity is used. -/
def Thm1560RowPStarVolumeLimitStatement : Prop :=
  LimitRowRegularStarStatement.{u} E →
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
      ∀ (q : R.flow.SpaceTime) (a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime),
        LimitRowPointConverges C q a →
      ∀ (r : ℝ≥0), 0 < r → ∀ (hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times) (t : ℝ)
        (B : ℝ≥0∞),
        (∀ᶠ k in atTop, ∀ (ht : t ∈ Icc (Z (φ k)).shiftStart 0)
          (hbk : ((a k).time : ℝ) - ((2 * r ^ 2 : ℝ≥0) : ℝ) ∈ Icc (Z (φ k)).shiftStart 0),
          sliceVolume (Z (φ k)).shiftMetric t
            {y | (⟨⟨t, ht⟩, y⟩ : (Z (φ k)).slabFlow.SpaceTime) ∈
              (Z (φ k)).slabFlow.parabolicNeighborhood ⟨(a k).time, (a k).point.val⟩
                (2 * r) (2 * r ^ 2) (2 * r ^ 2) hbk} ≤ B) →
        (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
          (((↑) : R.flow.regularPart → R.flow.SpaceTime) ⁻¹'
            R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb) ≤ B

/-! ## The assembly -/

/-- **`Thm1560LimitPStarVolumeStatement`** (Lemma 15.9(b) on `ℛ`) over the child
`Thm1560RowPStarVolumeLimitStatement`, with `Cv = transportSliceVolumeConstant n 2 2 2 1`: the
row bound at doubled parameters holds eventually along row points `aₖ → q`, since the slab
starts tend to `-∞` and `t(aₖ) → t_q`. -/
theorem thm1560LimitPStarVolume_of_children (hL : Thm1560RowPStarVolumeLimitStatement.{u} E) :
    Thm1560LimitPStarVolumeStatement.{u} E := by
  intro hstar _ Y Z hlim φ R C hZ hI hIn hcompat x₀ _ A Tm hbase
  set V : ℝ := transportSliceVolumeConstant (Module.finrank ℝ E) ((2 : ℝ≥0) : ℝ)
    ((2 : ℝ≥0) : ℝ) ((2 : ℝ≥0) : ℝ) 1 with hV
  have hV0 : 0 ≤ V := (zero_lt_one.trans
    (one_lt_transportSliceVolumeConstant (Module.finrank ℝ E) _ _ _ one_pos)).le
  refine ⟨V, hV0, fun q _ r hr hb _ t => ?_⟩
  obtain ⟨a, ha, -⟩ := exists_limitRowPointConverges hZ q
  refine hL hstar Y Z hlim φ R C hZ hI hIn hcompat q a ha r hr hb t _ ?_
  have h1 := (LimitRow.shiftStart_tendsto_atBot Z hlim).comp hZ.1.tendsto_atTop
  have h2 : ∀ᶠ k in atTop, (q.time : ℝ) - 1 < (a k).time :=
    ha.tendsto_time.eventually (lt_mem_nhds (by linarith))
  filter_upwards [h2, h1.eventually (eventually_lt_atBot
    ((q.time : ℝ) - 1 - 3 * (r : ℝ) ^ 2))] with k hk hk'
  intro ht hbk
  have hk'' : (Z (φ k)).shiftStart < (q.time : ℝ) - 1 - 3 * (r : ℝ) ^ 2 := hk'
  refine LimitRow.sliceVolume_slabFlow_parabolicNeighborhood_le (Z (φ k)) 2 2 2 r hr one_pos
    ⟨(a k).time, (a k).point.val⟩ ?_ hbk ⟨t, ht⟩
  change (Z (φ k)).shiftStart ≤ ((a k).time : ℝ) - (((2 : ℝ≥0) : ℝ) + 1) * (r : ℝ) ^ 2
  norm_num
  linarith

end RicciFlow.Bamler.Structure
