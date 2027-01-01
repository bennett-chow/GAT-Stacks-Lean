/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitBaseChangeRicciChildren
import RicciFlow.Bamler.Structure.FLimitBaseChange
import RicciFlow.Bamler.MetricFlow.PairRescaling

/-! # Children of the base change K1 (`CentredBaseChangeFlowIsometryStatement`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7125 (`SYNChangeBaseConv`); Bamler II, arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`,
`Thm_change_basepoints` (Theorem 6.40, l.3925–3949). Units as in
`CentredLimitBaseChangeRicciChildren.lean`: forward rows pointed at `(pᵢ, zᵢ + 1/2)`, base rows at
`(pᵢ, zᵢ)`, so forward shifted time `τ` is base shifted time `τ + 1/2`.

K1 is closed by the PROVED assembly `centredBaseChangeFlowIsometry_of_children` over two
K1-specific children:

* (b) `CentredBaseRowSlabIdentificationStatement`: per row, the forward slab pair re-pointed at
  `(pᵢ, zᵢ)` (`MetricFlowPair.repointed`) is isometric, at every time, to the base slab pair on
  `[zᵢ - δᵢ⁻¹, zᵢ)` shifted by `-1/2`;
* (c) `CentredBaseRowTransportStatement` (over (b)): the base-row `𝔽`-convergence to `R'`
  transports, along the row isometries of (b) and the shift, to an `𝔽`-convergence of the
  re-pointed forward rows to a pair `Q` that is flow isometric to `R'_{< 0}` shifted.

and the shared generic results of `FLimitBaseChange.lean`, both PROVED: (BP)
`ConvergesWithinOnCompacts.repointed` (change of basepoint within the given `C`) and the
open-window extension `exists_flowIsometry_restrict_open` (the engine of (G₀)), together with
Lemma 6.4 (`ConvergesWithinOnCompacts.isAEIsometricOn_withLimit`).

Assembly: (BP) along `κ`, then `κ'`, gives `(𝒳ⁱ_{< zᵢ}, ν_{pᵢ,zᵢ}) → (R_{< -1/2}, ν_{x∞})`
within `C` truncated; (c) gives the same rows converging to `Q`; Lemma 6.4 gives an almost-always
isometry `R_{< -1/2} ≅ Q`; full support, H-concentration and future continuity of `R` and `Q`
extend it to every time `< -1/2`; composing with (c)'s isometry `Q ≅ R'_{< 0}` (shifted) gives K1.

No child takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, a Nash
transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, Box210 nullity, fixed-time nullity,
`prop161_frontier`, `cor162_canonical_frontier`, a radius floor, a window curvature bound, an
`Enlarged*` or curvature-decay hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Vocabulary -/

/-- `t` lies in the base-change window `{t | t + 1/2 < 0}` exactly when `t < -1/2`. -/
theorem mem_baseChangeTimes_iff {t : ℝ} : t ∈ baseChangeTimes ↔ t < -1 / 2 := by
  change (t - -1 / 2) / ((1 : ℝ≥0) : ℝ) ^ 2 < 0 ↔ _
  simp only [NNReal.coe_one, one_pow, div_one]
  constructor <;> intro h <;> linarith

theorem baseChangeTimes_eq : baseChangeTimes = Iio (-1 / 2 : ℝ) :=
  ext fun _ => mem_baseChangeTimes_iff

/-- **The re-pointed forward rows.** The limit-row family `Z, φ, R` along `κ`, then `κ'`, each
pair re-pointed (`MetricFlowPair.repointed`) at the point of the family `extend q xs`: the row
points `xs n` and the limit point `q`. -/
abbrev centredRepointedFamily [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (κ : ℕ → ℕ) (q : R.flow.SpaceTime) (xs : ∀ n, (Z (φ (κ n))).slabPair.flow.SpaceTime)
    (κ' : ℕ → ℕ) (o : Option ℕ) :=
  (limitRowFamily Z φ R ((o.map κ').map κ)).repointed
    (MetricFlow.SmoothConvergence.extend (P := fun o => limitRowFamily Z φ R (o.map κ)) q xs
      (o.map κ')).time
    (MetricFlow.SmoothConvergence.extend (P := fun o => limitRowFamily Z φ R (o.map κ)) q xs
      (o.map κ')).point

/-! ## The children -/

/-- **Child (b): row identification of the base slab** (Bamler III lines 7123–7125; the base
rows are the forward rows pointed at `(pᵢ, zᵢ)`). For each row `i` and the row point `x` of the
forward slab pair at shifted time `-1/2` with value `pᵢ` (real time `zᵢ`), the forward slab pair
re-pointed at `x` (times `[zᵢ - δᵢ⁻¹, zᵢ)` in forward shifted units, conjugate kernel
`ν_{pᵢ, zᵢ}`) is isometric AT EVERY TIME to the base slab pair on `[zᵢ - δᵢ⁻¹, zᵢ)` shifted
by `-1/2` (`parabolicRescale 1 (-1/2)`), preserving kernels and distinguished probabilities.

*Why true (route).* Both slab pairs are support pairs (`ofConjugateHeatFlowSupport`) of the
regular-slab kernels of the same solution: the forward at `(pᵢ, zᵢ + 1/2)`, the base at
`(pᵢ, zᵢ)`. On the common slab the regular-slab kernels agree
(`ClosedUnitRicciSource.atRegularPole_conjugateKernelMeasure_eq`, used for the entropy children
in `CentredLimitFlatComponentChildren.lean`), both supports are the whole manifold before the
pole (positivity of the smooth kernel; `Prop_supp_XX`), so the slice maps are `Subtype` re-wraps
of the identity of `M` with the time shift `τ ↦ τ + 1/2`. Kernels: both are the rows of the same
heat kernel; the distinguished flow of the re-pointed pair is `ν_{pᵢ,zᵢ}` of the forward kernel,
equal to the base pole kernel. Size: 200–300 (slice-type bookkeeping through `parabolicRescale`,
`restrict` and the two support subtypes).

*Refute verdict (adversarial).* Not vacuous (static flat rows). The time sets match: forward
`[s - zᵢ - 1/2, -1/2)` and base `[s - zᵢ, 0)` shifted by `-1/2`, with `s = splittingStart`;
the closed end `zᵢ` (base time `0`) is excluded by `repointed` and by `Ico`, where the base pair
has a singleton slice. The values: the hypothesis pins `x` to `(pᵢ, zᵢ)`; without it the
statement is false (a different basepoint gives a different conjugate flow). -/
def CentredBaseRowSlabIdentificationStatement (E : Type uE) [NormedAddCommGroup E]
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
    (Y' : ℝ) (hent' : h.BaseEntropy Y') (i : ℕ)
    (x : (h.limitRow Y hent i).slabPair.flow.SpaceTime),
    (x.time : ℝ) = -1 / 2 → Subtype.val x.point = p i →
    ((h.limitRow Y hent i).slabPair.repointed x.time x.point).IsAEIsometricOn
      (((h.baseRow Y' hent' i).slabPair.restrict
        (Ico_subset_Icc_self : Ico (h.baseRow Y' hent' i).shiftStart 0 ⊆
          Icc (h.baseRow Y' hent' i).shiftStart 0)).parabolicRescale 1 (-1 / 2))
      ((h.limitRow Y hent i).slabPair.repointed x.time x.point).times

/-- **Child (c): transport of the base-row `𝔽`-convergence to the re-pointed forward rows**
(Bamler III line 7123; Bamler II Definitions 5.1, 6.7 and the rescaling of correspondences),
over child (b). Given the base-row `𝔽`-limit `((φ ∘ κ) ∘ κ', R', C')`, the forward row points
`xs n` at `(p_{φ(κ n)}, z_{φ(κ n)})` and a limit point `q` at time `-1/2`: there is a pair `Q`
over `(-∞, 0] ∩ (-∞, -1/2)`, defined at every time, H-concentrated and future continuous, to
which the re-pointed forward rows along `κ ∘ κ'` (`centredRepointedFamily`) converge on compact
time-intervals within some correspondence, and which is flow isometric over `t < -1/2` to
`R'_{< 0}` shifted by `-1/2`.

*Why true (route).* `Q` is `R'` restricted to `(-∞, 0)` and shifted
(`MetricFlowPair.parabolicRescale 1 (-1/2)`, `PairRescaling.lean`), re-based to the ambient
`(-∞, 0] ∩ (-∞, -1/2)` (same times and flow); so the final isometry is the identity, `Q` is
defined at every time (`R'.times = Iic 0`), H-concentrated (`R'.CompactnessBounds`) and future
continuous (`R'` is, and the restriction is to an open-in-the-future window). Convergence: shift
`C'` (`Correspondence.parabolicRescale`, `PairRescalingDistance.lean:64`,
`fDistanceWithin_parabolicRescale`) and restrict it to the window; transport its row side along
the row isometries of (b) (`Correspondence.transportAEFlowIsometry`,
`fDistanceWithin_restrictTime_transportAEFlowIsometry_le`, `CorrespondenceAEIsometry.lean`). The
retained set is empty, so only the within-distances on compact windows of `(-∞, -1/2)` are
needed. Size: 250–400. Next split: (c1) shift and window-restrict an `𝔽`-convergence on compacts
(≤ 150); (c2) transport an `𝔽`-convergence on compacts along per-row pair isometries that are
defined at every row time (≤ 200); (c3) the identity `Q ≅ R'_{<0}` shifted and the regularity of
`Q` (≤ 100).

*Refute verdict (adversarial).* Not vacuous (static flat rows). The rows match index by index:
the base row of `(φ ∘ κ ∘ κ') n` and the forward row `φ (κ (κ' n))` are the same `X` row. The
window excludes base time `0` (forward `-1/2`), where `R'` has its singleton slice and the
re-pointed forward pairs have no time. The correspondence is existential and need not be
compatible with `C`; Lemma 6.4 does not need compatibility. Risk: future continuity of `Q` at
times near `-1/2` uses only times `< -1/2` (the slab is open at the top), so it holds. -/
def CentredBaseRowTransportStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  CentredBaseRowSlabIdentificationStatement.{u} E →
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
    (Y' : ℝ) (hent' : h.BaseEntropy Y')
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (κ : ℕ → ℕ), StrictMono κ →
    ∀ (q : R.flow.SpaceTime), (q.time : ℝ) = -1 / 2 →
    ∀ (xs : ∀ n, (h.limitRow Y hent (φ (κ n))).slabPair.flow.SpaceTime),
    (∀ n, ((xs n).time : ℝ) = -1 / 2 ∧ Subtype.val (xs n).point = p (φ (κ n))) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (R' : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C' : MetricFlow.Correspondence.{u, u}
        (fun o => (limitRowFamily (h.baseRow Y' hent') ((φ ∘ κ) ∘ κ') R' o).flow)
        (Iic (0 : ℝ))),
    ∀ hlim' : IsLimitRowSlabLimit (h.baseRow Y' hent') ((φ ∘ κ) ∘ κ') R' C',
    ∃ Q : MetricFlowPair.{u} (Iic (0 : ℝ) ∩ Iio (q.time : ℝ)),
      Q.times = Iic (0 : ℝ) ∩ Iio (q.time : ℝ) ∧ (∃ H : ℝ≥0, Q.flow.IsHConcentrated H) ∧
      Q.flow.IsFutureContinuous ∧
      (∃ (A'' : Set ℝ) (C'' : MetricFlow.Correspondence.{u, u}
          (fun o => (withLimit (centredRepointedFamily (h.limitRow Y hent) φ R κ q xs κ')
            Q o).flow) A''),
        ConvergesWithinOnCompacts
          (withLimit (centredRepointedFamily (h.limitRow Y hent) φ R κ q xs κ') Q) C'' ∅) ∧
      ∀ hW : baseChangeTimes ⊆ Q.times,
        Nonempty (MetricFlow.FlowIsometry (Q.flow.restrict hW)
          ((R'.flow.restrict ((Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ Iic 0).trans
            hlim'.2.1.symm.subset)).parabolicRescale 1 (-1 / 2)))

/-! ## The proved assembly -/

/-- **K1 over its children** (Bamler III lines 7123–7125). (BP) along `κ ∘ κ'` and (c) give two
`𝔽`-limits of the re-pointed forward rows: `R_{< -1/2}` with `ν_{x∞}`, within `C` truncated, and
`Q`. Lemma 6.4 gives an almost-always isometry; `exists_flowIsometry_restrict_open` (full
support, H-concentration and future continuity of `R` and `Q`) extends it to every time
`t < -1/2`; (c)'s isometry `Q ≅ R'_{< 0}` (shifted) completes the base-change isometry. -/
theorem centredBaseChangeFlowIsometry_of_children
    (hrow : CentredBaseRowSlabIdentificationStatement.{u} E)
    (htrans : CentredBaseRowTransportStatement.{u} E) :
    CentredBaseChangeFlowIsometryStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent Y' hent' φ R C hlim κ hκ c₀ q₀ hq₀ hpts κ' hκ'
    R' C' hlim'
  obtain ⟨xs, hxs, hpt⟩ := hpts
  have hH := (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated
  have hleft : ∃ s : ℝ, s < -1 / 2 ∧ Ioo s (-1 / 2 : ℝ) ⊆ R.times :=
    ⟨-1, by norm_num, fun t ht => by
      rw [hlim.2.1]
      exact mem_Iic.mpr (by linarith [ht.2])⟩
  have hBP := ((hlim.2.2.2.2.2.2.2).comp_strictMono hκ).repointed ordConnected_Iic hH _ _ hpt
    hleft
  have hBP' := hBP.comp_strictMono hκ'
  obtain ⟨Q, hQt, ⟨HQ, hHQ⟩, hQc, ⟨A'', C'', hconv⟩, hiso⟩ :=
    htrans hrow hdim A X e y w T₀ L z p B δ D h Y hent Y' hent' φ R κ hκ
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) rfl xs hxs κ' hκ' R' C' hlim'
  obtain ⟨eiso, -⟩ := hBP'.isAEIsometricOn_withLimit
    (ordConnected_Iic.inter ordConnected_Iio) hconv
  have hWP : baseChangeTimes ⊆ R.times := baseChangeTimes_subset.trans hlim.2.1.symm.subset
  have hWQ : baseChangeTimes ⊆ Q.times := by
    intro t ht
    have ht' : t < -1 / 2 := mem_baseChangeTimes_iff.mp ht
    rw [hQt]
    exact ⟨mem_Iic.mpr (by linarith), ht'⟩
  have hSe : baseChangeTimes ∩ eiso.times ⊆ eiso.times := inter_subset_right
  have hsub : baseChangeTimes \ (baseChangeTimes ∩ eiso.times) ⊆
      (R.times ∩ Iio (-1 / 2 : ℝ)) \ eiso.times := by
    intro t ht
    have ht' : t < -1 / 2 := mem_baseChangeTimes_iff.mp ht.1
    exact ⟨⟨hWP ht.1, ht'⟩, fun he => ht.2 ⟨ht.1, he⟩⟩
  have hnull : volume (baseChangeTimes \ (baseChangeTimes ∩ eiso.times)) = 0 :=
    measure_mono_null hsub eiso.null_left
  obtain ⟨ψ⟩ := exists_flowIsometry_restrict_open R Q hH hHQ
    (by rw [baseChangeTimes_eq]; exact isOpen_Iio) hWP hWQ inter_subset_left hnull
    (fun _ _ => hlim.2.2.1 _) (fun _ _ => hQc _) (eiso.iso.restrict hSe)
  obtain ⟨χ⟩ := hiso hWQ
  exact ⟨ψ.trans χ⟩

end RicciFlow.Bamler.Structure
