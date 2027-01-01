/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelChartSliceApproxProof
import RicciFlow.Bamler.Structure.CentredBaseKernelChartTimeShiftGenProof
import RicciFlow.Bamler.Structure.CentredPoleChartSubconvergeGenProof

/-! # (β-i-a-Gen) The slice identification, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7125; Bamler II, arXiv:2008.09298v2, Theorem 9.31 (`Thm_smooth_convergence`: (a) limits of
points with `r_Rm ≥ r` lie in `ℛ`, (c) convergence within `C` of regular points).

`centredBaseKernelChartSliceIdentificationGen` proves
`CentredBaseKernelChartSliceIdentificationStatementGen E n`
(`CentredBaseKernelLimitConvergenceGenProof.lean`), with no open child. It is the port of the
proved `n = 4` tree

* `centredBaseKernelChartSliceIdentification_of_approx`
  (`CentredBaseKernelChartSliceIdentification.lean:333`),
* `centredBaseKernelChartSliceApprox` (`CentredBaseKernelChartSliceApproxProof.lean:57`),
* `centredBaseKernelChartSeqCapture` (`CentredBaseKernelChartIdentificationCapture.lean:82`).

*Classification of the `n = 4` sub-lemmas.* Reused unchanged (stated over bare `LimitRow`
sequences): `exists_strictMono_diagonal`, `SliceConvergence.exists_open_edist_chart_lt`,
`SliceConvergence.eventually_edist_chart_lt_of_tendsto`,
`centredLimitPointsConverge_index_congr`, `centredLimitPointsConverge_comp_sliceId`,
`centredLimitPointsConverge_of_tail`, `centredLimitPointsConverge_kernel_le`,
`IsLimitRowSlabLimit.eq_toSpaceTime_of_kernel_eq`,
`centredLimitPointsConverge_of_forall_subseq`, `limitRowRegularScaleSubconverge'`,
`limitRowRegularScaleLimitSlice'`, `IsLimitRowSlabLimit.exists_setting_restrict`. Ported
(stated over `CentredPastRows`, but reading the rows only through `h.limitRow` and
`h.limitRow_tolerance_tendsto`): the three proofs above. They are restated here once over an
arbitrary `LimitRow` sequence `Z` with tolerances tending to `0`
(`limitRowChartSeqCapture`, `limitRowChartSliceApprox`, `limitRowChartSliceIdentification`),
and the `n`-dimensional statement is the instance `Z = h.pastLimitRow Y hent`, with
`h.pastLimitRow_tolerance_tendsto`.

Corollaries: (β-Gen) `centredBaseKernelLimitConvergenceGen`, (α1′-Gen) over (α-Gen)
`centredLimitWindowCoordinateGen'_of_poleChartSubconverge`, and, (α-Gen) being proved
(`centredPoleChartSubconvergeGen`), (α1′-Gen) `centredLimitWindowCoordinateGen'` and (D-Gen)
`centredBaseKernelFloorGen`.

No `hBoot`, Box210 nullity, `Thm214Nash`, `NoncollapsedRFLimit*`, all-`φ`, all-`Δ` or
`ℛ = ℛ*` input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric MeasureTheory Manifold DifferentialGeometry
open MeasureTheory.ProbabilityMeasure
open DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Manifold
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Two slab-distance identities (copies of private `n = 4` helpers) -/

/-- The translated row metric is the row metric at the untranslated time. -/
private theorem csig_shiftMetric_eq {Y : ℝ} (Z : LimitRow.{u} E Y) (s : ℝ) :
    Z.shiftMetric s = Z.S.base.metric (Z.T + s) := by
  change scaleMetric 1 one_pos (Z.S.base.metric (Z.T + s / 1)) = _
  rw [div_one]
  exact SmoothRiemannianMetric.ext_inner fun x v w => by
    rw [scaleMetric_inner, one_mul]

/-- The distance of two points of a slab slice is the row distance at the untranslated time. -/
private theorem csig_slab_edist_eq [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : LimitRow.{u} E Y)
    (τ : Z.slabPair.times) (s : ℝ) (hs : (τ : ℝ) = s) (y z : Z.slabPair.flow.Slice τ) :
    edist y z = riemannianEDistOf (Z.S.base.metric (Z.T + s)) y.val z.val := by
  subst hs
  rw [← csig_shiftMetric_eq]
  rfl

/-! ## Pointwise capture over a `LimitRow` sequence -/

/-- **Pointwise capture, over any `LimitRow` sequence.** Port of
`centredBaseKernelChartSeqCapture` (`CentredBaseKernelChartIdentificationCapture.lean:82`), whose
proof reads the rows only through `h.limitRow` and its tolerance limit. -/
theorem limitRowChartSeqCapture [NeZero (Module.finrank ℝ E)] (Y : ℝ)
    (Z : ℕ → LimitRow.{u} E Y) (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (hlim : IsLimitRowSlabLimit Z φ R C) (κ : ℕ → ℕ) (hκ : StrictMono κ)
    (c : R.flow.RegularChart) (s : ℝ) (hs' : s < -1 / 2)
    (Lc : SliceConvergence Z φ s (c.metric s)) (K : Set c.Carrier) (hK : IsCompact K)
    (κ₁ : ℕ → ℕ) (hκ₁ : StrictMono κ₁) (xs : ℕ → c.Carrier) (hxs : ∀ n, xs n ∈ K) :
    ∃ κ₂ : ℕ → ℕ, StrictMono κ₂ ∧
      ∃ (c₁ : R.flow.RegularChart) (hs₁ : s ∈ c₁.times) (y₁ : c₁.Carrier),
        CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ κ₂)) (fun _ => s)
          (fun n => Lc.chart (κ (κ₁ (κ₂ n))) (xs (κ₂ n))) (c₁.toSpaceTime (y₁, ⟨s, hs₁⟩)) := by
  obtain ⟨r, hr, hrad⟩ := Lc.radius_lower K hK
  obtain ⟨η, hη, cK, hcK, hden⟩ := Lc.density_lower K hK
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hrad.and hden)
  -- the potential bound from the kernel floor
  set M : ℝ := -Real.log cK -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (-s)) with hM
  set ρ : ℝ := min r (|M| + 1)⁻¹ with hρ
  have hρpos : 0 < ρ := lt_min hr (inv_pos.2 (by positivity))
  have hρinv : M ≤ ρ⁻¹ := by
    have h1 : ρ ≤ (|M| + 1)⁻¹ := min_le_right _ _
    have h2 : (|M| + 1) ≤ ρ⁻¹ := by
      rw [← inv_inv (|M| + 1)]
      exact inv_anti₀ hρpos h1
    linarith [le_abs_self M]
  let κ'' : ℕ → ℕ := fun k => κ (κ₁ (k + N))
  have hκ'' : StrictMono κ'' := fun a b hab => hκ (hκ₁ (by omega))
  let x : ∀ k, (Z (φ (κ'' k))).M := fun k => Lc.chart (κ (κ₁ (k + N))) (xs (k + N))
  have hfloor : ∀ k, (Z (φ (κ'' k))).RegularScaleFloor' ((fun _ => -s) k) ρ (x k) := by
    intro k
    have hge : N ≤ κ (κ₁ (k + N)) :=
      (Nat.le_add_left N k).trans ((hκ.comp hκ₁).id_le (k + N))
    obtain ⟨h1, h2⟩ := hN _ hge
    have hx := hxs (k + N)
    beta_reduce
    rw [LimitRow.RegularScaleFloor', sub_neg_eq_add]
    refine ⟨?_, ?_⟩
    · exact (ENNReal.ofReal_le_ofReal (min_le_left r _)).trans (h1 _ hx)
    · have hk := h2 0 ⟨by linarith, by linarith⟩ _ hx
      rw [add_zero] at hk
      have hlog := Real.log_le_log hcK hk
      unfold kernelPotential
      rw [show (Z (φ (κ'' k))).T - ((Z (φ (κ'' k))).T + s) = -s by ring]
      refine le_trans ?_ hρinv
      linarith
  -- subconvergence within `C`, and regularity of the limit
  obtain ⟨κ₃, hκ₃, q, hq⟩ := limitRowRegularScaleSubconverge' (E := E) Y Z htol
    φ R C hlim (-s) (by linarith) ρ hρpos κ'' hκ'' (fun _ => -s) tendsto_const_nhds x hfloor
  obtain ⟨zz, hzz⟩ := limitRowRegularScaleLimitSlice' (E := E) Y Z htol
    φ R C hlim (-s) (by linarith) ρ hρpos (κ'' ∘ κ₃) (hκ''.comp hκ₃) (fun _ => -s)
    tendsto_const_nhds
    (fun k => x (κ₃ k)) (fun k => hfloor (κ₃ k)) q hq
  have hqeq : ((zz.1 : R.flow.regularPart) : R.flow.SpaceTime) = q := hzz
  have hzt : ((((zz.1 : R.flow.regularPart) : R.flow.SpaceTime)).time : ℝ) = -(-s) := zz.2.1
  obtain ⟨c₁, -, ⟨⟨y₁, τ⟩, hτ⟩⟩ := (zz.1).2
  have hτs : (τ : ℝ) = s := by
    have h1 := congrArg (fun q : R.flow.SpaceTime => (q.time : ℝ)) hτ
    change (τ : ℝ) = (((zz.1 : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) at h1
    rw [h1, hzt, neg_neg]
  have hs₁ : s ∈ c₁.times := hτs ▸ τ.2
  refine ⟨fun n => κ₃ n + N, fun a b hab => Nat.add_lt_add_right (hκ₃ hab) N, c₁, hs₁, y₁, ?_⟩
  have hpair : ((y₁, ⟨s, hs₁⟩) : c₁.Carrier × c₁.times) = (y₁, τ) :=
    Prod.ext rfl (Subtype.ext hτs.symm)
  rw [hpair, hτ, hqeq]
  obtain ⟨xs', hxs', hc⟩ := hq
  exact ⟨xs', fun n => ⟨(hxs' n).1.trans (neg_neg s), (hxs' n).2⟩, hc⟩

/-! ## The approximation step over a `LimitRow` sequence -/

/-- **Approximation by convergent net points, over any `LimitRow` sequence.** Port of
`centredBaseKernelChartSliceApprox` (`CentredBaseKernelChartSliceApproxProof.lean:57`); the
capture is `limitRowChartSeqCapture`. -/
theorem limitRowChartSliceApprox [NeZero (Module.finrank ℝ E)] (Y : ℝ)
    (Z : ℕ → LimitRow.{u} E Y) (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (hlim : IsLimitRowSlabLimit Z φ R C) (κ : ℕ → ℕ) (hκ : StrictMono κ)
    (c : R.flow.RegularChart) (s : ℝ) (hs' : s < -1 / 2)
    (Lc : SliceConvergence Z φ s (c.metric s)) (K : Set c.Carrier) (hK : IsCompact K)
    (κ₁ : ℕ → ℕ) (hκ₁ : StrictMono κ₁) (x : c.Carrier) (hx : x ∈ K) (ds : ℕ → c.Carrier)
    (hclose : ∀ r : ℝ, 0 < r → ∃ m, ∀ᶠ i in atTop,
      riemannianEDistOf ((Z (φ i)).S.base.metric ((Z (φ i)).T + s))
        (Lc.chart i x) (Lc.chart i (ds m)) < ENNReal.ofReal r)
    (hconv : ∀ m, ∃ (c₁ : R.flow.RegularChart) (hs₁ : s ∈ c₁.times) (y₁ : c₁.Carrier),
      ∀ ψ : ℕ → ℕ, StrictMono ψ →
        CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ ψ)) (fun _ => s)
          (fun n => Lc.chart (κ (κ₁ (ψ n))) (ds m)) (c₁.toSpaceTime (y₁, ⟨s, hs₁⟩))) :
    ∃ (c₁ : R.flow.RegularChart) (hs₁ : s ∈ c₁.times) (y₁ : c₁.Carrier),
      ∀ ψ : ℕ → ℕ, StrictMono ψ →
        CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ ψ)) (fun _ => s)
          (fun n => Lc.chart (κ (κ₁ (ψ n))) x) (c₁.toSpaceTime (y₁, ⟨s, hs₁⟩)) := by
  choose cm hsm ym hcm using hconv
  -- the pointwise capture of `x` along any subsequence of `κ₁`
  have hcapx : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ κ₂ : ℕ → ℕ, StrictMono κ₂ ∧
      ∃ (c₁ : R.flow.RegularChart) (hs₁ : s ∈ c₁.times) (y₁ : c₁.Carrier),
        CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ (ψ ∘ κ₂))) (fun _ => s)
          (fun n => Lc.chart (κ (κ₁ (ψ (κ₂ n)))) x) (c₁.toSpaceTime (y₁, ⟨s, hs₁⟩)) :=
    fun ψ hψ => limitRowChartSeqCapture Y Z htol φ R C hlim κ hκ c s hs' Lc K hK
      (κ₁ ∘ ψ) (hκ₁.comp hψ) (fun _ => x) fun _ => hx
  -- the kernel bound against the net points
  have hnear : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ q : R.flow.SpaceTime,
      CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ σ)) (fun _ => s)
        (fun n => Lc.chart (κ (κ₁ (σ n))) x) q →
      ∀ (r : ℝ) (m : ℕ), (∀ᶠ i in atTop,
        riemannianEDistOf ((Z (φ i)).S.base.metric ((Z (φ i)).T + s))
          (Lc.chart i x) (Lc.chart i (ds m)) < ENNReal.ofReal r) →
      q.time = ((cm m).toSpaceTime (ym m, ⟨s, hsm m⟩)).time ∧
        ∀ (τ : R.times) (h₁ : τ < ((cm m).toSpaceTime (ym m, ⟨s, hsm m⟩)).time)
          (h₂ : τ < q.time),
          wassersteinOnePrimal
            (R.flow.kernelProbability τ ((cm m).toSpaceTime (ym m, ⟨s, hsm m⟩)).time h₁.le
              ((cm m).toSpaceTime (ym m, ⟨s, hsm m⟩)).point)
            (R.flow.kernelProbability τ q.time h₂.le q.point) ≤ ENNReal.ofReal r := by
    intro σ hσ q hq r m hev
    have hj : Tendsto (fun n => κ (κ₁ (σ n))) atTop atTop :=
      (hκ.comp (hκ₁.comp hσ)).tendsto_atTop
    exact centredLimitPointsConverge_kernel_le hlim (hcm m σ hσ) hq
      ((hj.eventually hev).mono fun n hn => (riemannianEDistOf_comm _ _ _).le.trans hn.le)
  -- two limits of `x` along subsequences of `κ₁` agree
  have huniq : ∀ (σ σ' : ℕ → ℕ), StrictMono σ → StrictMono σ' →
      ∀ (c' : R.flow.RegularChart) (a : c'.Carrier × c'.times) (q : R.flow.SpaceTime),
      CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ σ)) (fun _ => s)
        (fun n => Lc.chart (κ (κ₁ (σ n))) x) (c'.toSpaceTime a) →
      CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ σ')) (fun _ => s)
        (fun n => Lc.chart (κ (κ₁ (σ' n))) x) q →
      q = c'.toSpaceTime a := by
    intro σ σ' hσ hσ' c' a q h₁ h₂
    obtain ⟨m₀, hm₀⟩ := hclose 1 one_pos
    have ht₁ := (hnear σ hσ _ h₁ 1 m₀ hm₀).1
    have ht₂ := (hnear σ' hσ' _ h₂ 1 m₀ hm₀).1
    refine hlim.eq_toSpaceTime_of_kernel_eq c' a (ht₁.trans ht₂.symm) fun τ hτ hτ' => ?_
    apply (wassersteinOnePrimal_eq_zero_iff _ _).1
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := by positivity
    obtain ⟨m, hm⟩ := hclose _ hε2
    have ht₁' := (hnear σ hσ _ h₁ _ m hm).1
    have hτm' : τ < ((cm m).toSpaceTime (ym m, ⟨s, hsm m⟩)).time := hτ.trans_eq ht₁'
    have e₁ := (hnear σ hσ _ h₁ _ m hm).2 τ hτm' hτ
    have e₂ := (hnear σ' hσ' _ h₂ _ m hm).2 τ hτm' hτ'
    rw [wassersteinOnePrimal_comm] at e₁
    calc _ ≤ _ := wassersteinOnePrimal_triangle _ _ _
      _ ≤ ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2) := add_le_add e₁ e₂
      _ = 0 + (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves, zero_add, ENNReal.ofReal_coe_nnreal]
  -- the limit along `κ₁`
  obtain ⟨κ₂, hκ₂, c₁, hs₁, y₁, hc₀⟩ := hcapx id strictMono_id
  refine ⟨c₁, hs₁, y₁, fun ψ hψ => ?_⟩
  -- row points of `x` at the time `s`, from the convergence of `ds 0`
  obtain ⟨ws, hws, -⟩ := hcm 0 ψ hψ
  have hneg : ∀ n, ((ws n).time : ℝ) < 0 := fun n => by
    rw [(hws n).1]
    linarith
  refine centredLimitPointsConverge_of_forall_subseq
    (fun n => (Z (φ (κ (κ₁ (ψ n))))).slabPointAt (ws n).time (hneg n)
      (Lc.chart (κ (κ₁ (ψ n))) x)) (fun n => ⟨(hws n).1, rfl⟩) fun σ hσ => ?_
  obtain ⟨κ₃, hκ₃, c₂, hs₂, y₂, hc⟩ := hcapx (ψ ∘ σ) (hψ.comp hσ)
  refine ⟨κ₃, hκ₃, ?_⟩
  have heq := huniq κ₂ ((ψ ∘ σ) ∘ κ₃) hκ₂ ((hψ.comp hσ).comp hκ₃) c₁ (y₁, ⟨s, hs₁⟩)
    (c₂.toSpaceTime (y₂, ⟨s, hs₂⟩)) hc₀ hc
  rw [← heq]
  exact hc

/-! ## The slice identification over a `LimitRow` sequence -/

/-- **The slice identification, over any `LimitRow` sequence.** Port of
`centredBaseKernelChartSliceIdentification_of_approx`
(`CentredBaseKernelChartSliceIdentification.lean:333`) with the approximation step
`limitRowChartSliceApprox` and the capture `limitRowChartSeqCapture`. -/
theorem limitRowChartSliceIdentification [NeZero (Module.finrank ℝ E)] (Y : ℝ)
    (Z : ℕ → LimitRow.{u} E Y) (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (hlim : IsLimitRowSlabLimit Z φ R C) (κ : ℕ → ℕ) (hκ : StrictMono κ)
    (c : R.flow.RegularChart) (s : ℝ) (hs' : s < -1 / 2)
    (Lc : SliceConvergence Z φ s (c.metric s)) (K : Set c.Carrier) (hK : IsCompact K) :
    ∃ κ₁ : ℕ → ℕ, StrictMono κ₁ ∧
      ∀ x ∈ K, ∃ (c₁ : R.flow.RegularChart) (hs₁ : s ∈ c₁.times) (y₁ : c₁.Carrier),
        ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ n, xs n ∈ K) →
          Tendsto xs atTop (𝓝 x) →
          CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ ψ)) (fun _ => s)
            (fun n => Lc.chart (κ (κ₁ (ψ n))) (xs n)) (c₁.toSpaceTime (y₁, ⟨s, hs₁⟩)) := by
  have hs0 : s < 0 := by linarith
  -- the used slabs contain `s`
  obtain ⟨N₀, hN₀⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim s
  have hslab : ∀ i, N₀ ≤ i → s ∈ Icc (Z (φ (κ i))).shiftStart 0 := by
    intro i hi
    have h1 := (hN₀ N₀ le_rfl).1 (κ i - N₀)
    rw [Nat.sub_add_cancel (hi.trans (hκ.id_le i))] at h1
    exact ⟨h1.le, hs0.le⟩
  -- finite nets of `K` for the row distances
  have hnet : ∀ m : ℕ, ∃ F : Finset c.Carrier, (∀ d ∈ F, d ∈ K) ∧ ∀ x ∈ K, ∃ d ∈ F,
      ∀ᶠ i in atTop, riemannianEDistOf ((Z (φ i)).S.base.metric ((Z (φ i)).T + s))
        (Lc.chart i x) (Lc.chart i d) < ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    intro m
    choose U hUo hdU hev using fun d : c.Carrier =>
      Lc.exists_open_edist_chart_lt d (r := 1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨F, hFK, hcov⟩ := hK.elim_nhds_subcover U fun d _ => (hUo d).mem_nhds (hdU d)
    refine ⟨F, hFK, fun x hx => ?_⟩
    obtain ⟨d, hdF, hxd⟩ := mem_iUnion₂.1 (hcov hx)
    exact ⟨d, hdF, (hev d).mono fun i hi => hi x hxd⟩
  choose F hFK hFcov using hnet
  rcases K.eq_empty_or_nonempty with hKe | ⟨x₀, hx₀⟩
  · refine ⟨id, strictMono_id, fun x hx => ?_⟩
    rw [hKe] at hx
    exact absurd hx (notMem_empty x)
  -- an enumeration of the net points
  have hDne : (⋃ m, (F m : Set c.Carrier)).Nonempty := by
    obtain ⟨d, hdF, -⟩ := hFcov 0 x₀ hx₀
    exact ⟨d, mem_iUnion.2 ⟨0, hdF⟩⟩
  obtain ⟨dk, hdk⟩ := (countable_iUnion fun m => (F m).countable_toSet).exists_eq_range hDne
  have hdkK : ∀ k, dk k ∈ K := fun k => by
    have h1 : dk k ∈ ⋃ m, (F m : Set c.Carrier) := by rw [hdk]; exact mem_range_self k
    obtain ⟨m, hm⟩ := mem_iUnion.1 h1
    exact hFK m _ hm
  -- the diagonal subsequence
  let P : ℕ → (ℕ → ℕ) → Prop := fun k σ =>
    ∃ (c₁ : R.flow.RegularChart) (hs₁ : s ∈ c₁.times) (y₁ : c₁.Carrier),
      ∀ ψ : ℕ → ℕ, StrictMono ψ →
        CentredLimitPointsConverge C (κ ∘ (σ ∘ ψ)) (fun _ => s)
          (fun n => Lc.chart (κ (σ (ψ n))) (dk k)) (c₁.toSpaceTime (y₁, ⟨s, hs₁⟩))
  have hcap : ∀ k σ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ P k (σ ∘ τ) := by
    intro k σ hσ
    obtain ⟨κ₂, hκ₂, c₁, hs₁, y₁, hc⟩ := limitRowChartSeqCapture Y Z htol φ R C hlim κ hκ c s
      hs' Lc K hK σ hσ (fun _ => dk k) fun _ => hdkK k
    exact ⟨κ₂, hκ₂, c₁, hs₁, y₁, fun ψ hψ => centredLimitPointsConverge_comp_sliceId hc hψ⟩
  have hsub : ∀ k σ τ, StrictMono τ → P k σ → P k (σ ∘ τ) := by
    rintro k σ τ hτ ⟨c₁, hs₁, y₁, hc⟩
    exact ⟨c₁, hs₁, y₁, fun ψ hψ => hc (τ ∘ ψ) (hτ.comp hψ)⟩
  have htail : ∀ k σ (M : ℕ), StrictMono σ → (∀ n, N₀ ≤ σ n) →
      P k (fun n => σ (n + M)) → P k σ := by
    rintro k σ M hσ hσN ⟨c₁, hs₁, y₁, hc⟩
    refine ⟨c₁, hs₁, y₁, fun ψ hψ => ?_⟩
    have hψM : ∀ n, M ≤ ψ (n + M) := fun n => (Nat.le_add_left M n).trans (hψ.id_le _)
    let ψ' : ℕ → ℕ := fun n => ψ (n + M) - M
    have hψ' : StrictMono ψ' := by
      intro a b hab
      have h1 := hψ (Nat.add_lt_add_right hab M)
      have h2 := hψM a
      have h3 := hψM b
      change ψ (a + M) - M < ψ (b + M) - M
      omega
    have heq : κ ∘ ((fun n => σ (n + M)) ∘ ψ') = fun n => κ (σ (ψ (n + M))) := by
      funext n
      change κ (σ (ψ (n + M) - M + M)) = κ (σ (ψ (n + M)))
      rw [Nat.sub_add_cancel (hψM n)]
    have h2 := centredLimitPointsConverge_index_congr Lc.chart (fun _ => dk k) heq (hc ψ' hψ')
    exact centredLimitPointsConverge_of_tail hs0 (fun n => hslab _ (hσN _)) M h2
  obtain ⟨κ₁, hκ₁, -, hP⟩ := exists_strictMono_diagonal P N₀ hcap hsub htail
  refine ⟨κ₁, hκ₁, fun x hx => ?_⟩
  -- the limit of the chart images of `x`, from the approximation step
  choose ds hdsF hdsc using fun m => hFcov m x hx
  have hclose : ∀ r : ℝ, 0 < r → ∃ m, ∀ᶠ i in atTop,
      riemannianEDistOf ((Z (φ i)).S.base.metric ((Z (φ i)).T + s))
        (Lc.chart i x) (Lc.chart i (ds m)) < ENNReal.ofReal r := by
    intro r hr
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
    exact ⟨m, (hdsc m).mono fun i hi => hi.trans_le (ENNReal.ofReal_le_ofReal hm.le)⟩
  have hconv : ∀ m, ∃ (c₁ : R.flow.RegularChart) (hs₁ : s ∈ c₁.times) (y₁ : c₁.Carrier),
      ∀ ψ : ℕ → ℕ, StrictMono ψ →
        CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ ψ)) (fun _ => s)
          (fun n => Lc.chart (κ (κ₁ (ψ n))) (ds m)) (c₁.toSpaceTime (y₁, ⟨s, hs₁⟩)) := by
    intro m
    have h1 : ds m ∈ range dk := by rw [← hdk]; exact mem_iUnion.2 ⟨m, hdsF m⟩
    obtain ⟨k, hk⟩ := h1
    rw [← hk]
    exact hP k
  obtain ⟨c₁, hs₁, y₁, hcx⟩ := limitRowChartSliceApprox Y Z htol φ R C hlim κ hκ c s hs' Lc K
    hK κ₁ hκ₁ x hx ds hclose hconv
  refine ⟨c₁, hs₁, y₁, fun ψ hψ xs hxsK hxs => ?_⟩
  -- perturbation from `x` to `xs n`
  obtain ⟨ys, hys, hc⟩ := hcx ψ hψ
  have hyneg : ∀ n, ((ys n).time : ℝ) < 0 := fun n => (hys n).1.trans_lt hs0
  let zs : ∀ n, (Z (φ (κ (κ₁ (ψ n))))).slabPair.flow.SpaceTime := fun n =>
    (Z (φ (κ (κ₁ (ψ n))))).slabPointAt (ys n).time (hyneg n) (Lc.chart (κ (κ₁ (ψ n))) (xs n))
  unfold CentredLimitPointsConverge
  refine ⟨zs, fun n => ⟨(hys n).1, rfl⟩, ?_⟩
  set q := c₁.toSpaceTime (y₁, ⟨s, hs₁⟩) with hq
  let Xo : ∀ o : Option ℕ, (limitRowFamily Z φ R (o.map (κ ∘ (κ₁ ∘ ψ)))).flow.SpaceTime :=
    MetricFlow.SmoothConvergence.extend
      (P := fun o => limitRowFamily Z φ R (o.map (κ ∘ (κ₁ ∘ ψ)))) q ys
  let yo : ∀ o : Option ℕ,
      (limitRowFamily Z φ R (o.map (κ ∘ (κ₁ ∘ ψ)))).flow.Slice (Xo o).time :=
    fun o => match o with
    | none => q.point
    | some n => (zs n).point
  have hj : Tendsto (fun n => κ (κ₁ (ψ n))) atTop atTop :=
    (hκ.comp (hκ₁.comp hψ)).tendsto_atTop
  have hd : Tendsto (fun n => edist (yo (some n)) (Xo (some n)).point) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact Eventually.of_forall fun _ => le_top
    filter_upwards [Lc.eventually_edist_chart_lt_of_tendsto hxs hj
      (ENNReal.toReal_pos hε.ne' hεt)] with n hn
    have he := csig_slab_edist_eq (Z (φ (κ (κ₁ (ψ n))))) (ys n).time s
      (hys n).1 (zs n).point (ys n).point
    refine (le_of_eq he).trans ?_
    rw [(hys n).2]
    exact (hn.trans_eq (ENNReal.ofReal_toReal hεt)).le
  have h1 := hc.of_tendsto_edist (x' := yo) rfl hd
  have hY : (fun o : Option ℕ => (⟨(Xo o).time, yo o⟩ :
      (limitRowFamily Z φ R (o.map (κ ∘ (κ₁ ∘ ψ)))).flow.SpaceTime)) =
      MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily Z φ R (o.map (κ ∘ (κ₁ ∘ ψ)))) q zs := by
    funext o
    cases o <;> rfl
  exact (pointConvergesWithin_congr hY ∅).1 h1

/-! ## (β-i-a-Gen), proved, and its corollaries -/

/-- **(β-i-a-Gen), proved.** The instance `Z = h.pastLimitRow Y hent` of
`limitRowChartSliceIdentification`, with chart time `t` and the tolerance limit
`h.pastLimitRow_tolerance_tendsto`. -/
theorem centredBaseKernelChartSliceIdentificationGen {n : ℕ} :
    CentredBaseKernelChartSliceIdentificationStatementGen.{u} E n := by
  intro _ _ _ A X y s p B δ D h Y hent φ R C hlim κ hκ c t _ ht' Lc K hK
  exact limitRowChartSliceIdentification Y (h.pastLimitRow Y hent)
    (h.pastLimitRow_tolerance_tendsto Y hent) φ R C hlim κ hκ c t ht' Lc K hK

/-- **(β-Gen), proved** (an implication from (BP-Gen), by the form of the statement). -/
theorem centredBaseKernelLimitConvergenceGen {n : ℕ} :
    CentredBaseKernelLimitConvergenceStatementGen.{u} E n :=
  centredBaseKernelLimitConvergenceGen_of_sliceIdentification
    centredBaseKernelChartSliceIdentificationGen

/-- **(α1′-Gen) over (α-Gen) alone.** -/
theorem centredLimitWindowCoordinateGen'_of_poleChartSubconverge {n : ℕ}
    (hα : CentredPoleChartSubconvergeStatementGen.{u} E n) :
    CentredLimitWindowCoordinateStatementGen'.{u} E n :=
  centredLimitWindowCoordinateGen'_of_sliceIdentification hα
    centredBaseKernelChartSliceIdentificationGen

/-- **(α1′-Gen), proved**, (α-Gen) being proved (`centredPoleChartSubconvergeGen`). -/
theorem centredLimitWindowCoordinateGen' {n : ℕ} :
    CentredLimitWindowCoordinateStatementGen'.{u} E n :=
  centredLimitWindowCoordinateGen'_of_poleChartSubconverge centredPoleChartSubconvergeGen

/-- **(D-Gen), the base-kernel floor, proved**: both (β-Gen) children being proved. -/
theorem centredBaseKernelFloorGen {n : ℕ} :
    CentredBaseKernelFloorStatementGen.{u} E n :=
  centredBaseKernelFloorGen_of_identification centredBaseKernelChartSliceIdentificationGen
    centredBaseKernelChartTimeShiftGen

end RicciFlow.Bamler.Structure
