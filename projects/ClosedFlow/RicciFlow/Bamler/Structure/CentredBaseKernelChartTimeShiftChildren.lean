/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelChartIdentificationChildren
import RicciFlow.Bamler.Structure.LimitRowChartTimesNhd
import RicciFlow.Bamler.Structure.LimitRowWorldlineTransportChildren
import RicciFlow.Bamler.Structure.LimitRowImageWorldlineStaticProof

/-! # The time shift (β-i-b), over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7125; Bamler II, arXiv:2008.09298v2, Theorem 9.31 (`Thm_smooth_convergence`: (b)
`ψ_k^* ∂_t → ∂_t`, (c) convergence within `C` of regular points).

`centredBaseKernelChartTimeShift_of_children` proves the frozen
`CentredBaseKernelChartTimeShiftStatement` (`CentredBaseKernelChartIdentificationChildren.lean`)
over two named open children:

* `CentredBaseKernelChartLocalCaptureStatement` (**continuity of the limit map into a chart**):
  if the chart points of `x ∈ K` converge at time `s` to `c₁(y₁, s)`, then for `x'` near `x` in
  `K` the chart points of `x'` converge at time `s` to a point `c₁(y', s)` of the same chart;
* `LimitRowWorldlineForwardTransportStatement` (**forward worldline transport**, Theorem
  9.31(b) run forwards): the mirror of the proved `LimitRowWorldlineTransportStatement` for a
  later time `t' ≥ t`. Proved in `CentredBaseKernelChartTimeShiftForward.lean`
  (`limitRowWorldlineForwardTransport`), where (β-i-b) is closed over the first child alone
  (`centredBaseKernelChartTimeShift_of_localCapture`).

The rest is proved here:

* chart times are a neighbourhood of `s < 0` (`limitRowChartTimesNhd`), so each chart carries a
  two-sided window `[s - η, s + η]` inside its interior times;
* compactness of `K` (`IsCompact.elim_nhds_subcover'`) makes `η` uniform;
* `shiftStart → -∞` gives `κ₂` (drop finitely many rows) so that every used slab contains
  `s - η`;
* backwards in time the proved `LimitRowWorldlineTransportStatement`
  (`limitRowWorldlineTransport_of_children limitRowImageWorldlineClose`), forwards the child.

No `hBoot`, Box210 nullity, `Thm214Nash`, `NoncollapsedRFLimit*`, all-`φ`, all-`Δ` or
`ℛ = ℛ*` input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

/-- **Child (continuity of the limit map into a chart).** Binders and hypothesis of
`CentredBaseKernelChartTimeShiftStatement`. If the chart points of `x ∈ K` converge at time `s`
(along every further subsequence, for every `x'ₙ → x` in `K`) to the regular chart point
`c₁(y₁, s)`, then for every `x'` of `K` near `x` there is a point `y'` of the same chart `c₁`
to which the chart points of `x'` converge at time `s` in the same sense.

*Why true (route).* Let `ι` be the limit map of the hypothesis. (1) *Continuity*: if `x'_m → x`
in `K`, choose row indices `n_m` increasing so fast that the chart point of `x'_m` in row `n_m`
is within `1/m` of `ι(x'_m)` in the common metric space of `C` at time `s`; the sequence
`x'_m` along `n_m` converges to `x`, so by the hypothesis at `x` its chart points converge to
`ι(x)`, and the triangle inequality gives `d_s(ι(x'_m), ι(x)) → 0` (the limit slice embeds
isometrically). Producers: `limitRowSpacetimeWholeSequence'`, `limitRowConvergeImageClose`,
`PointConvergesWithin.of_tendsto_edist`. (2) *Openness*: the image of `c₁` is open in the
natural topology (`c₁.isOpenEmbedding`), and a `d_s`-ball of the slice lies in a two-sided
parabolic ball `P*(ι(x); r)` (monotonicity of `d_{W_1}` along the conjugate heat kernel), so
`ι(x') = c₁(y', s)` for `x'` near `x`. (3) *Uniqueness of limits* within `C` at one time
(Hausdorff common space) makes `c₁(y', s)` the limit for every sequence and subsequence.
Size: 250–400.

*Refute verdict.* Not false on junk: only eventual behaviour, and `K ⊆ Lc.domain i`
eventually. Empty `K`: vacuous. Not vacuous: static flat rows, `Lc.chart` convergent isometric
embeddings, `c₁` the flat chart. The chart `c₁` is fixed by the premise, and `y'` may depend
on `x'` only. The premise at `x` alone would not suffice (it says nothing about `x' ≠ x`); the
hypothesis at all points of `K` supplies the limits `ι(x')`. -/
def CentredBaseKernelChartLocalCaptureStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ : ℕ → ℕ, StrictMono κ →
    ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 →
    ∀ Lc : SliceConvergence (h.limitRow Y hent) φ s (c.metric s),
    ∀ K : Set c.Carrier, IsCompact K →
    ∀ κ₁ : ℕ → ℕ, StrictMono κ₁ →
    (∀ x ∈ K, ∃ (c₁ : R.flow.RegularChart) (hs₁ : s ∈ c₁.times) (y₁ : c₁.Carrier),
        ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ n, xs n ∈ K) →
          Tendsto xs atTop (𝓝 x) →
          CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ ψ)) (fun _ => s)
            (fun n => Lc.chart (κ (κ₁ (ψ n))) (xs n)) (c₁.toSpaceTime (y₁, ⟨s, hs₁⟩))) →
    ∀ x ∈ K, ∀ (c₁ : R.flow.RegularChart) (hs₁ : s ∈ c₁.times) (y₁ : c₁.Carrier),
      (∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ n, xs n ∈ K) →
          Tendsto xs atTop (𝓝 x) →
          CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ ψ)) (fun _ => s)
            (fun n => Lc.chart (κ (κ₁ (ψ n))) (xs n)) (c₁.toSpaceTime (y₁, ⟨s, hs₁⟩))) →
      ∀ᶠ x' in 𝓝 x, x' ∈ K → ∃ y' : c₁.Carrier,
        ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ n, xs n ∈ K) →
          Tendsto xs atTop (𝓝 x') →
          CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ ψ)) (fun _ => s)
            (fun n => Lc.chart (κ (κ₁ (ψ n))) (xs n)) (c₁.toSpaceTime (y', ⟨s, hs₁⟩))

/-- **Child (forward worldline transport; Bamler II Theorem 9.31(b) run forwards).** The mirror
of the proved `LimitRowWorldlineTransportStatement` (child 8 of
`CentredPastFlatLimitAdapterChildren.lean`) for a later time: if row points `xₙ` at shifted
time `t` converge within `C` to `c(q, t)` and the segment `[t, t']` of the worldline of `q` lies
in the interior of the chart times, then the same row points at the later shifted time `t'`
converge within `C` to `c(q, t')`.

*Why true (route).* As for the backward statement (`limitRowWorldlineTransport_of_children`):
the converse of Theorem 9.31(c) (`limitRowConvergeImageClose`) turns convergence at `t` into
`d_{g(T+t)}(ψ_k c(q, t), x_n) → 0`; the image worldline is nearly static over `[t, t']`
(`LimitRowImageWorldlineStaticStatement`, anchored at either end by the uniform smallness of
`∂_s ψ_k c(q, s)`), there is a curvature-radius floor along it (`limitRowGlueRadiusFloorClosed`),
and the Ricci flow distance distortion `|∂_s d_s| ≤ C r⁻² d_s` is two-sided, so Grönwall runs
from `t` up to `t'`; then `D.point_tendsto` and `PointConvergesWithin.of_tendsto_edist` at
`c(q, t')`. Size: 250–400 (mostly a mirror of the backward proof).

*Refute verdict.* Not vacuous (static flat rows). The interior binder on `[t, t']` is what
keeps the worldline inside `ℛ` up to `t'`; without it the forward statement is false (a
regular worldline can die forwards, Bamler II Example after Theorem 9.58), which is exactly why
no forward survival from a radius bound alone is used. The rows are closed Ricci flows on the
whole slab `[shiftStart, 0]`, and `t' < 0` (interior of `Iic 0`), so the row points at `t'`
exist for every `n`. -/
def LimitRowWorldlineForwardTransportStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (x : ∀ n, (Z (φ (κ n))).M) (c : R.flow.RegularChart)
        (q : c.Carrier) (t t' : ℝ) (ht : t ∈ c.times) (ht' : t' ∈ c.times),
        t ≤ t' → Icc t t' ⊆ interior c.times → (∀ n, (Z (φ (κ n))).shiftStart ≤ t) →
        CentredLimitPointsConverge C κ (fun _ => t) x (c.toSpaceTime (q, ⟨t, ht⟩)) →
        CentredLimitPointsConverge C κ (fun _ => t') x (c.toSpaceTime (q, ⟨t', ht'⟩))

/-! ## The assembly -/

/-- The translated slab starts of the centred rows tend to `-∞`. -/
theorem CentredPastRows.limitRow_shiftStart_tendsto_atBot [NeZero (Module.finrank ℝ E)]
    {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
    {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
    {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i)}
    {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y) :
    Tendsto (fun i => (h.limitRow Y hent i).shiftStart) atTop atBot := by
  have hpos : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.tendsto, Eventually.of_forall h.pos⟩
  have h2 : Tendsto (fun i => 1 / 2 + (δ i)⁻¹) atTop atTop :=
    tendsto_atTop_add_const_left _ _ hpos.inv_tendsto_nhdsGT_zero
  exact (tendsto_neg_atTop_atBot.comp h2).congr fun i =>
    (h.limitRow_shiftStart Y hent i).symm

/-- **(β-i-b) over its children.** `CentredBaseKernelChartTimeShiftStatement` from the local
capture child and the forward transport child; backwards in time the proved
`LimitRowWorldlineTransportStatement`. Conditional on the two open children. -/
theorem centredBaseKernelChartTimeShift_of_children
    (hcap : CentredBaseKernelChartLocalCaptureStatement.{u} E)
    (hfwd : LimitRowWorldlineForwardTransportStatement.{u} E) :
    CentredBaseKernelChartTimeShiftStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c s hs hs' Lc K hK κ₁ hκ₁ hid
  have htol := h.limitRow_tolerance_tendsto Y hent
  have hbwd : LimitRowWorldlineTransportStatement.{u} E :=
    limitRowWorldlineTransport_of_children limitRowImageWorldlineClose
  -- the good property of a point: a chart with a two-sided window of half-width `η` at `s`
  let Good : ℝ → c.Carrier → Prop := fun η x =>
    ∃ (c' : R.flow.RegularChart) (hs' : s ∈ c'.times) (y' : c'.Carrier),
      Icc (s - η) (s + η) ⊆ interior c'.times ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ n, xs n ∈ K) →
        Tendsto xs atTop (𝓝 x) →
        CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ ψ)) (fun _ => s)
          (fun n => Lc.chart (κ (κ₁ (ψ n))) (xs n)) (c'.toSpaceTime (y', ⟨s, hs'⟩))
  have hmono : ∀ η η' x, η' ≤ η → Good η x → Good η' x := by
    rintro η η' x hle ⟨c', hs'', y', hwin, hcv⟩
    exact ⟨c', hs'', y', (Icc_subset_Icc (by linarith) (by linarith)).trans hwin, hcv⟩
  -- Step 1: local windows
  have hloc : ∀ x ∈ K, ∃ η : ℝ, 0 < η ∧ ∀ᶠ x' in 𝓝 x, x' ∈ K → Good η x' := by
    intro x hx
    obtain ⟨c₁, hs₁, y₁, hcv⟩ := hid x hx
    have hnhd := limitRowChartTimesNhd (E := E) Y (h.limitRow Y hent) htol φ R C hlim c₁ s hs₁
      (by linarith) ⟨y₁⟩
    have hRn : R.times ∈ 𝓝 s := by
      rw [hlim.2.1]
      exact Iic_mem_nhds (by linarith)
    rw [nhdsWithin_eq_nhds.2 hRn] at hnhd
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hnhd))
    refine ⟨ε / 2, half_pos hε, ?_⟩
    filter_upwards [hcap hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c s hs hs' Lc K
      hK κ₁ hκ₁ hid x hx c₁ hs₁ y₁ hcv] with x' hx' hx'K
    obtain ⟨y', hy'⟩ := hx' hx'K
    refine ⟨c₁, hs₁, y', ?_, hy'⟩
    intro τ hτ
    apply hball
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  -- Step 2: a uniform window by compactness
  choose ηf hηf hU using hloc
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => {x' | x' ∈ K → Good (ηf x hx) x'})
    (fun x hx => hU x hx)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ x ∈ t, ε ≤ ηf x.1 x.2) ∧ ε < -(s + 1 / 2) ∧ ε ∈ Ioi 0 := by
    refine ((Filter.eventually_all_finset t).2 fun x _ => ?_).and
      ((?_ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < -(s + 1 / 2)).and self_mem_nhdsWithin)
    · exact eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hηf x.1 x.2))
    · exact eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by linarith))
  obtain ⟨η, hηt, hηs, hη⟩ := hev.exists
  have hη0 : 0 < η := hη
  have hgood : ∀ x ∈ K, Good η x := by
    intro x hx
    obtain ⟨x₀, hx₀, hxU⟩ := mem_iUnion₂.1 (ht hx)
    exact hmono _ _ x (hηt x₀ hx₀) (hxU hx)
  -- Step 3: drop the rows whose slab does not contain `s - η`
  have hss := (h.limitRow_shiftStart_tendsto_atBot Y hent).comp
    ((hlim.1.comp (hκ.comp hκ₁)).tendsto_atTop)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hss.eventually (eventually_le_atBot (s - η)))
  let κ₂ : ℕ → ℕ := fun n => n + N
  have hκ₂ : StrictMono κ₂ := fun _ _ hab => Nat.add_lt_add_right hab N
  refine ⟨κ₂, hκ₂, η, hη0, hηs, ?_⟩
  -- Step 4: transport along the chart worldline in both directions
  intro x hx σ hσ
  obtain ⟨c', hs'c, y', hwin, hcv⟩ := hgood x hx
  have ht' : s + σ ∈ c'.times :=
    interior_subset (hwin ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
  refine ⟨c', s + σ, ht', y', rfl, ?_⟩
  intro ψ hψ xs hxsK hxs
  have h0 := hcv (κ₂ ∘ ψ) (hκ₂.comp hψ) xs hxsK hxs
  have hstart : ∀ n, (h.limitRow Y hent (φ ((κ ∘ ((κ₁ ∘ κ₂) ∘ ψ)) n))).shiftStart ≤ s - η :=
    fun n => hN (ψ n + N) (Nat.le_add_left N (ψ n))
  have hmono' : StrictMono (κ ∘ ((κ₁ ∘ κ₂) ∘ ψ)) := hκ.comp ((hκ₁.comp hκ₂).comp hψ)
  rcases le_total σ 0 with hσ0 | hσ0
  · exact hbwd Y (h.limitRow Y hent) htol φ R C hlim _ hmono' _ c' y' s (s + σ) hs'c ht'
      (by linarith) ((Icc_subset_Icc (by linarith [hσ.1]) (by linarith)).trans hwin)
      (fun n => (hstart n).trans (by linarith [hσ.1])) h0
  · exact hfwd Y (h.limitRow Y hent) htol φ R C hlim _ hmono' _ c' y' s (s + σ) hs'c ht'
      (by linarith) ((Icc_subset_Icc (by linarith) (by linarith [hσ.2])).trans hwin)
      (fun n => (hstart n).trans (by linarith)) h0

end RicciFlow.Bamler.Structure
