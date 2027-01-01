/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingSplitChildrenPrime
import RicciFlow.Order.StrictMonoDiagonal

/-! # Children of (S1′): the tied past limit over windows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50 (TeX line 5331, (i)–(iii),
`eq_y_infty_identities`) and lines 7127–7131. The frozen (S1′) `CentredPastTiedLimitStatement'`
(`CentredLimitSpacetimeSplittingSplitChildrenPrime.lean`) is closed by
`centredPastTiedLimit'_of_children` over two children:

* (W) `CentredPastWindowTiedLimitStatement`: for one window `(a, -1/2)`, a subsequence and a
  limit `y∞` on the window, tied along **every** further subsequence at every regular window
  point, with the window identities (`PastWindowChartIdentities'`) and continuity.
* (R) `CentredPastReachStatement`: every past regular point is the limit within `C` of row points
  at its own time, along a further subsequence of any subsequence.

The assembly (proved here): a diagonal over the windows `aₖ = -k - 1`
(`exists_strictMono_diagonal`, `RicciFlow/Order/StrictMonoDiagonal.lean`); the window limits
agree on overlaps because both are tied along a common subsequence and (R) supplies a row
sequence to test the ties on; `y∞` at time `s` is the window limit with index `⌈-s⌉₊`; the
eventual row condition comes from `shiftStart = -(1/2 + δᵢ⁻¹) → -∞` (`limitRow_shiftStart`,
`CentredPastRows.pos`, `.tendsto`).

## Refutation pass

* (W) True: Theorem 15.50 (i) on a window, with the windowed `C^∞_loc` limit of the normalized
  coordinates on `ℛ_{(a,-1/2)}`; the tie along every further subsequence holds because a local
  smooth limit is a limit along every subsequence, and the tie is vacuous along subsequences
  with a row missing the time. Not vacuous (static flat rows, linear `y`).
* (R) True: at regular points the rows converge smoothly (Bamler II Theorem 9.31), so the
  regular point is the limit within `C` of the glued-map images, once the rows contain its time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] neZero_finrank_euclidean_four

section Vocabulary

variable {I : Set ℝ}

/-- **`PastChartIdentities'` on the window `(a, -1/2)`**: the same three clauses (Gram and
Hessian on chart slices, `HasDerivAt … 0` at interior chart times, slice smoothness), at chart
times `s ∈ (a, -1/2)`. -/
def PastWindowChartIdentities' (F : MetricFlow.{u} I) (a : ℝ)
    (yinf : Fin 2 → F.SpaceTime → ℝ) : Prop :=
  (∀ (c : F.RegularChart) (s : ℝ) (hs : s ∈ c.times), s ∈ Ioo a (-1 / 2) →
    (∀ (j l : Fin 2) (p : c.Carrier), (c.metric s).inner p
      (gradientFun (c.metric s) (fun q => yinf j (c.toSpaceTime (q, ⟨s, hs⟩))) p)
      (gradientFun (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) p) =
        if j = l then 1 else 0) ∧
    ∀ (l : Fin 2) (p : c.Carrier),
      hessTensorAt (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) p = 0) ∧
  (∀ (c : F.RegularChart) (s : ℝ), s ∈ interior c.times → s ∈ Ioo a (-1 / 2) →
    ∀ (p : c.Carrier) (l : Fin 2), HasDerivAt (fun σ => c.chartValue (yinf l) σ p) 0 s) ∧
  (∀ (c : F.RegularChart) (s : ℝ) (hs : s ∈ c.times), s ∈ Ioo a (-1 / 2) → ∀ l : Fin 2,
    ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))))

end Vocabulary

section Tie

variable [NeZero (Module.finrank ℝ E)] {A : ℝ}
  {X : ℕ → ClosedUnitRicciSource.{u} E} {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
  {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
  {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
    (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
    (y i 0) (y i 1) (w i) (T₀ i) (L i)}
  {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}
  {h : CentredPastRows A X e y w T₀ L z p B δ D} {Y : ℝ} {hent : h.PoleEntropy Y}
  {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u}
    (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}

/-- The tie depends on the index map only through its values. -/
theorem CentredLimitPointTieAt.congr_index {κ κ' : ℕ → ℕ} (hk : κ = κ') {s : ℝ}
    {v : Fin 2 → ℝ} {x : R.flow.SpaceTime} (hv : CentredLimitPointTieAt C κ s v x) :
    CentredLimitPointTieAt C κ' s v x := by
  subst hk
  exact hv

end Tie

/-! ## The children -/

/-- **Child (W): the tied limit on one past window** (Bamler III lines 7127–7131, Theorem 15.50
(i)–(iii) on the window `(a, -1/2)`, `eq_y_infty_identities`). For every subsequence `κ` there
are `ξ` and `y∞` such that `y∞` is tied along `κ ∘ ξ ∘ θ`, for **every** further subsequence `θ`,
at every regular point with time in `(a, -1/2)`; `y∞` has the window identities
`PastWindowChartIdentities'` and is continuous on the regular window part.

*Route.* As (γ1a-A) `CentredWindowTiedLimitStatement` on `(a, -1/2)` instead of
`(-3/4, -1/2)`: rows cover the window eventually (`limitRow_shiftStart`); the jointly smooth
chart reads of the glued maps (`LimitRowSpacetimeMaps''`, `joint_smooth`, `time_vector`,
`mem_limitRowStar_of_regularStar`) and interior parabolic estimates give a `C^∞_loc` limit on
`ℛ_{(a,-1/2)}` along a diagonal over a countable compact exhaustion; Gram and Hessian pass to
the limit from the row slice identities (`Thm1550RowSlice*`), and `∂_σ` of the chart read is
the limit of `□ yᵢ = 0` with `Δ y∞ = tr ∇²y∞ = 0`. The tie: a smooth local limit is the limit
along every subsequence of every row sequence converging within `C`. Size: 400–600; next split
(compactness on the window) / (identities) / (tie).

*Refute note.* True. Ties along a subsequence with a row missing the time are vacuous (no row
points at that time), so "every `θ`" adds no false demand. Not vacuous: static flat rows,
linear `y`. Risk carried from the frozen parent: the slice clauses are asked at every chart time
of the window, including chart-boundary times, exactly as in `PastChartIdentities'`. -/
def CentredPastWindowTiedLimitStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ (a : ℝ) (κ : ℕ → ℕ), StrictMono κ → ∃ ξ : ℕ → ℕ, StrictMono ξ ∧
      ∃ yinf : Fin 2 → R.flow.SpaceTime → ℝ,
        (∀ θ : ℕ → ℕ, StrictMono θ → ∀ x ∈ R.flow.regularPart,
          (x.time : ℝ) ∈ Ioo a (-1 / 2) →
          CentredLimitPointTieAt C (fun n => κ (ξ (θ n))) (x.time : ℝ) (fun l => yinf l x) x) ∧
        PastWindowChartIdentities' R.flow a yinf ∧
        ∀ l, ContinuousOn (yinf l) {x | x ∈ R.flow.regularPart ∧ (x.time : ℝ) ∈ Ioo a (-1 / 2)}

/-- **Child (R): past regular points are reached within `C`** (Bamler II Theorem 9.31; Bamler III
Theorem 15.50 setup). Along a further subsequence of any subsequence `σ`, every regular point
`x` at time `< -1/2` is the limit within `C` of row points at the shifted time `x.time`.

*Route.* The rows contain the time `x.time` eventually (`limitRow_shiftStart`, `δᵢ → 0⁺`).
`x ∈ ℛ ⊆ ℛ*` (`limitRowRegularStar`, `mem_limitRowStar_of_regularStar`), and the glued maps of a
window containing `x.time` are tied to `C` (`LimitRowSpacetimeMaps''`, `point_tendsto`), so the
images of `x` under the glued maps converge within `C` to `x`; drop the finitely many rows
without the time (`centredLimitPointsConverge_of_tail`). Size: 150–250.

*Refute note.* True; the subsequence `θ` is allowed, so no claim is made about rows that do
not contain the time. Not vacuous (static flat rows, `xs` the constant point). -/
def CentredPastReachStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ x ∈ pastRegularPart R.flow,
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ xs : ∀ n, (X (φ (σ (θ n)))).data.M,
        CentredLimitPointsConverge C (fun n => σ (θ n)) (fun _ => (x.time : ℝ)) xs x

/-! ## The assembly -/

/-- The window index `⌈-s⌉₊` puts `s < -1/2` in the window `(-⌈-s⌉₊ - 1, -1/2)`. -/
theorem mem_window_natCeil {s : ℝ} (hs : s < -1 / 2) :
    s ∈ Ioo (-(⌈-s⌉₊ : ℝ) - 1) (-1 / 2) := by
  refine ⟨?_, hs⟩
  have := Nat.le_ceil (-s)
  linarith

/-- **(S1′) over (W) and (R).** A diagonal over the windows `(-k - 1, -1/2)`; the window
limits agree on overlaps by (R) and the ties; the row condition from `shiftStart → -∞`. -/
theorem centredPastTiedLimit'_of_children (hW : CentredPastWindowTiedLimitStatement.{u} E)
    (hR : CentredPastReachStatement.{u} E) : CentredPastTiedLimitStatement'.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ₁ hκ₁
  let a : ℕ → ℝ := fun k => -(k : ℝ) - 1
  let P : ℕ → (ℕ → ℕ) → Prop := fun k f => ∃ yk : Fin 2 → R.flow.SpaceTime → ℝ,
    (∀ θ : ℕ → ℕ, StrictMono θ → ∀ x ∈ R.flow.regularPart, (x.time : ℝ) ∈ Ioo (a k) (-1 / 2) →
      CentredLimitPointTieAt C (fun n => κ₁ (f (θ n))) (x.time : ℝ) (fun l => yk l x) x) ∧
    PastWindowChartIdentities' R.flow (a k) yk ∧
    ∀ l, ContinuousOn (yk l) {x | x ∈ R.flow.regularPart ∧ (x.time : ℝ) ∈ Ioo (a k) (-1 / 2)}
  have hstep : ∀ k (g : ℕ → ℕ), StrictMono g → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P k (g ∘ ψ) := by
    intro k g hg
    obtain ⟨ξ, hξ, yk, ht, hi, hc⟩ :=
      hW hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim (a k) (κ₁ ∘ g) (hκ₁.comp hg)
    exact ⟨ξ, hξ, yk, ht, hi, hc⟩
  have hsub : ∀ k (f : ℕ → ℕ), StrictMono f → P k f →
      ∀ ψ : ℕ → ℕ, StrictMono ψ → P k (f ∘ ψ) := by
    rintro k f - ⟨yk, ht, hi, hc⟩ ψ hψ
    exact ⟨yk, fun θ hθ => ht (ψ ∘ θ) (hψ.comp hθ), hi, hc⟩
  obtain ⟨d, hd, hP⟩ := _root_.exists_strictMono_diagonal (P := P) hstep hsub
  choose yk hyt hyi hyc using hP
  let kk : ℝ → ℕ := fun s => ⌈-s⌉₊
  have hkk : ∀ s : ℝ, s < -1 / 2 → s ∈ Ioo (a (kk s)) (-1 / 2) := fun s hs =>
    mem_window_natCeil hs
  let yinf : Fin 2 → R.flow.SpaceTime → ℝ := fun l x => yk (kk (x.time : ℝ)) l x
  -- the rows eventually contain every past time
  have hlive : ∀ s : ℝ, ∃ N : ℕ, ∀ m, N ≤ m →
      (h.limitRow Y hent (φ (κ₁ (d m)))).shiftStart ≤ s := by
    intro s
    have hδ : Tendsto δ atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨h.tendsto, Eventually.of_forall h.pos⟩
    have hinv := (tendsto_inv_nhdsGT_zero.comp hδ).comp
      ((hlim.1.comp (hκ₁.comp hd)).tendsto_atTop)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hinv.eventually_ge_atTop (-(1 / 2) - s))
    refine ⟨N, fun m hm => ?_⟩
    have h1 := hN m hm
    simp only [Function.comp_apply] at h1
    rw [h.limitRow_shiftStart Y hent]
    linarith
  -- the window limits agree on overlaps
  have hcons : ∀ (j k : ℕ) (x : R.flow.SpaceTime), x ∈ R.flow.regularPart →
      (x.time : ℝ) ∈ Ioo (a j) (-1 / 2) → (x.time : ℝ) ∈ Ioo (a k) (-1 / 2) →
      ∀ l, yk j l x = yk k l x := by
    intro j k x hx hj hk l
    have hσ : StrictMono fun n => κ₁ (d (n + (j + k))) :=
      hκ₁.comp (hd.comp fun _ _ hab => Nat.add_lt_add_right hab _)
    obtain ⟨θ, hθ, xs, hxs⟩ := hR hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim _ hσ x
      ⟨hx, hj.2⟩
    have hθk : StrictMono fun n => θ n + k := fun _ _ hab => Nat.add_lt_add_right (hθ hab) k
    have hθj : StrictMono fun n => θ n + j := fun _ _ hab => Nat.add_lt_add_right (hθ hab) j
    have tj := (hyt j _ hθk x hx hj).congr_index (κ' := fun n => κ₁ (d (θ n + (j + k))))
      (funext fun n => by simp only [Nat.add_assoc, Nat.add_comm k j])
    have tk := (hyt k _ hθj x hx hk).congr_index (κ' := fun n => κ₁ (d (θ n + (j + k))))
      (funext fun n => by simp only [Nat.add_assoc])
    exact tendsto_nhds_unique (tj xs hxs l) (tk xs hxs l)
  refine ⟨d, hd, yinf, fun x hx => ?_, ⟨?_, ?_, ?_⟩, fun l => ?_⟩
  · -- the eventual tie
    obtain ⟨N, hN⟩ := hlive (x.time : ℝ)
    refine ⟨N + kk (x.time : ℝ), fun n => hN _ (by omega), ?_⟩
    have hθ : StrictMono fun n => n + N := fun _ _ hab => Nat.add_lt_add_right hab _
    exact (hyt (kk (x.time : ℝ)) _ hθ x hx.1 (hkk _ hx.2)).congr_index
      (funext fun n => by simp only [Function.comp_apply, Nat.add_assoc])
  · intro c s hs hs'
    exact (hyi (kk s)).1 c s hs (hkk s hs')
  · intro c s hsi hs' q l
    have hw := (hyi (kk s)).2.1 c s hsi (hkk s hs') q l
    refine hw.congr_of_eventuallyEq ?_
    have hU : Ioo (a (kk s)) (-1 / 2) ∩ interior c.times ∈ 𝓝 s :=
      inter_mem (isOpen_Ioo.mem_nhds (hkk s hs')) (isOpen_interior.mem_nhds hsi)
    filter_upwards [hU] with σ hσ
    show c.chartValue (yinf l) σ q = c.chartValue (yk (kk s) l) σ q
    have hσc : σ ∈ c.times := interior_subset hσ.2
    rw [c.chartValue_of_mem _ hσc, c.chartValue_of_mem _ hσc]
    have hreg : c.toSpaceTime (q, ⟨σ, hσc⟩) ∈ R.flow.regularPart :=
      ⟨c, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hσ.2), ⟨(q, ⟨σ, hσc⟩), rfl⟩⟩
    exact hcons (kk σ) (kk s) _ hreg (hkk σ hσ.1.2) hσ.1 l
  · intro c s hs hs' l
    exact (hyi (kk s)).2.2 c s hs (hkk s hs') l
  · intro x hx
    set k := kk (x.time : ℝ)
    have hU : {y : R.flow.SpaceTime | (y.time : ℝ) ∈ Ioo (a k) (-1 / 2)} ∈ 𝓝 x :=
      (isOpen_Ioo.preimage R.flow.continuous_time).mem_nhds (hkk _ hx.2)
    refine (continuousWithinAt_inter hU).1 ?_
    have h1 : ContinuousWithinAt (yk k l) (pastRegularPart R.flow ∩
        {y : R.flow.SpaceTime | (y.time : ℝ) ∈ Ioo (a k) (-1 / 2)}) x :=
      (hyc k l x ⟨hx.1, hkk _ hx.2⟩).mono fun y hy => ⟨hy.1.1, hy.2⟩
    refine h1.congr (fun y hy => ?_) rfl
    exact hcons _ k y hy.1.1 (hkk _ hy.1.2) hy.2 l

end RicciFlow.Bamler.Structure
