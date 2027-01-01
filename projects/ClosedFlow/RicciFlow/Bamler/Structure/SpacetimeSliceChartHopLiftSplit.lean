/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SpacetimeSliceFlowLiftLocalSplit
import RicciFlow.Bamler.Spacetime.SliceTopology

/-! # (d1-loc-hop) over local backward distortion, lift closure and path continuation

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a), l.4802–4804
("bounded distortion of distances"). The node (d1-loc-hop) `SpacetimeSliceChartHopLiftStatement`
(`SpacetimeSliceFlowLiftLocalSplit.lean`) is reduced to three children. Fix a hop: an atlas chart
`φ` with `w(t) = φ(a, t)`, `x = φ(b, t)` and `d_{g'_{φ,t}}(a, b) < δ`. On the chart manifold put
`S = {c : φ(c, t) survives until t(z) and φ(c, t)(t(z)) ∈ B(z, s')}` and
`F(c) = φ(c, t)(t(z))`. Then:

* (H-i) `SpacetimeSliceBackwardLocalLipschitzStatement`: for `|t - t(z)| ≤ τ`, every point of `S`
  has a neighbourhood `U ⊆ S` on which `d_{t(z)}(F c, F c') ≤ κ d_{g'_{φ,t}}(c, c')` (flow box and
  the proved one-chart distortion `IsRicciFlowOn.inner_le_exp_of_curvDerivNorm_le`);
* (H-ii) `SpacetimeSliceLiftClosureStatement` (PROVED, `spacetimeSliceLiftClosure`): the closure
  in `M'_φ` of the points whose lift lies in `B(z, ρ')`, `ρ' < s'`, lies in `S` (compactness of the
  unscathed ball, continuity of survival);
* (H-iii) `RiemannianLocalLipschitzContinuationStatement` (generic): a map, locally
  `κ`-Lipschitz on an open set `S ∋ a` whose sublevel set `{D(F a, F ·) < R}` has its closure in
  `S`, extends along every path of length `< R / κ`: `b ∈ S` and `D(F a, F b) ≤ κ d_g(a, b)`.

The glue `spacetimeSliceChartHopLift_of_children` takes `ρ' = (ρ + s')/2`, `R = (s' - ρ)/2`,
`δ = R / κ` and passes from one chart realisation of `d^{ch}_t(w(t), x)` to the infimum.

Main results:
* `spacetimeSliceLiftClosure` : (H-ii);
* `spacetimeSliceChartHopLift_of_children` : (d1-loc-hop) ⇐ (H-i) + (H-ii) + (H-iii);
* `spacetimeSliceChartHopLift_of_localLipschitz_continuation` : (d1-loc-hop) ⇐ (H-i) + (H-iii);
* `nashRowLimitCurvatureRadiusFloor'_of_sliceLiftHopGrandchildren` :
  B1-iii ⇐ (ii-a) + (H-i) + (H-iii) + (d1-mid) + (B-iii).

Not used: `NashRowStarCoverStatement'`, B / B1 / B1-ii, `Lem_tdrrm` (g), constants of
`Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry RicciFlow.Geometry
open scoped Topology Manifold ContDiff NNReal ENNReal

universe u uE

namespace RicciFlow.Bamler.Structure

/-- **(H-iii) Continuation of a locally Lipschitz map along short paths** (generic). Let `(M, g)`
be a Riemannian manifold, `D` a function on `Y × Y` with the triangle inequality, `F : M → Y`,
`S ⊆ M`, `κ > 0` and `R ∈ ℝ`. Suppose every `p ∈ S` has a neighbourhood `U ⊆ S` with
`D(F c, F c') ≤ κ d_g(c, c')` for `c, c' ∈ U`, and `a ∈ S` is such that the closure of
`{q ∈ S : D(F a, F q) < R}` lies in `S`. Then every `b` with `κ d_g(a, b) < R` lies in `S` and
`D(F a, F b) ≤ κ d_g(a, b)`.

*Why true.* Take a path `γ` from `a` to `b` of length `L` with `κ L < R`, and let `σ*` be the
supremum of the `σ` with `γ([0, σ]) ⊆ S`. For `σ < σ*`, a Lebesgue number of the cover of
`[0, σ]` by the preimages of the neighbourhoods `U` and the triangle inequality along a fine
partition give `D(F a, F γ(σ)) ≤ κ L(γ|[0, σ]) < R` (as in
`edist_le_riemannianEDistOf_of_locally_le`); so `γ(σ*)` lies in the closure of the sublevel set,
hence in `S`, and `S` is open, so `σ* = 1` and `D(F a, F b) ≤ κ L`. Let `L ↓ d_g(a, b)`.
(`κ > 0` makes `d_g(a, b)` finite.)

*Size.* 120–180 lines (the partition argument of `edist_le_riemannianEDistOf_of_locally_le`,
restricted to `[0, σ]`, plus the supremum argument). -/
def RiemannianLocalLipschitzContinuationStatement : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (g : SmoothRiemannianMetric (𝓡 n) M) {Y : Type u}
    (D : Y → Y → ℝ≥0∞), (∀ x y w, D x w ≤ D x y + D y w) →
    ∀ (F : M → Y) (S : Set M) (κ R : ℝ), 0 < κ →
    (∀ p ∈ S, ∃ U ∈ 𝓝 p, U ⊆ S ∧ ∀ c ∈ U, ∀ c' ∈ U,
      D (F c) (F c') ≤ ENNReal.ofReal κ * riemannianEDistOf g c c') →
    ∀ a ∈ S, (∀ p ∈ closure {q | q ∈ S ∧ D (F a) (F q) < ENNReal.ofReal R}, p ∈ S) →
    ∀ b, ENNReal.ofReal κ * riemannianEDistOf g a b < ENNReal.ofReal R →
      b ∈ S ∧ D (F a) (F b) ≤ ENNReal.ofReal κ * riemannianEDistOf g a b

/-- **(H-i) Local backward distortion near the lifted ball.** Let `𝓢` be a Ricci flow spacetime,
`z ∈ 𝓜`, `s' > 0`, `P(z; s')` unscathed with `sup_{P(z; s')} |Rm| ≤ s'⁻²`, and `κ > 1`. There is
`τ > 0` such that for every `t ∈ I` with `|t - t(z)| ≤ τ`, every atlas chart `φ` defined at `t`
and every `c₀ ∈ M'_φ` such that `φ(c₀, t)` survives until `t(z)` with
`φ(c₀, t)(t(z)) ∈ B(z, s')`, some neighbourhood `U` of `c₀` has the same property at each of its
points and `d_{t(z)}(φ(c, t)(t(z)), φ(c', t)(t(z))) ≤ κ d_{g'_{φ,t}}(c, c')` for `c, c' ∈ U`.

*Why true.* Survival until `t(z)` is open (`isOpen_setOf_mem_survivalTimes`), the backward map is
continuous (`continuousOn_survivalPoint_prod`), and `B(z, s')` is open in the slice (a chart
bounds `d_{t(z)}` by the chart distance). Along the worldline of `y₀ = φ(c₀, t)(t(z)) ∈ B(z, s')`
over the times between `t` and `t(z)`, `|· - t(z)| ≤ τ ≤ s'²`, the points lie in `P(z; s')`, so
`|Rm| ≤ s'⁻²`. Flow boxes (`exists_flowBoxRep_chart`) along this segment, glued by the
compatibility isometries, give a Ricci flow `h_r` on a neighbourhood `V` of `c₀` with
`h_t = g'_{φ,t}` and `F = ψ ∘ θ` at time `t(z)` with `θ^* g'_{ψ,t(z)} = h_{t(z)}`.
`IsRicciFlowOn.inner_le_exp_of_curvDerivNorm_le` gives `h_{t(z)} ≤ exp(2 n τ / s'²) h_t ≤ κ² h_t`
for `τ ≤ s'² log κ / n`, `n` the dimension at `z` (chains of chart slices and flow boxes preserve
the dimension, `dim_eq_of_isLocalDiffeomorphAt`). For `U` a small `g'_{φ,t}`-ball around `c₀`,
near-minimising paths between points of `U` stay in `V`, and their `h_{t(z)}`-length bounds the
one-chart distance at `t(z)`.

*Size.* 150–220 lines (flow box metric along the segment 80–120, the distortion step 20–40, the
small-ball step 40–60). -/
def SpacetimeSliceBackwardLocalLipschitzStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜) (z : 𝓜)
    (s' : ℝ), 0 < s' → 𝓢.IsUnscathed z s' (s' ^ 2) (s' ^ 2) →
    𝓢.RmBoundedOn (𝓢.parabolicBall z s') (s' ^ 2)⁻¹ →
    ∀ κ : ℝ, 1 < κ → ∃ τ : ℝ, 0 < τ ∧
      ∀ t ∈ I, |t - 𝓢.time z| ≤ τ → ∀ φ ∈ 𝓢.atlas, ∀ ht : t ∈ φ.times, ∀ c₀ : φ.Carrier,
        𝓢.time z ∈ 𝓢.survivalTimes (φ (c₀, ⟨t, ht⟩)) →
        𝓢.survivalPoint (φ (c₀, ⟨t, ht⟩)) (𝓢.time z) ∈ 𝓢.sliceBall z s' →
        ∃ U ∈ 𝓝 c₀,
          U ⊆ {c | 𝓢.time z ∈ 𝓢.survivalTimes (φ (c, ⟨t, ht⟩)) ∧
            𝓢.survivalPoint (φ (c, ⟨t, ht⟩)) (𝓢.time z) ∈ 𝓢.sliceBall z s'} ∧
          ∀ c ∈ U, ∀ c' ∈ U,
            𝓢.sliceEDist (𝓢.time z) (𝓢.survivalPoint (φ (c, ⟨t, ht⟩)) (𝓢.time z))
                (𝓢.survivalPoint (φ (c', ⟨t, ht⟩)) (𝓢.time z)) ≤
              ENNReal.ofReal κ * riemannianEDistOf (φ.metric t) c c'

/-- **(H-ii) The lifted ball is closed in a chart slice.** Let `𝓢` be a Ricci flow spacetime,
`z ∈ 𝓜`, `s' > 0` with `P(z; s')` unscathed, and `ρ' < s'`. For every `t ∈ I` with
`|t - t(z)| ≤ s'²` and every atlas chart `φ` defined at `t`: if `c ∈ M'_φ` is in the closure of
the set of `c'` such that `φ(c', t)` survives until `t(z)` with `φ(c', t)(t(z)) ∈ B(z, ρ')`, then
`φ(c, t)` survives until `t(z)` and `φ(c, t)(t(z)) ∈ B(z, s')`.

*Why true.* Let `c_i → c` (a filter `𝓝[A] c`) and `y_i = φ(c_i, t)(t(z)) ∈ B(z, ρ')`. The closure
of `B(z, s')` in the slice is compact (unscathed), so `y_i` clusters at some `y*` in the closure
of `B(z, ρ')`; `d_{t(z)}(z, ·)` is upper semicontinuous (a chart around `y*` gives
`d(y_i, y*) → 0`), so `d(z, y*) ≤ ρ' < s'` and `y* ∈ B(z, s')`, which survives until `t`.
`y_i(t) = φ(c_i, t) → φ(c, t)` and `y_i(t) → y*(t)` along the cluster filter
(`continuousOn_survivalPoint_prod`, all `y_i`, `y*` survive until `t`); `𝓜` is Hausdorff, so
`y*(t) = φ(c, t)` and `φ(c, t)(t(z)) = y*` by reversing the worldline.

*Size.* 70–110 lines. -/
def SpacetimeSliceLiftClosureStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜) (z : 𝓜)
    (s' : ℝ), 0 < s' → 𝓢.IsUnscathed z s' (s' ^ 2) (s' ^ 2) →
    ∀ ρ' : ℝ, ρ' < s' → ∀ t ∈ I, |t - 𝓢.time z| ≤ s' ^ 2 → ∀ φ ∈ 𝓢.atlas,
      ∀ ht : t ∈ φ.times, ∀ c : φ.Carrier,
        c ∈ closure {c' | 𝓢.time z ∈ 𝓢.survivalTimes (φ (c', ⟨t, ht⟩)) ∧
          𝓢.survivalPoint (φ (c', ⟨t, ht⟩)) (𝓢.time z) ∈ 𝓢.sliceBall z ρ'} →
        𝓢.time z ∈ 𝓢.survivalTimes (φ (c, ⟨t, ht⟩)) ∧
          𝓢.survivalPoint (φ (c, ⟨t, ht⟩)) (𝓢.time z) ∈ 𝓢.sliceBall z s'

/-- Reversing a worldline: if `x(t') = y`, then `y(𝔱(x)) = x`. -/
private theorem survivesTo_reverse {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
    {𝓢 : RicciFlowSpacetime I 𝓜} {x y : 𝓜} {t' : ℝ} (h : 𝓢.SurvivesTo x t' y) :
    𝓢.SurvivesTo y (𝓢.time x) x := by
  have hy : 𝓢.time y = t' := h.time_eq
  obtain ⟨γ, hγ, hγx, hγy⟩ := h
  exact ⟨γ, by rw [hy, uIcc_comm]; exact hγ, by rw [hy]; exact hγy, hγx⟩

/-- **(H-ii) PROVED.** A point `c` of the closure is a limit, along a non-trivial filter `G` finer
than `𝓝[A] c`, of points `c'` whose lifts `y(c') = φ(c', t)(t(z))` converge to a cluster point
`y*` of the compact closure of `B(z, ρ')` (`IsUnscathed.isCompact_closure_of_lt`), which lies in
`B(z, s')` and survives until `t`. Along `G`, `y(c')(t) = φ(c', t) → φ(c, t)` and
`y(c')(t) → y*(t)` (`continuousOn_survivalPoint`), so `y*(t) = φ(c, t)` (`𝓜` is Hausdorff). -/
theorem spacetimeSliceLiftClosure : SpacetimeSliceLiftClosureStatement.{u} := by
  intro I 𝓜 _ 𝓢 z s' hs' hU ρ' hρ' t ht hts φ hφ hφt c hc
  have : T2Space 𝓜 := 𝓢.t2Space
  set A : Set φ.Carrier := {c' | 𝓢.time z ∈ 𝓢.survivalTimes (φ (c', ⟨t, hφt⟩)) ∧
    𝓢.survivalPoint (φ (c', ⟨t, hφt⟩)) (𝓢.time z) ∈ 𝓢.sliceBall z ρ'} with hA
  set Y : φ.Carrier → 𝓜 := fun c' => 𝓢.survivalPoint (φ (c', ⟨t, hφt⟩)) (𝓢.time z) with hY
  have hwin : t ∈ Icc (𝓢.time z - s' ^ 2) (𝓢.time z + s' ^ 2) ∩ I :=
    ⟨⟨by linarith [(abs_le.1 hts).1], by linarith [(abs_le.1 hts).2]⟩, ht⟩
  obtain ⟨hK, hKs⟩ := hU.isCompact_closure_of_lt hρ'
  have hNe : (𝓝[A] c).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hc
  have hYK : map Y (𝓝[A] c) ≤ 𝓟 (((↑) : 𝓢.slice (𝓢.time z) → 𝓜) ''
      closure (((↑) : 𝓢.slice (𝓢.time z) → 𝓜) ⁻¹' 𝓢.sliceBall z ρ')) := by
    change Tendsto Y (𝓝[A] c) _
    rw [tendsto_principal]
    filter_upwards [self_mem_nhdsWithin] with c' hc'
    exact ⟨⟨Y c', hc'.2.1⟩, subset_closure hc'.2, rfl⟩
  obtain ⟨y, ⟨k, hkK, rfl⟩, hy⟩ := (hK.image continuous_subtype_val).exists_clusterPt hYK
  have hys : (k : 𝓜) ∈ 𝓢.sliceBall z s' := hKs hkK
  have hyt : t ∈ 𝓢.survivalTimes (k : 𝓜) := hU.2 _ hys hwin
  set G := 𝓝[A] c ⊓ comap Y (𝓝 (k : 𝓜)) with hG
  have hGne : G.NeBot := by
    have h1 : (map Y G).NeBot := by
      rw [hG, Filter.push_pull, inf_comm]
      exact hy
    exact h1.of_map
  have hGA : ∀ᶠ c' in G, c' ∈ A := mem_inf_of_left self_mem_nhdsWithin
  set S : Set 𝓜 := {u | 𝓢.time u = 𝓢.time z ∧ t ∈ 𝓢.survivalTimes u} with hS
  have hcont : ContinuousWithinAt (fun u => 𝓢.survivalPoint u t) S (k : 𝓜) :=
    RicciFlowSpacetime.continuousOn_survivalPoint (𝓢 := 𝓢) (fun u hu => hu.1) (fun u hu => hu.2)
      _ ⟨k.2, hyt⟩
  have hYS : Tendsto Y G (𝓝[S] (k : 𝓜)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_comap.mono_left inf_le_right, ?_⟩
    filter_upwards [hGA] with c' hc'
    exact ⟨hc'.2.1, hU.2 _ (𝓢.sliceBall_mono z hρ'.le hc'.2) hwin⟩
  have h1 : Tendsto (fun c' => 𝓢.survivalPoint (Y c') t) G
      (𝓝 (𝓢.survivalPoint (k : 𝓜) t)) :=
    hcont.tendsto.comp hYS
  have h2 : Tendsto (fun c' => φ (c', ⟨t, hφt⟩)) G (𝓝 (φ (c, ⟨t, hφt⟩))) := by
    have hφc : Continuous fun c' : φ.Carrier => φ (c', ⟨t, hφt⟩) :=
      φ.continuous.comp (continuous_id.prodMk continuous_const)
    exact (hφc.tendsto c).mono_left (inf_le_left.trans nhdsWithin_le_nhds)
  have h3 : (fun c' => 𝓢.survivalPoint (Y c') t) =ᶠ[G] fun c' => φ (c', ⟨t, hφt⟩) := by
    filter_upwards [hGA] with c' hc'
    have h := survivesTo_reverse (𝓢.survivesTo_survivalPoint hc'.1)
    rw [𝓢.time_chart_apply] at h
    exact h.survivalPoint_eq
  have heq : 𝓢.survivalPoint (k : 𝓜) t = φ (c, ⟨t, hφt⟩) :=
    tendsto_nhds_unique (h1.congr' h3) h2
  have hk' : 𝓢.SurvivesTo (φ (c, ⟨t, hφt⟩)) (𝓢.time z) k := by
    have h := survivesTo_reverse (heq ▸ 𝓢.survivesTo_survivalPoint hyt)
    rwa [𝓢.mem_slice.1 k.2] at h
  exact ⟨hk'.mem_survivalTimes, hk'.survivalPoint_eq ▸ hys⟩

/-- **(d1-loc-hop) ⇐ (H-i) + (H-ii) + (H-iii).** With `τ` from (H-i) (and `τ ≤ s'²`),
`ρ' = (ρ + s')/2`, `R = (s' - ρ)/2` and `δ = R / κ`: for one chart realisation
`w(t) = φ(a, t)`, `x = φ(b, t)`, `d_{g'_{φ,t}}(a, b) < δ`, (H-iii) applied to
`S = {c : φ(c, t)(t(z)) ∈ B(z, s')}`, `F(c) = φ(c, t)(t(z))` and `D = d_{t(z)}` (local Lipschitz
from (H-i); `F a = w`; the sublevel set `{d(w, F ·) < R}` lifts into `B(z, ρ')`, so (H-ii)) gives
`x(t(z))` and `d_{t(z)}(w, x(t(z))) ≤ κ d_{g'_{φ,t}}(a, b)`; the infimum over realisations gives the
bound with `d^{ch}_t(w(t), x)`. -/
theorem spacetimeSliceChartHopLift_of_children
    (hG : RiemannianLocalLipschitzContinuationStatement.{u})
    (hloc : SpacetimeSliceBackwardLocalLipschitzStatement.{u})
    (hcl : SpacetimeSliceLiftClosureStatement.{u}) :
    SpacetimeSliceChartHopLiftStatement.{u} := by
  intro I 𝓜 _ 𝓢 z s' hs' hU hRm ρ hρ κ hκ
  obtain ⟨τ₀, hτ₀, hL⟩ := hloc 𝓢 z s' hs' hU hRm κ hκ
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  refine ⟨min τ₀ (s' ^ 2), lt_min hτ₀ (by positivity), (s' - ρ) / 2 / κ,
    div_pos (by linarith) hκ0, fun t ht htz w hw x hx => ?_⟩
  have htτ : |t - 𝓢.time z| ≤ τ₀ := htz.trans (min_le_left _ _)
  have hts : |t - 𝓢.time z| ≤ s' ^ 2 := htz.trans (min_le_right _ _)
  have hρ0 : 0 < ρ := ENNReal.ofReal_pos.1 (zero_le.trans_lt hw.2)
  have hR0 : 0 < (s' - ρ) / 2 := by linarith
  have hws : w ∈ 𝓢.sliceBall z s' := 𝓢.sliceBall_mono z hρ.le hw
  have hwt : t ∈ 𝓢.survivalTimes w :=
    hU.2 w hws ⟨⟨by linarith [(abs_le.1 hts).1], by linarith [(abs_le.1 hts).2]⟩, ht⟩
  have hwback : 𝓢.SurvivesTo (𝓢.survivalPoint w t) (𝓢.time z) w := by
    have h := survivesTo_reverse (𝓢.survivesTo_survivalPoint hwt)
    rwa [hw.1] at h
  -- one chart realisation of the hop
  have one : ∀ φ ∈ 𝓢.atlas, ∀ (a b : φ.Carrier) (hφt : t ∈ φ.times),
      φ (a, ⟨t, hφt⟩) = 𝓢.survivalPoint w t → φ (b, ⟨t, hφt⟩) = x →
      riemannianEDistOf (φ.metric t) a b < ENNReal.ofReal ((s' - ρ) / 2 / κ) →
      𝓢.time z ∈ 𝓢.survivalTimes x ∧ 𝓢.sliceEDist (𝓢.time z) w (𝓢.survivalPoint x (𝓢.time z)) ≤
        ENNReal.ofReal κ * riemannianEDistOf (φ.metric t) a b := by
    intro φ hφ a b hφt ha hb hab
    set S : Set φ.Carrier := {c | 𝓢.time z ∈ 𝓢.survivalTimes (φ (c, ⟨t, hφt⟩)) ∧
      𝓢.survivalPoint (φ (c, ⟨t, hφt⟩)) (𝓢.time z) ∈ 𝓢.sliceBall z s'}
    set F : φ.Carrier → 𝓜 := fun c => 𝓢.survivalPoint (φ (c, ⟨t, hφt⟩)) (𝓢.time z) with hF
    have hFa : F a = w := by
      simp only [hF, ha]
      exact hwback.survivalPoint_eq
    have haS : a ∈ S := by
      refine ⟨?_, ?_⟩
      · rw [ha]; exact hwback.mem_survivalTimes
      · rw [ha, hwback.survivalPoint_eq]; exact hws
    have hsub : {q | q ∈ S ∧ 𝓢.sliceEDist (𝓢.time z) (F a) (F q) < ENNReal.ofReal ((s' - ρ) / 2)}
        ⊆ {c | 𝓢.time z ∈ 𝓢.survivalTimes (φ (c, ⟨t, hφt⟩)) ∧
          𝓢.survivalPoint (φ (c, ⟨t, hφt⟩)) (𝓢.time z) ∈ 𝓢.sliceBall z ((ρ + s') / 2)} := by
      rintro q ⟨hqS, hq⟩
      refine ⟨hqS.1, 𝓢.time_survivalPoint hqS.1, ?_⟩
      rw [hFa] at hq
      calc 𝓢.sliceEDist (𝓢.time z) z (F q)
          ≤ 𝓢.sliceEDist (𝓢.time z) z w + 𝓢.sliceEDist (𝓢.time z) w (F q) :=
            𝓢.sliceEDist_triangle _ _ _ _
        _ < ENNReal.ofReal ρ + ENNReal.ofReal ((s' - ρ) / 2) := ENNReal.add_lt_add hw.2 hq
        _ = ENNReal.ofReal ((ρ + s') / 2) := by
            rw [← ENNReal.ofReal_add hρ0.le hR0.le]
            congr 1
            ring
    have hbR : ENNReal.ofReal κ * riemannianEDistOf (φ.metric t) a b <
        ENNReal.ofReal ((s' - ρ) / 2) := by
      have h1 : ENNReal.ofReal κ * ENNReal.ofReal ((s' - ρ) / 2 / κ) =
          ENNReal.ofReal ((s' - ρ) / 2) := by
        rw [← ENNReal.ofReal_mul hκ0.le]
        congr 1
        field_simp
      rw [← h1]
      exact ENNReal.mul_lt_mul_right (by simpa using hκ0) ENNReal.ofReal_ne_top hab
    obtain ⟨hbS, hbd⟩ := hG (φ.metric t) (𝓢.sliceEDist (𝓢.time z)) (𝓢.sliceEDist_triangle _)
      F S κ ((s' - ρ) / 2) hκ0 (fun p hp => hL t ht htτ φ hφ hφt p hp.1 hp.2) a haS
      (fun p hp => hcl 𝓢 z s' hs' hU ((ρ + s') / 2) (by linarith) t ht hts φ hφ hφt p
        (closure_mono hsub hp)) b hbR
    rw [hFa] at hbd
    have hFb : F b = 𝓢.survivalPoint x (𝓢.time z) := by simp only [hF, hb]
    refine ⟨?_, hFb ▸ hbd⟩
    have h := hbS.1
    rwa [hb] at h
  -- the lift `v = x(t(z))`
  obtain ⟨φ₀, hφ₀, a₀, b₀, ⟨s₀, hs₀⟩, hs₀t, ha₀, hb₀, hd₀⟩ :=
    RicciFlowSpacetime.chartSliceEDist_lt_iff.1 hx
  cases hs₀t
  obtain ⟨hxT, -⟩ := one φ₀ hφ₀ a₀ b₀ hs₀ ha₀ hb₀ hd₀
  have htx : 𝓢.time x = s₀ := by rw [← hb₀]; exact 𝓢.time_chart_apply φ₀ _
  have hvx : 𝓢.SurvivesTo (𝓢.survivalPoint x (𝓢.time z)) s₀ x := by
    have h := survivesTo_reverse (𝓢.survivesTo_survivalPoint hxT)
    rwa [htx] at h
  refine ⟨𝓢.survivalPoint x (𝓢.time z), 𝓢.time_survivalPoint hxT, hvx.mem_survivalTimes,
    hvx.survivalPoint_eq, ?_⟩
  -- pass to the infimum over chart realisations
  by_contra hlt
  rw [not_le] at hlt
  have hκne : ENNReal.ofReal κ ≠ 0 := (ENNReal.ofReal_pos.2 hκ0).ne'
  have he : 𝓢.chartSliceEDist s₀ (𝓢.survivalPoint w s₀) x <
      𝓢.sliceEDist (𝓢.time z) w (𝓢.survivalPoint x (𝓢.time z)) / ENNReal.ofReal κ := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hκne) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hlt
  obtain ⟨c, hec, hcd⟩ := exists_between he
  obtain ⟨φ, hφ, a, b, ⟨s, hs⟩, hst, ha, hb, hd⟩ :=
    RicciFlowSpacetime.chartSliceEDist_lt_iff.1 (lt_min hec hx)
  cases hst
  obtain ⟨-, hbd⟩ := one φ hφ a b hs ha hb (hd.trans_le (min_le_right _ _))
  have hcd' : ENNReal.ofReal κ * c <
      𝓢.sliceEDist (𝓢.time z) w (𝓢.survivalPoint x (𝓢.time z)) := by
    rw [mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl hκne) (Or.inl ENNReal.ofReal_ne_top)).1 hcd
  have hbc : ENNReal.ofReal κ * riemannianEDistOf (φ.metric s) a b ≤ ENNReal.ofReal κ * c := by
    gcongr
    exact hd.le.trans (min_le_left _ _)
  exact lt_irrefl _ <| (hbd.trans hbc).trans_lt hcd'

/-- **(d1-loc-hop) ⇐ (H-i) + (H-iii)**, with (H-ii) proved. -/
theorem spacetimeSliceChartHopLift_of_localLipschitz_continuation
    (hG : RiemannianLocalLipschitzContinuationStatement.{u})
    (hloc : SpacetimeSliceBackwardLocalLipschitzStatement.{u}) :
    SpacetimeSliceChartHopLiftStatement.{u} :=
  spacetimeSliceChartHopLift_of_children hG hloc spacetimeSliceLiftClosure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (ii-a), (H-i), (H-iii), (d1-mid), (B-iii)** ((H-ii) proved). -/
theorem nashRowLimitCurvatureRadiusFloor'_of_sliceLiftHopGrandchildren
    (hA : RegularStarBoxSliceLiftNearStatement.{u})
    (hG : RiemannianLocalLipschitzContinuationStatement.{u})
    (hloc : SpacetimeSliceBackwardLocalLipschitzStatement.{u})
    (hmid : SliceEDistApproxMidpointStatement.{u})
    (hBiii : RegularStarBoxChainStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_sliceLiftHopSplit_children hA
    (spacetimeSliceChartHopLift_of_localLipschitz_continuation hG hloc) hmid hBiii

end RicciFlow.Bamler.Structure
