/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSplitPointwiseProof

/-! # Child 7a-1a(ii), the dense extension, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7127–7129 (`Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`); Bamler II,
arXiv:2008.09298v2, Theorem 9.31 (smooth convergence on the regular part, (c) the
convergence of points). Units and pointing as in `CentredLimitFiberSurvivalChildren.lean`: the
centre `(pᵢ, zᵢ)` sits at shifted time `-1/2`, and row points at shifted time `-1/2` are read at
row time `zᵢ`.

`centredLimitSplitDenseExtend_of_children` proves the frozen
`CentredLimitSplitDenseExtendStatement` (`CentredLimitSplitPointwiseProof.lean`) over two
named open children, at the binders of the parent (without the dense family), along `κ ∘ σ`, at
a regular chart point `x = c(q', -1/2)` (dimension `4`, `-1/2` interior):

* (i-a) `CentredLimitSplitGradBoundStatement` (**open**), the local gradient bound: near `x`,
  the normalized coordinates are `Λ`-Lipschitz at row time `zᵢ` on time-`zᵢ` balls of radius `ρ`
  about row points converging to points near `x`;
* (i-b) `CentredLimitSplitRowDistanceStatement` (**open**), the distance comparison: row
  sequences converging to points of a small neighbourhood of `x` are eventually `ε`-close at
  row time `zᵢ`.

Proved here, with no further input:

* `centredLimitSplitEquicont_of_children`: (i-a) and (i-b) give the local equicontinuity
  `CentredLimitSplitEquicontStatement` (take `ε' = min ρ (ε / (|Λ| + 1))`);
* `exists_tendsto_of_dense_equicont`, the Cauchy argument, in a generic form: if `x` is in the
  closure of points `xₖ` reached by sequences `rₖ` whose values converge, and values along
  sequences converging to two points of a small neighbourhood of `x` are eventually close, then
  values along all sequences converging to `x` converge, to one limit. The limits `v_{k_m}` along
  `xₖₘ` in nested neighbourhoods `U₀ ∩ ⋯ ∩ U_m` form a Cauchy sequence.

The assembly applies the Cauchy argument to each coordinate `a`, with `rₖ ∘ σ` along `κ ∘ σ`
(`CentredLimitPointsConverge.comp`).

No child takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, a Nash
transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity,
`prop161_frontier`, `cor162_canonical_frontier`, an all-`φ`/all-`Δ` hypothesis,
`CentredPastRadiusFloor`, `WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay`. Both open
children derive pointwise bounds from a convergence and carry the row binder `h`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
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

/-! ## The Cauchy argument, generic -/

/-- **The Cauchy argument.** Let `x` lie in the closure of points `xₖ`, each the limit (`conv`)
of a sequence `rₖ` along which the values `f rₖ` converge. If for every `ε > 0` there is a
neighbourhood `U` of `x` such that values along sequences converging to two points of `U` are
eventually `ε`-close, then the values along every sequence converging to `x` converge to one
common limit. -/
theorem exists_tendsto_of_dense_equicont {T S : Type*} [TopologicalSpace T]
    (conv : S → T → Prop) (f : S → ℕ → ℝ) {x : T} {xk : ℕ → T} (rk : ℕ → S)
    (hx : x ∈ closure (range xk)) (hrk : ∀ k, conv (rk k) (xk k))
    (hv : ∀ k, ∃ v : ℝ, Tendsto (f (rk k)) atTop (𝓝 v))
    (heq : ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 x, ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ s₁ s₂, conv s₁ x₁ →
      conv s₂ x₂ → ∀ᶠ n in atTop, |f s₁ n - f s₂ n| ≤ ε) :
    ∃ v : ℝ, ∀ s, conv s x → Tendsto (f s) atTop (𝓝 v) := by
  choose vk hvk using hv
  let ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hεpos : ∀ m, 0 < ε m := fun m => by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose U hU heqU using fun m => heq (ε m) (hεpos m)
  let V : ℕ → Set T := fun m => ⋂ j ∈ Finset.range (m + 1), U j
  have hV : ∀ m, V m ∈ 𝓝 x := fun m => (biInter_finset_mem _).2 fun j _ => hU j
  have hVU : ∀ {m l : ℕ}, m ≤ l → V l ⊆ U m := fun hml _ hy =>
    mem_iInter₂.1 hy _ (Finset.mem_range.2 (Nat.lt_succ_of_le hml))
  have hk : ∀ m, ∃ k, xk k ∈ V m := fun m => by
    obtain ⟨_, hyV, k, rfl⟩ := mem_closure_iff_nhds.1 hx (V m) (hV m)
    exact ⟨k, hyV⟩
  choose k hk using hk
  let wv : ℕ → ℝ := fun m => vk (k m)
  have hpair : ∀ m l, m ≤ l → |wv m - wv l| ≤ ε m := by
    intro m l hml
    have hev := heqU m (xk (k m)) (hVU le_rfl (hk m)) (xk (k l)) (hVU hml (hk l)) (rk (k m))
      (rk (k l)) (hrk _) (hrk _)
    exact le_of_tendsto ((hvk (k m)).sub (hvk (k l))).abs hev
  have hcs : CauchySeq wv := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * ε N) (fun n l N hn hl => ?_) ?_
    · rw [Real.dist_eq]
      have h1 := hpair N n hn
      have h2 := hpair N l hl
      have h3 := abs_sub_le (wv n) (wv N) (wv l)
      rw [abs_sub_comm (wv n) (wv N)] at h3
      linarith
    · have := hε0.const_mul 2
      rwa [mul_zero] at this
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcs
  have hwv : ∀ m, |wv m - v| ≤ ε m := fun m =>
    le_of_tendsto (tendsto_const_nhds.sub hv).abs
      (eventually_atTop.2 ⟨m, fun l hl => hpair m l hl⟩)
  refine ⟨v, fun s hs => Metric.tendsto_nhds.2 fun η hη => ?_⟩
  obtain ⟨m, hm⟩ := ((tendsto_order.1 hε0).2 (η / 3) (by positivity)).exists
  have hev := heqU m x (mem_of_mem_nhds (hU m)) (xk (k m)) (hVU le_rfl (hk m)) s (rk (k m))
    hs (hrk _)
  filter_upwards [hev, Metric.tendsto_nhds.1 (hvk (k m)) (η / 3) (by positivity)] with n h1 h2
  rw [Real.dist_eq] at h2 ⊢
  have h3 := abs_sub_le (f s n) (f (rk (k m)) n) v
  have h4 := abs_sub_le (f (rk (k m)) n) (wv m) v
  have h5 := hwv m
  linarith

/-! ## The children -/

variable (E) in
/-- **Child (i-a), open: the local gradient bound at a regular limit point** (Bamler III lines
7127–7129, `Lem_splitting_map_HE_control_beyond`; Bamler II Theorem 9.31). With the binders of
`CentredLimitSplitDenseExtendStatement` (without the dense family) and a regular chart point
`x = c(q', -1/2)` (dimension `4`, `-1/2` interior), there are a neighbourhood `U` of `x` and
`Λ`, `ρ > 0` such that for every row sequence `xs` converging within `C` along `κ ∘ σ` to a
point of `U`, eventually every row point `y'` with `d_{zᵢ}(xs n, y') ≤ ρ` has
`|Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))_a(y') - Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))_a(xs n)| ≤ Λ d_{zᵢ}(xs n, y')`.

*Why true (route).* `x` is regular, so (Theorem 9.31) the rows converge smoothly on a compact
space-time neighbourhood `K` of `x`: there is a uniform curvature-radius floor `r₀` on the
images of `K`, and row points converging to points of a smaller `U` eventually have their
time-`zᵢ` balls of radius `2ρ` (`ρ ≪ r₀`) inside the images of `K`. The normalized coordinates
are bounded there by `C(1 + d_{P*})` (`Lem_splitting_map_HE_control_beyond`, as in
`centredLimitSplitReachBound_of_transfer`, with `hconv` bounding the `P*`-distance to the
pole) and solve the heat equation, so interior parabolic estimates give `|∇ ·| ≤ Λ` on those
balls; a curve of length `< d + η ≤ 2ρ` from `xs n` to `y'` stays in the `2ρ`-ball, and
integrating along it gives the Lipschitz bound. The proved chart-family jet bounds
(`CentredChartFamilyJetBoundStatement`, order `1`) are the chart form of the gradient bound.
Size: 250–400. Next split: (α) the uniform `C¹` bound on the images of a compact neighbourhood
(jet bound at order `1` and the almost-isometry of the glued maps); (β) the capture of the
`ρ`-balls about `xs n` in those images (Theorem 9.31(c),
`centredLimitPointsConverge_chart_capture`).

*Refute verdict.* Not vacuous: static flat `ℝ⁴` rows, identity correspondence, linear `y`:
`Λ = ‖B‖`, any `ρ`. Fails at a singular point (no uniform gradient), which is why `x` is a
regular chart point. Rows are read at time `zᵢ` only; `U`, `Λ`, `ρ` do not depend on `n` or
the sequence; only eventual statements are made, so junk rows do not matter. -/
def CentredLimitSplitGradBoundStatement : Prop :=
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
    ∀ σ : ℕ → ℕ, StrictMono σ →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 → ∀ q' : c.Carrier,
    ∃ U ∈ 𝓝 (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)), ∃ Λ ρ : ℝ, 0 < ρ ∧
      ∀ x₁ ∈ U, ∀ xs : ∀ n, (X (φ (κ (σ n)))).data.M,
        CentredLimitPointsConverge C (κ ∘ σ) (fun _ => -1 / 2) xs x₁ →
        ∀ᶠ n in atTop, ∀ (y' : (X (φ (κ (σ n)))).data.M) (a : Fin 2),
          riemannianEDistOf ((X (φ (κ (σ n)))).data.S.base.metric (z (φ (κ (σ n)))).time)
            (xs n) y' ≤ ENNReal.ofReal ρ →
          |centredSplitCoord (B (φ (κ (σ n)))) (y (φ (κ (σ n)))) (z (φ (κ (σ n)))).time
              (p (φ (κ (σ n)))) a y' -
            centredSplitCoord (B (φ (κ (σ n)))) (y (φ (κ (σ n)))) (z (φ (κ (σ n)))).time
              (p (φ (κ (σ n)))) a (xs n)| ≤
            Λ * (riemannianEDistOf ((X (φ (κ (σ n)))).data.S.base.metric
              (z (φ (κ (σ n)))).time) (xs n) y').toReal

variable (E) in
/-- **Child (i-b), open: row distances at nearby regular limit points** (Bamler III line 7129,
`Lem_conv_P_star`; Bamler II Theorem 9.31(c)). With the binders of
`CentredLimitSplitGradBoundStatement`, for every `ε > 0` there is a neighbourhood `U` of the
regular chart point `x = c(q', -1/2)` such that any two row sequences converging within `C`
along `κ ∘ σ` to points `x₁, x₂ ∈ U` are eventually `ε`-close at row time `zᵢ`.

*Why true (route).* Let `ψᵢ` be the glued maps of Theorem 9.31 near `x`. By 9.31(c), a row
sequence converging to a regular point `x₁` has `d_{zᵢ}(xs n, ψᵢ x₁) → 0` (the proved capture
`centredLimitPointsConverge_chart_capture`; `centredLimitPointsConverge_kernel_le` for the
kernel form). The maps `ψᵢ` are locally uniformly continuous into the rows
(`CentredRowMapLocalDistanceStatement`, proved as `centredRowMapLocalDistance`): for `U` small,
eventually `d_{zᵢ}(ψᵢ x₁, ψᵢ x₂) ≤ ε/3` for `x₁, x₂ ∈ U` (compare both with `ψᵢ x`). The triangle
inequality gives `ε`. Size: 200–350 (constructing the glued maps along `κ ∘ σ` and reading
the capture at time `-1/2`). Next split: (α) the capture along `κ ∘ σ`; (β) the local
distance of the glued maps, reused.

*Refute verdict.* Not vacuous: static flat `ℝ⁴` rows with identity correspondence:
`d = |x₁ - x₂| + o(1)`. Fails at singular points (two sequences converging to one singular
point need not be close), hence the regular chart point. Only eventual statements are made;
`U` depends on `ε` and `x` only. -/
def CentredLimitSplitRowDistanceStatement : Prop :=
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
    ∀ σ : ℕ → ℕ, StrictMono σ →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 → ∀ q' : c.Carrier,
    ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)),
      ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ xs₁ xs₂ : ∀ n, (X (φ (κ (σ n)))).data.M,
        CentredLimitPointsConverge C (κ ∘ σ) (fun _ => -1 / 2) xs₁ x₁ →
        CentredLimitPointsConverge C (κ ∘ σ) (fun _ => -1 / 2) xs₂ x₂ →
        ∀ᶠ n in atTop, riemannianEDistOf ((X (φ (κ (σ n)))).data.S.base.metric
          (z (φ (κ (σ n)))).time) (xs₁ n) (xs₂ n) ≤ ENNReal.ofReal ε

variable (E) in
/-- **Local equicontinuity at a regular limit point** (proved below from (i-a) and (i-b)). With
the binders of `CentredLimitSplitGradBoundStatement`, for every coordinate `a` and `ε > 0`
there is a neighbourhood `U` of `x = c(q', -1/2)` such that the normalized coordinates along
any two row sequences converging within `C` along `κ ∘ σ` to points of `U` are eventually
`ε`-close. -/
def CentredLimitSplitEquicontStatement : Prop :=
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
    ∀ σ : ℕ → ℕ, StrictMono σ →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 → ∀ q' : c.Carrier,
    ∀ (a : Fin 2) (ε : ℝ), 0 < ε → ∃ U ∈ 𝓝 (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)),
      ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ xs₁ xs₂ : ∀ n, (X (φ (κ (σ n)))).data.M,
        CentredLimitPointsConverge C (κ ∘ σ) (fun _ => -1 / 2) xs₁ x₁ →
        CentredLimitPointsConverge C (κ ∘ σ) (fun _ => -1 / 2) xs₂ x₂ →
        ∀ᶠ n in atTop,
          |centredSplitCoord (B (φ (κ (σ n)))) (y (φ (κ (σ n)))) (z (φ (κ (σ n)))).time
              (p (φ (κ (σ n)))) a (xs₁ n) -
            centredSplitCoord (B (φ (κ (σ n)))) (y (φ (κ (σ n)))) (z (φ (κ (σ n)))).time
              (p (φ (κ (σ n)))) a (xs₂ n)| ≤ ε

/-! ## Assembly -/

/-- **Local equicontinuity from the gradient bound and the distance comparison.** With
`ε' = min ρ (ε / (|Λ| + 1))`: eventually `d_{zᵢ}(xs₁ n, xs₂ n) ≤ ε' ≤ ρ`, so the coordinates
differ by at most `Λ ε' ≤ ε`. -/
theorem centredLimitSplitEquicont_of_children
    (hG : CentredLimitSplitGradBoundStatement.{u} E)
    (hD : CentredLimitSplitRowDistanceStatement.{u} E) :
    CentredLimitSplitEquicontStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    σ hσ c hc hint hcd q' a ε hε
  obtain ⟨U₁, hU₁, Λ, ρ, hρ, hgrad⟩ := hG hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ
    hκ c₀ q₀ hq₀ hc₀d hc₀t hconv σ hσ c hc hint hcd q'
  have hε'pos : 0 < min ρ (ε / (|Λ| + 1)) := lt_min hρ (by positivity)
  obtain ⟨U₂, hU₂, hdist⟩ := hD hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀
    hq₀ hc₀d hc₀t hconv σ hσ c hc hint hcd q' _ hε'pos
  refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, fun x₁ hx₁ x₂ hx₂ xs₁ xs₂ h₁ h₂ => ?_⟩
  filter_upwards [hgrad x₁ hx₁.1 xs₁ h₁, hdist x₁ hx₁.2 x₂ hx₂.2 xs₁ xs₂ h₁ h₂] with n hg hd
  have hb := hg (xs₂ n) a (hd.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  have hdr := ENNReal.toReal_le_of_le_ofReal hε'pos.le hd
  have hd0 : 0 ≤ (riemannianEDistOf ((X (φ (κ (σ n)))).data.S.base.metric
      (z (φ (κ (σ n)))).time) (xs₁ n) (xs₂ n)).toReal := ENNReal.toReal_nonneg
  have h3 : min ρ (ε / (|Λ| + 1)) ≤ ε / (|Λ| + 1) := min_le_right _ _
  have h4 : |Λ| * (ε / (|Λ| + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg Λ]
  rw [abs_sub_comm]
  refine hb.trans ((mul_le_mul_of_nonneg_right (le_abs_self Λ) hd0).trans
    ((mul_le_mul_of_nonneg_left (hdr.trans h3) (abs_nonneg Λ)).trans h4))

/-- **`CentredLimitSplitDenseExtendStatement` over (i-a) and (i-b).** For each coordinate `a`,
the Cauchy argument `exists_tendsto_of_dense_equicont` runs on the sequences `rₖ ∘ σ` along
`κ ∘ σ` (`CentredLimitPointsConverge.comp`), the density hypothesis and the local
equicontinuity `centredLimitSplitEquicont_of_children`; the limits assemble to the tied
value. -/
theorem centredLimitSplitDenseExtend_of_children
    (hG : CentredLimitSplitGradBoundStatement.{u} E)
    (hD : CentredLimitSplitRowDistanceStatement.{u} E) :
    CentredLimitSplitDenseExtendStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    xk r hr hden σ hσ hv c hc hint hcd q'
  have hE := centredLimitSplitEquicont_of_children hG hD hdim A X e y w T₀ L z p B δ D h Y hent
    φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv σ hσ c hc hint hcd q'
  have key : ∀ a : Fin 2, ∃ v : ℝ, ∀ xs : ∀ n, (X (φ (κ (σ n)))).data.M,
      CentredLimitPointsConverge C (κ ∘ σ) (fun _ => -1 / 2) xs
        (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)) →
      Tendsto (fun n => centredSplitCoord (B (φ (κ (σ n)))) (y (φ (κ (σ n))))
        (z (φ (κ (σ n)))).time (p (φ (κ (σ n)))) a (xs n)) atTop (𝓝 v) := fun a =>
    exists_tendsto_of_dense_equicont
      (fun (s : ∀ n, (X (φ (κ (σ n)))).data.M) x =>
        CentredLimitPointsConverge C (κ ∘ σ) (fun _ => -1 / 2) s x)
      (fun s n => centredSplitCoord (B (φ (κ (σ n)))) (y (φ (κ (σ n))))
        (z (φ (κ (σ n)))).time (p (φ (κ (σ n)))) a (s n))
      (fun k n => r k (σ n)) (hden c hc hint hcd q') (fun k => (hr k).comp hσ)
      (fun k => hv k a) (hE a)
  choose v hv' using key
  refine ⟨v, ?_⟩
  intro xs hxs a
  exact hv' a xs hxs

end RicciFlow.Bamler.Structure
