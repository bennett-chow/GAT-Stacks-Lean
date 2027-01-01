/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.IsolatedOrbifoldAlmostFlatSplit
import DifferentialGeometry.Topology.InvarianceOfDomainManifold

/-! # Child (Fo-2) of (F-1o): the quotient distance formula, over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.46 (l.1144–1146), chart form
`IsIsolatedOrbifold4`.

`OrbifoldChartQuotientDistStatement` (`IsolatedOrbifoldAlmostFlatSplit.lean`, frozen) says
`d(π a, π b) = min_{γ ∈ Γ} d_h(a, γ b)` near `0`. It is closed here over three children:

* (Q-1) `OrbifoldChartLipschitzStatement`: `d(π x, π y) ≤ d_h(x, y)` near `0` (gives `≤`);
* (Q-2a) `OrbifoldChartOpenStatement`: `π` is open at every `x ≠ 0` near `0` (invariance of
  domain); PROVED here (`orbifoldChartOpen`);
* (Q-2b) `OrbifoldChartLiftStatement`: given (Q-2a), some `γ` has `d_h(a, γ b) ≤ d(π a, π b)`
  near `0` (gives `≥`; lifting of `g_X`-curves).

*What the chart gives and what it does not.* `IsOrbifoldChart4` gives continuity on `B(0, r)`,
openness of `π(B(0, r))`, fibres the `Γ`-orbits and a local isometry from `d_h` away from `0`. It
does **not** say that `π` is open at points `x ≠ 0` (a distance-preserving map need not be open:
`ℝ³ ⊂ ℝ⁴`). Openness needs the dimension: for small `x ≠ 0`, `π x ≠ p` is regular
(isolatedness), `ι⁻¹ ∘ π` is a continuous injection between 4-manifolds near `x`, hence open
(`DifferentialGeometry.Topology.isOpen_image_of_continuousOn_injOn`). This is (Q-2a).

*Length structure.* `X` is a length space (`SingularSpaceStructure.isLengthSpace`), and clause 3
(`SingularSpaceStructure.edist_eq`) gives `d|_{ℛ_X} = d_{g_X}`, so for `a, b ≠ 0` a near-minimal
curve from `π a` to `π b` may be taken inside `ℛ_X`: it avoids `p` automatically, and no
"push off the singular point" child is needed. Endpoints `0` follow by continuity in (Q-2b).

*Model.* `ℝ⁴/Γ` with `h` Euclidean: all children hold with `r₂ = r₃ = r₄ = r`.

So (Fo-2) rests on (Q-1) and (Q-2b) only (`orbifoldChartQuotientDist_of_lip_lift`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric DifferentialGeometry
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- `ℝ⁴` with its Euclidean structure. -/
local notation "𝔼⁴" => EuclideanSpace ℝ (Fin 4)

/-! ## Children -/

/-- **Child (Q-1): the chart is 1-Lipschitz from `d_h` near `0`.** For an orbifold chart
`(Γ, h, r, π)` at `p` there is `r₂ > 0` with `d(π x, π y) ≤ d_h(x, y)` on `B(0, r₂)`.
*Why true:* `h` is comparable to the Euclidean metric on `B̄(0, r / 2)`, so for `r₂` small an
`h`-path from `x` to `y` of length `≤ d_h(x, y) + δ` stays in `B(0, r / 2)`. On a subarc avoiding
`0`, cover it by finitely many isometry neighbourhoods (Lebesgue number):
`d(π σ(s), π σ(t)) ≤ Σ d_h(σ(tᵢ), σ(tᵢ₊₁)) ≤ L_h(σ|[s, t])`. If `σ` meets `0`, split at the first
and last hitting times and use continuity of `π` at `0` (`π 0 = p`).
*Model:* `ℝ⁴/Γ`: `min_γ |x - γ y| ≤ |x - y|`.
*Size:* 120–180 lines (Euclidean comparison of `d_h`, Lebesgue number, subpath length). -/
def OrbifoldChartLipschitzStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] (p : X) (Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴))
    (h : SmoothRiemannianMetric (𝓡 4) 𝔼⁴) (r : ℝ) (π : 𝔼⁴ → X),
    IsOrbifoldChart4 p Γ h r π → ∃ r₂ : ℝ, 0 < r₂ ∧
      ∀ x ∈ ball (0 : 𝔼⁴) r₂, ∀ y ∈ ball (0 : 𝔼⁴) r₂,
        dist (π x) (π y) ≤ (riemannianEDistOf h x y).toReal

/-- **Child (Q-2a): the chart is open at regular points near `0`.** For an orbifold chart
`(Γ, h, r, π)` at a singular point `p` of an isolated 4-orbifold singular space there is `r₄ > 0`
such that `π` maps every neighbourhood of every `x ∈ B(0, r₄) ∖ {0}` to a neighbourhood of `π x`.
*Why true:* by continuity at `0` and isolatedness, `π(B(0, r₄)) ⊆ B(p, ρ)` with `p` the only
singular point of `B(p, ρ)`; `x ≠ 0` gives `π x ≠ p` (fibres are orbits), so `π x ∈ range ι`,
which is open (`isOpenEmbedding`). On a small open `U' ∋ x` inside the isometry neighbourhood,
`π(U') ⊆ range ι` and `ι⁻¹ ∘ π` is continuous and injective (`d_h(b, c) > 0` for `b ≠ c`), a map
between `ℝ⁴`-manifolds; invariance of domain
(`DifferentialGeometry.Topology.isOpen_image_of_continuousOn_injOn`) makes its image open, so
`π(U') = ι(ι⁻¹ π(U'))` is open.
*Model:* `ℝ⁴ → ℝ⁴/Γ` is open.
*Size:* 80–150 lines. -/
def OrbifoldChartOpenStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] (reg : SingularSpaceData 4 X),
    IsIsolatedOrbifold4 X (range reg.ι) → ∀ p : X, p ∉ range reg.ι →
    ∀ (Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)) (h : SmoothRiemannianMetric (𝓡 4) 𝔼⁴) (r : ℝ)
      (π : 𝔼⁴ → X), IsFreeFiniteO4 Γ → IsOrbifoldChart4 p Γ h r π →
      ∃ r₄ : ℝ, 0 < r₄ ∧ ∀ x ∈ ball (0 : 𝔼⁴) r₄, x ≠ 0 → ∀ U ∈ 𝓝 x, π '' U ∈ 𝓝 (π x)

/-- **Child (Q-2b): lifting short curves through the chart.** For an orbifold chart
`(Γ, h, r, π)` at a singular point `p` of an isolated 4-orbifold singular space, open at the
points `x ≠ 0` near `0` (the conclusion of (Q-2a)), there is `r₃ > 0` such that for
`a, b ∈ B(0, r₃)` some `γ ∈ Γ` has `d_h(a, γ b) ≤ d(π a, π b)`.
*Why true:* first `a, b ≠ 0`. Clause 3 gives a `C¹` path `σ` in `ℛ_X` from `ι⁻¹ π a` to
`ι⁻¹ π b` of `g_X`-length `< d(π a, π b) + δ`; `c = ι ∘ σ` stays in `B(p, ρ) ∖ {p}`, at distance
`≥ μ > 0` from `p`, and `d(c(s), c(t)) ≤ L(σ|[s, t])`. Its lifts live in a compact annulus
`K ⊂ B(0, r) ∖ {0}` (`d(p, π x) ≤ C |x|` and `d_h(a, ·)` small). Openness and the local isometry
give a uniform `ε > 0` over `K`: every `y ∈ B(π z, ε)`, `z ∈ K`, is `π w` with
`d_h(z, w) = d(π z, y)`. Lift a fine partition `c(tᵢ)` step by step from `a`: `π(x_N) = π b`,
so `x_N = γ b` (fibres are orbits) and `d_h(a, γ b) ≤ Σ d(c(tᵢ), c(tᵢ₊₁)) ≤ d(π a, π b) + δ`;
`Γ` is finite, so one `γ` works for a sequence `δ → 0`. For `a = 0` or `b = 0`, approximate by
nonzero points: `π` is continuous at `0` and `d_h(x, y) ≤ C |x - y|` near `0`.
*Model:* `ℝ⁴/Γ`: the minimising `γ`.
*Size:* 250–400 lines (split: uniform lifting radius on `K`; discrete lift of a chain; the
endpoint-`0` limit). -/
def OrbifoldChartLiftStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] (reg : SingularSpaceData 4 X),
    IsIsolatedOrbifold4 X (range reg.ι) → ∀ p : X, p ∉ range reg.ι →
    ∀ (Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)) (h : SmoothRiemannianMetric (𝓡 4) 𝔼⁴) (r : ℝ)
      (π : 𝔼⁴ → X), IsFreeFiniteO4 Γ → IsOrbifoldChart4 p Γ h r π →
      (∃ r₄ : ℝ, 0 < r₄ ∧ ∀ x ∈ ball (0 : 𝔼⁴) r₄, x ≠ 0 → ∀ U ∈ 𝓝 x, π '' U ∈ 𝓝 (π x)) →
      ∃ r₃ : ℝ, 0 < r₃ ∧ ∀ a ∈ ball (0 : 𝔼⁴) r₃, ∀ b ∈ ball (0 : 𝔼⁴) r₃,
        ∃ γ ∈ Γ, (riemannianEDistOf h a (γ b)).toReal ≤ dist (π a) (π b)

/-! ## (Q-2a) proved: openness by invariance of domain -/

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
open Bundle in
/-- Distinct points of `ℝ⁴` have positive `h`-distance (Mathlib's
`EMetricSpace.ofRiemannianMetric`). -/
theorem eq_of_riemannianEDistOf_eq_zero_euclidean4 (h : SmoothRiemannianMetric (𝓡 4) 𝔼⁴)
    {a b : 𝔼⁴} (hab : riemannianEDistOf h a b = 0) : a = b := by
  let : RiemannianBundle (TangentSpace (𝓡 4) : 𝔼⁴ → Type _) := ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle 𝔼⁴ (TangentSpace (𝓡 4) : 𝔼⁴ → Type _) :=
    ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
  exact @EMetricSpace.eq_of_edist_eq_zero 𝔼⁴ (EMetricSpace.ofRiemannianMetric (𝓡 4) 𝔼⁴) a b hab

/-- **(Q-2a) proved.** Near `0`, the chart is open at every `x ≠ 0`: `π x` is regular
(isolatedness, fibres are orbits), and `ι⁻¹ ∘ π` is a continuous injection between
`ℝ⁴`-manifolds on a small open `W ∋ x`, so its image is open (invariance of domain). -/
theorem orbifoldChartOpen : OrbifoldChartOpenStatement := by
  intro X _ reg hiso p hp Γ h r π _ hch
  obtain ⟨hr, -, hcont, -, hπ0, hfib, hloc⟩ := hch
  obtain ⟨ρ, hρ, hiso1⟩ := hiso.1 p hp
  have hc0 : ContinuousAt π 0 := hcont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hpre : π ⁻¹' ball p ρ ∈ 𝓝 (0 : 𝔼⁴) :=
    hc0.preimage_mem_nhds (by rw [hπ0]; exact ball_mem_nhds p hρ)
  obtain ⟨r₄, hr₄, hsub⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨min r₄ r, lt_min hr₄ hr, fun x hx hx0 U hU => ?_⟩
  have hxr : x ∈ ball (0 : 𝔼⁴) r := ball_subset_ball (min_le_right _ _) hx
  have hxρ : π x ∈ ball p ρ := hsub (ball_subset_ball (min_le_left _ _) hx)
  have hxp : π x ≠ p := by
    intro hpx
    obtain ⟨γ, -, h0⟩ := (hfib x hxr 0 (mem_ball_self hr)).1 (by rw [hpx, hπ0])
    exact hx0 (by simpa using (congrArg γ.symm h0).symm)
  obtain ⟨w, hw⟩ : π x ∈ range reg.ι := by
    by_contra hn
    exact hxp (hiso1 _ hxρ hn)
  have : Nonempty reg.R := ⟨w⟩
  have hemb := reg.singular.isOpenEmbedding
  obtain ⟨V, hV, hVloc⟩ := hloc x hxr hx0
  have hRn : π ⁻¹' range reg.ι ∈ 𝓝 x :=
    (hcont.continuousAt (isOpen_ball.mem_nhds hxr)).preimage_mem_nhds
      (hemb.isOpen_range.mem_nhds ⟨w, hw⟩)
  have hxW : x ∈ interior (U ∩ V ∩ ball 0 r ∩ π ⁻¹' range reg.ι) :=
    mem_interior_iff_mem_nhds.2
      (inter_mem (inter_mem (inter_mem hU hV) (isOpen_ball.mem_nhds hxr)) hRn)
  have hWsub : interior (U ∩ V ∩ ball 0 r ∩ π ⁻¹' range reg.ι) ⊆
      U ∩ V ∩ ball 0 r ∩ π ⁻¹' range reg.ι := interior_subset
  have hright : ∀ y ∈ interior (U ∩ V ∩ ball 0 r ∩ π ⁻¹' range reg.ι),
      reg.ι ((hemb.toOpenPartialHomeomorph reg.ι).symm (π y)) = π y := fun y hy =>
    hemb.toOpenPartialHomeomorph_right_inv reg.ι (hWsub hy).2
  have hf : ContinuousOn ((hemb.toOpenPartialHomeomorph reg.ι).symm ∘ π)
      (interior (U ∩ V ∩ ball 0 r ∩ π ⁻¹' range reg.ι)) := by
    refine (hemb.toOpenPartialHomeomorph reg.ι).continuousOn_symm.comp
      (hcont.mono fun y hy => (hWsub hy).1.2) fun y hy => ?_
    rw [hemb.toOpenPartialHomeomorph_target reg.ι]
    exact (hWsub hy).2
  have hinj : InjOn ((hemb.toOpenPartialHomeomorph reg.ι).symm ∘ π)
      (interior (U ∩ V ∩ ball 0 r ∩ π ⁻¹' range reg.ι)) := by
    intro b hb c hc hbc
    have hπbc : π b = π c := by
      rw [← hright b hb, ← hright c hc]
      exact congrArg reg.ι hbc
    have hd := hVloc b (hWsub hb).1.1.2 c (hWsub hc).1.1.2
    rw [hπbc, edist_self] at hd
    exact eq_of_riemannianEDistOf_eq_zero_euclidean4 h hd.symm
  have hopen := DifferentialGeometry.Topology.isOpen_image_of_continuousOn_injOn (E := 𝔼⁴)
    isOpen_interior hf hinj
  have himg : reg.ι '' (((hemb.toOpenPartialHomeomorph reg.ι).symm ∘ π) ''
      interior (U ∩ V ∩ ball 0 r ∩ π ⁻¹' range reg.ι)) =
      π '' interior (U ∩ V ∩ ball 0 r ∩ π ⁻¹' range reg.ι) := by
    rw [image_image]
    exact image_congr fun y hy => hright y hy
  have hπW : IsOpen (π '' interior (U ∩ V ∩ ball 0 r ∩ π ⁻¹' range reg.ι)) := by
    rw [← himg]
    exact hemb.isOpenMap _ hopen
  exact Filter.mem_of_superset (hπW.mem_nhds (mem_image_of_mem π hxW))
    (image_mono fun y hy => (hWsub hy).1.1.1)

/-! ## Glue -/

/-- **(Fo-2) `OrbifoldChartQuotientDistStatement`** over (Q-1), (Q-2a) and (Q-2b): on
`B(0, min(r₂, r₃, r))`, `π b = π (γ b)` and (Q-1) give `d(π a, π b) ≤ d_h(a, γ b)` for every
`γ`, and (Q-2b) gives one `γ` with `d_h(a, γ b) ≤ d(π a, π b)`. -/
theorem orbifoldChartQuotientDist_of_children (hlip : OrbifoldChartLipschitzStatement)
    (hopen : OrbifoldChartOpenStatement) (hlift : OrbifoldChartLiftStatement) :
    OrbifoldChartQuotientDistStatement := by
  intro X _ reg hiso p hp Γ h r π hΓ hch
  obtain ⟨r₂, hr₂, hle⟩ := hlip X p Γ h r π hch
  obtain ⟨r₃, hr₃, hge⟩ :=
    hlift X reg hiso p hp Γ h r π hΓ hch (hopen X reg hiso p hp Γ h r π hΓ hch)
  have hfib := hch.2.2.2.2.2.1
  have : Nonempty Γ := ⟨1⟩
  refine ⟨min (min r₂ r₃) r, lt_min (lt_min hr₂ hr₃) hch.1, fun a ha b hb => ?_⟩
  have ha' : ‖a‖ < min (min r₂ r₃) r := mem_ball_zero_iff.1 ha
  have hb' : ‖b‖ < min (min r₂ r₃) r := mem_ball_zero_iff.1 hb
  have hγb : ∀ γ : Γ, ‖(γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) b‖ = ‖b‖ := fun γ =>
    LinearIsometryEquiv.norm_map _ _
  have h2 : min (min r₂ r₃) r ≤ r₂ := (min_le_left _ _).trans (min_le_left _ _)
  have h3 : min (min r₂ r₃) r ≤ r₃ := (min_le_left _ _).trans (min_le_right _ _)
  have hr : min (min r₂ r₃) r ≤ r := min_le_right _ _
  apply le_antisymm
  · refine le_ciInf fun γ => ?_
    have hπ : π b = π ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) b) :=
      (hfib b (mem_ball_zero_iff.2 (hb'.trans_le hr)) _
        (mem_ball_zero_iff.2 (by rw [hγb]; exact hb'.trans_le hr))).2 ⟨γ, γ.2, rfl⟩
    rw [hπ]
    exact hle a (mem_ball_zero_iff.2 (ha'.trans_le h2)) _
      (mem_ball_zero_iff.2 (by rw [hγb]; exact hb'.trans_le h2))
  · obtain ⟨γ, hγ, hd⟩ :=
      hge a (mem_ball_zero_iff.2 (ha'.trans_le h3)) b (mem_ball_zero_iff.2 (hb'.trans_le h3))
    refine (ciInf_le ⟨0, ?_⟩ (⟨γ, hγ⟩ : Γ)).trans hd
    rintro _ ⟨δ, rfl⟩
    exact ENNReal.toReal_nonneg

/-- **(Fo-2) over (Q-1) and (Q-2b)**, with (Q-2a) discharged by `orbifoldChartOpen`. -/
theorem orbifoldChartQuotientDist_of_lip_lift (hlip : OrbifoldChartLipschitzStatement)
    (hlift : OrbifoldChartLiftStatement) : OrbifoldChartQuotientDistStatement :=
  orbifoldChartQuotientDist_of_children hlip orbifoldChartOpen hlift

end RicciFlow.Bamler.Structure
