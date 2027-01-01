/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowSliceChartMapsProof
import RicciFlow.Bamler.Structure.CentredRowMapLocalDistanceProof
import RicciFlow.Bamler.Structure.LimitRowWorldlineTransportChildren
import RicciFlow.Bamler.Structure.LimitRowCylinderImageCaptureProof

/-! # Child B1 of the row-slice chart transfer over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm` (h), l.4862–4864,
with Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.31 (journal Theorem 9.21).

`thm1560RowSliceChartConvergenceMaps_of_children` proves the frozen
`Thm1560RowSliceChartConvergenceMapsStatement` (child B1, `Thm1560RowSliceChartMapsProof.lean`)
over two children, both stated for the glued maps `ψₖ = Dg.map k` of Theorem 9.31:

* `Thm1560RowSliceSlabMetricStatement` (child B1a, **proved** as `thm1560RowSliceSlabMetric`,
  Theorem 9.31(a)–(b) at order `0`):
  if the chart slab `c(carrier × [t - ε, t + ε])` lies in `ℛ*`, every compact `K` of the carrier
  has an open neighbourhood `U` such that for every `δ > 0` there is `η > 0` with, eventually,
  for all chart times `s` with `|s - t| < η`: `c(U, s) ⊆ U_k` and
  `(1 + δ)⁻² g'_t ≤ (ψₖ c(·, s))^* g_k(T_k + s) ≤ (1 + δ)² g'_t` on `U`.
* `Thm1560RowCentreVaryingStatement` (**open child B1b**, Theorem 9.31(c), "only if", at varying
  times): row points `aₖ` converging within `C` to `p ∈ ℛ*` are eventually arbitrarily close to
  `ψₖ p` in `g_k(T_k + 𝔱aₖ)`. The proved `limitRowConvergeImageClose` is its constant-time case.

*Assembly (proved).* The window `(t - ε - 1, 0)` with its `Setting`, and glued maps `Dg` along
the whole sequence tied to `C` (`limitRowSpacetimeWholeSequence'`). With `ε' = min ε (-t/2)`, the
compact `Q' = Q ∩ {𝔱 ∈ [t - ε', t + ε']}` lies in `ℛ*` (`mem_limitRowStar_of_regularStar`), so
eventually in `U_k`; then `f k = ψₖ(c(·, 𝔱aₖ))` is smooth on the whole carrier (a constant map
for the other `k`). On `U`, the lower bound of B1a gives an injective differential, hence a local
diffeomorphism (`dim c = dim E`), and `Dg.injOn` gives injectivity. Centre:
`d(f_k y₀, aₖ) ≤ d(ψₖ c(y₀, 𝔱aₖ), ψₖ q) + d(ψₖ q, aₖ)`; the first term is small by the proved
`limitRowMapLocalDistance` at `q` with `τ = 𝔱aₖ`, the second by B1b.

*Proof of B1a.* At a point `z`, in the chart `c' = chartAt z` and on `[t - ε/2, t + ε/2] × B̄`,
`D.joint_metric` at order `0` gives `C⁰`-closeness of the row coefficients to those of `g'_s`;
uniform continuity of `(s, z') ↦ g'_s(z')` and coercivity of `g'_t` give the two-sided bounds
(`bilin_two_sided_of_unit`), carried to tangent vectors by the chain rule
(`RegularChart.inner_bounds_of_coeff`). A compact `K' ⊇ K` with `K ⊆ int K'` and
`exists_pos_eventually_of_isCompact` make `U = int K'` uniform.
`thm1560LimitCutoff'_of_centreVarying` is `Thm1560LimitCutoffStatement' E n 2` over B1b alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Function MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal Topology Manifold ContDiff
universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child B1a: two-sided metric comparison on a neighbourhood of `K`, uniformly in nearby
chart times** (Bamler II, Theorem 9.31(a), (b), order `0`). For glued maps `D` along the whole
sequence, a regular chart `c` whose slab `c(carrier × [t - ε, t + ε])` lies in `ℛ*`, and a compact
`K` of the carrier: some open `U ⊇ K` has, for every `δ > 0`, an `η > 0` such that eventually, for
every chart time `s` with `|s - t| < η` and `x ∈ U`, `c(x, s) ∈ U_k` and
`(1 + δ)⁻² g'_t ≤ (ψₖ c(·, s))^* g_k(T_k + s) ≤ (1 + δ)² g'_t` at `x`.

*Why true.* Take `U` a finite union of relatively compact chart balls covering `K`. By
`D.joint_metric` at order `0` the coordinate coefficients of `(ψₖ c(·, s))^* g_k(T_k + s)`
converge to those of `g'_s` uniformly on the compact `[t - ε/2, t + ε/2] × Ū` (inside the chart
region of `ℛ*`); the limit coefficients are continuous in `s` and coercive on `Ū`, so for
`|s - t| < η` they are within any ratio of those of `g'_t`. `D.exhausts` gives the domain clause.

*Refute.* Static flat rows with `ψₖ` the identity: both sides equal, true. `K` compact is needed
(uniformity); `U` is chosen before `δ`; the times `s` approach `t` from both sides, inside
`[t - ε, t + ε]`, where the slab lies in `ℛ*`. -/
def Thm1560RowSliceSlabMetricStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (w : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w))
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id)
    (c : R.flow.RegularChart) (t ε : ℝ), 0 < ε → Icc (t - ε) (t + ε) ⊆ c.times →
    (∀ (y : c.Carrier) (s : c.times), (s : ℝ) ∈ Icc (t - ε) (t + ε) →
      c.toSpaceTime (y, s) ∈ limitRowStar Z φ R C M w hI hIn hcompat) →
    ∀ K : Set c.Carrier, IsCompact K →
    ∃ U : TopologicalSpace.Opens c.Carrier, K ⊆ U ∧ ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ k in atTop, ∀ (s : ℝ) (hs : s ∈ c.times), |s - t| < η → ∀ x ∈ U,
        c.toSpaceTime (x, ⟨s, hs⟩) ∈ D.domain k ∧ ∀ v : TangentSpace (𝓡 c.dim) x,
          ((Z (φ k)).S.base.metric ((Z (φ k)).T + s)).inner
              (D.map k (c.toSpaceTime (x, ⟨s, hs⟩)))
              (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun y => D.map k (c.toSpaceTime (y, ⟨s, hs⟩))) x v)
              (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun y => D.map k (c.toSpaceTime (y, ⟨s, hs⟩))) x v) ≤
            (1 + δ) ^ 2 * (c.metric t).inner x v v ∧
          (c.metric t).inner x v v ≤ (1 + δ) ^ 2 *
            ((Z (φ k)).S.base.metric ((Z (φ k)).T + s)).inner
              (D.map k (c.toSpaceTime (x, ⟨s, hs⟩)))
              (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun y => D.map k (c.toSpaceTime (y, ⟨s, hs⟩))) x v)
              (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun y => D.map k (c.toSpaceTime (y, ⟨s, hs⟩))) x v)

variable (E) in
/-- **Child B1b: the converse of Theorem 9.31(c) at varying times.** For glued maps `D` along the
whole sequence tied to `C` (`LimitRowSpacetimeMapsAlong''`), `p ∈ ℛ*`, and row points `aₖ`
converging within `C` to `p` (at their own times `𝔱aₖ → t(p)`), eventually
`d_{g_k(T_k + 𝔱aₖ)}(ψₖ p, aₖ) < r` for every `r > 0`.

*Why true.* Bamler II, Theorem 9.31(c): `aₖ → p ∈ ℛ*` within `C` iff `aₖ = ψₖ(xₖ)` for large `k`
with `xₖ → p` in space-time; then `d_{𝔱aₖ}(ψₖ p, ψₖ xₖ) → 0` by `limitRowMapLocalDistance`.
Equivalently: `D.point_tendsto` makes `(ψₖ p, 𝔱aₖ)` converge within `C` to `p` at the same times
`𝔱aₖ`, and two such sequences with a curvature-radius floor at one of them are close
(`limitRowFloorPointsClose'`, so far proved for eventually constant times only).
`limitRowConvergeImageClose` is the case `𝔱aₖ = t(p)`.

*Refute.* Static flat rows, `ψₖ` the identity: convergence within `C` is spatial convergence at
times `→ t(p)`, so `d(p, aₖ) → 0`. Times from both sides of `t(p)` are allowed, inside the slab
(`𝔱aₖ ≤ 0`). Nothing depends on a radius. -/
def Thm1560RowCentreVaryingStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (w : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < w) →
      Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
        (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w))
        (D : LimitRowSpacetimeMapsAlong'' Z φ R C M w hI hIn hcompat id),
      ∀ p ∈ limitRowStar Z φ R C M w hI hIn hcompat,
      ∀ a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime, LimitRowPointConverges C p a →
      ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
        riemannianEDistOf ((Z (φ k)).shiftMetric (a k).time) (D.map k p) (a k).point.val <
          ENNReal.ofReal r

/-- **From local to uniform on a compact set, with a positive parameter**: if every point of a
compact `K` has an open neighbourhood on which `P η k` eventually holds for some `η > 0`, and `P`
is antitone in `η`, then some `η > 0` has `P η k` on `K` eventually. -/
theorem exists_pos_eventually_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {P : ℝ → ℕ → X → Prop}
    (hmono : ∀ η η' k y, η' ≤ η → P η k y → P η' k y)
    (hloc : ∀ z ∈ K, ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ k in atTop, ∀ y ∈ O, P η k y) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ k in atTop, ∀ y ∈ K, P η k y := by
  refine hK.induction_on (p := fun S => ∃ η : ℝ, 0 < η ∧ ∀ᶠ k in atTop, ∀ y ∈ S, P η k y)
    ⟨1, one_pos, Eventually.of_forall fun _ _ h => h.elim⟩
    (fun s t hst ⟨η, hη, hev⟩ => ⟨η, hη, hev.mono fun k hk y hy => hk y (hst hy)⟩)
    (fun s t ⟨η, hη, hev⟩ ⟨η', hη', hev'⟩ => ⟨min η η', lt_min hη hη', by
      filter_upwards [hev, hev'] with k h1 h2 y hy
      exact hy.elim (fun h => hmono _ _ _ _ (min_le_left _ _) (h1 y h))
        (fun h => hmono _ _ _ _ (min_le_right _ _) (h2 y h))⟩)
    (fun z hz => ?_)
  obtain ⟨O, hO, hzO, η, hη, hev⟩ := hloc z hz
  exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hzO), η, hη, hev⟩

/-- **Two-sided comparison of bilinear forms from unit vectors**: if
`|Pr(u, u) - Pt(u, u)| ≤ μ δ / (1 + δ)²` and `μ ≤ Pt(u, u)` on unit vectors, then
`Pr ≤ (1 + δ)² Pt` and `Pt ≤ (1 + δ)² Pr` on all vectors. -/
theorem bilin_two_sided_of_unit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Pr Pt : V →L[ℝ] V →L[ℝ] ℝ) {μ δ : ℝ} (hδ : 0 < δ)
    (hunit : ∀ u : V, ‖u‖ = 1 → |Pr u u - Pt u u| ≤ μ * (δ / (1 + δ) ^ 2) ∧ μ ≤ Pt u u) :
    ∀ u, Pr u u ≤ (1 + δ) ^ 2 * Pt u u ∧ Pt u u ≤ (1 + δ) ^ 2 * Pr u u := by
  set θ : ℝ := δ / (1 + δ) ^ 2 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθδ : (1 + δ) ^ 2 * θ = δ := by
    rw [hθ, mul_div_assoc']
    exact mul_div_cancel_left₀ δ (by positivity)
  have hup : ∀ u, 0 * ‖u‖ ^ 2 ≤ ((1 + δ) ^ 2 • Pt - Pr) u u := by
    refine le_mul_norm_sq_of_sphere (fun u hu => ?_)
    obtain ⟨h1, h2⟩ := hunit u hu
    simp only [sub_apply, smul_apply, smul_eq_mul]
    have hPt0 : 0 ≤ Pt u u := by
      by_contra hneg
      have : μ * θ < 0 := mul_neg_of_neg_of_pos (by linarith [not_le.1 hneg]) hθ0
      linarith [abs_nonneg (Pr u u - Pt u u)]
    have h5 : μ * θ ≤ Pt u u * θ := mul_le_mul_of_nonneg_right h2 hθ0.le
    have h6 : Pt u u * θ ≤ Pt u u * (2 * δ + δ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hPt0
      rw [hθ, div_le_iff₀ (by positivity)]
      nlinarith
    have h8 : (1 + δ) ^ 2 * Pt u u = Pt u u + Pt u u * (2 * δ + δ ^ 2) := by ring
    linarith [(abs_le.1 h1).2]
  have hlow : ∀ u, 0 * ‖u‖ ^ 2 ≤ ((1 + δ) ^ 2 • Pr - Pt) u u := by
    refine le_mul_norm_sq_of_sphere (fun u hu => ?_)
    obtain ⟨h1, h2⟩ := hunit u hu
    simp only [sub_apply, smul_apply, smul_eq_mul]
    have hPt0 : 0 ≤ Pt u u := by
      by_contra hneg
      have : μ * θ < 0 := mul_neg_of_neg_of_pos (by linarith [not_le.1 hneg]) hθ0
      linarith [abs_nonneg (Pr u u - Pt u u)]
    have h5 : μ * θ ≤ θ * Pt u u := by
      rw [mul_comm θ]
      exact mul_le_mul_of_nonneg_right h2 hθ0.le
    have e1 : Pt u u - θ * Pt u u ≤ Pr u u := by linarith [(abs_le.1 h1).1]
    have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ (1 + δ) ^ 2)
    have e3 : (1 + δ) ^ 2 * (Pt u u - θ * Pt u u) = (1 + δ) ^ 2 * Pt u u - δ * Pt u u := by
      rw [mul_sub, ← mul_assoc, hθδ]
    have h7 : 0 ≤ (δ + δ ^ 2) * Pt u u := mul_nonneg (by positivity) hPt0
    have h8 : (1 + δ) ^ 2 * Pt u u - δ * Pt u u - Pt u u = (δ + δ ^ 2) * Pt u u := by ring
    linarith
  intro u
  have h3 := hup u
  have h4 := hlow u
  simp only [zero_mul, sub_apply, smul_apply, smul_eq_mul, sub_nonneg] at h3 h4
  exact ⟨h3, h4⟩

omit [FiniteDimensional ℝ E] in
/-- **From chart coefficients to tangent vectors**: two-sided bounds between the coefficients of
`(f ∘ c'⁻¹)^* g` and `(c'⁻¹)^* g'_t` at `z'` give the same bounds between `f^* g` and `g'_t` at
`c'⁻¹ z'`, through the chain rule. -/
theorem RegularChart.inner_bounds_of_coeff {I : Set ℝ} {F : MetricFlow.{u} I}
    (c : F.RegularChart) {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (t L : ℝ)
    (f : c.Carrier → N) {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {z' : EuclideanSpace ℝ (Fin c.dim)} (hz' : z' ∈ c'.target)
    (hfd : MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm z'))
    (hup : ∀ u, pullbackMetricCoefficients g (f ∘ c'.symm) z' u u ≤
      L * pullbackMetricCoefficients (c.metric t) c'.symm z' u u)
    (hlow : ∀ u, pullbackMetricCoefficients (c.metric t) c'.symm z' u u ≤
      L * pullbackMetricCoefficients g (f ∘ c'.symm) z' u u) :
    ∀ v : TangentSpace (𝓡 c.dim) (c'.symm z'),
      g.inner (f (c'.symm z')) (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm z') v)
          (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm z') v) ≤
        L * (c.metric t).inner (c'.symm z') v v ∧
      (c.metric t).inner (c'.symm z') v v ≤ L * g.inner (f (c'.symm z'))
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm z') v)
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm z') v) := by
  have hmd : c'.MDifferentiable (𝓡 c.dim) (𝓡 c.dim) := mdifferentiable_of_mem_atlas hc'
  have hsd : MDifferentiableAt (𝓡 c.dim) (𝓡 c.dim) c'.symm z' :=
    hmd.symm.mdifferentiableAt (by rw [c'.symm_source]; exact hz')
  intro v
  obtain ⟨u, rfl⟩ := (hmd.symm.mfderiv_bijective (x := z')
    (by rw [c'.symm_source]; exact hz')).2 v
  have hcomp : mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (f ∘ c'.symm) z' =
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm z')).comp
        (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z') := mfderiv_comp z' hfd hsd
  have h1 : pullbackMetricCoefficients (c.metric t) c'.symm z' u u =
      (c.metric t).inner (c'.symm z') (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z' u)
        (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z' u) := rfl
  have h2 : pullbackMetricCoefficients g (f ∘ c'.symm) z' u u = g.inner (f (c'.symm z'))
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm z') (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z' u))
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm z') (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z' u)) := by
    change g.inner (f (c'.symm z')) (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (f ∘ c'.symm) z' u)
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (f ∘ c'.symm) z' u) = _
    rw [hcomp]
    rfl
  have h3 := hup u
  have h4 := hlow u
  rw [h1, h2] at h3 h4
  exact ⟨h3, h4⟩

/-- The two-sided slab comparison at one point, one time and one radius (the clause of B1a). -/
def Thm1560SlabClause [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {w : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)}
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id) (c : R.flow.RegularChart)
    (t δ : ℝ) (k : ℕ) (s : ℝ) (hs : s ∈ c.times) (x : c.Carrier) : Prop :=
  c.toSpaceTime (x, ⟨s, hs⟩) ∈ D.domain k ∧ ∀ v : TangentSpace (𝓡 c.dim) x,
    ((Z (φ k)).S.base.metric ((Z (φ k)).T + s)).inner
        (D.map k (c.toSpaceTime (x, ⟨s, hs⟩)))
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun y => D.map k (c.toSpaceTime (y, ⟨s, hs⟩))) x v)
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun y => D.map k (c.toSpaceTime (y, ⟨s, hs⟩))) x v) ≤
      (1 + δ) ^ 2 * (c.metric t).inner x v v ∧
    (c.metric t).inner x v v ≤ (1 + δ) ^ 2 *
      ((Z (φ k)).S.base.metric ((Z (φ k)).T + s)).inner
        (D.map k (c.toSpaceTime (x, ⟨s, hs⟩)))
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun y => D.map k (c.toSpaceTime (y, ⟨s, hs⟩))) x v)
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun y => D.map k (c.toSpaceTime (y, ⟨s, hs⟩))) x v)

/-- **B1a at one point.** Near every point `z` of the carrier, for every `δ > 0`, the clause holds
eventually for chart times `η`-close to `t`. See `Thm1560RowSliceSlabMetricStatement`. -/
theorem LimitRowSpacetimeMapsAlong'.slabClause_local [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {w : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)}
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id) (c : R.flow.RegularChart)
    {t ε : ℝ} (hε : 0 < ε) (hIcc : Icc (t - ε) (t + ε) ⊆ c.times)
    (hslab : ∀ (y : c.Carrier) (s : c.times), (s : ℝ) ∈ Icc (t - ε) (t + ε) →
      c.toSpaceTime (y, s) ∈ limitRowStar Z φ R C M w hI hIn hcompat)
    (z : c.Carrier) {δ : ℝ} (hδ : 0 < δ) :
    ∃ O : Set c.Carrier, IsOpen O ∧ z ∈ O ∧ ∃ η : ℝ, 0 < η ∧ ∀ᶠ k in atTop, ∀ x ∈ O,
      ∀ (s : ℝ) (hs : s ∈ c.times), |s - t| < η → Thm1560SlabClause D c t δ k s hs x := by
  set Star := limitRowStar Z φ R C M w hI hIn hcompat with hStar
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) z with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ z
  have hzs : z ∈ c'.source := mem_chart_source _ z
  obtain ⟨r₀, hr₀, hr₀t⟩ := Metric.isOpen_iff.1 c'.open_target (c' z) (c'.map_source hzs)
  set Bz := Metric.closedBall (c' z) (r₀ / 2) with hBz
  have hBc : IsCompact Bz := isCompact_closedBall _ _
  have hBt : Bz ⊆ c'.target := (Metric.closedBall_subset_ball (by linarith)).trans hr₀t
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hmd : c'.MDifferentiable (𝓡 c.dim) (𝓡 c.dim) := mdifferentiable_of_mem_atlas hc'
  -- joint continuity of the limit coefficients
  have hlot : t - ε ∈ c.times := hIcc ⟨le_rfl, by linarith⟩
  have hhit : t + ε ∈ c.times := hIcc ⟨by linarith, le_rfl⟩
  have hSol := c.isRicciFlowOn.isSolutionOn_closed (by linarith : t - ε < t + ε) hIcc
  set Pf : ℝ × EuclideanSpace ℝ (Fin c.dim) → _ := fun q =>
    pullbackMetricCoefficients (c.metric q.1) c'.symm q.2 with hPf
  have hP : ContDiffOn ℝ ∞ Pf (Ioo (t - ε) (t + ε) ×ˢ c'.target) :=
    ChartScalar.contDiffOn_joint_pullbackMetricCoefficients hSol.smoothMetric isOpen_Ioo
      (fun t ht => ht) c'.open_target hcs
  set Kb := Icc (t - ε / 2) (t + ε / 2) ×ˢ Bz with hKb
  have hKbc : IsCompact Kb := isCompact_Icc.prod hBc
  have hKbP : Kb ⊆ Ioo (t - ε) (t + ε) ×ˢ c'.target := fun q hq =>
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hBt hq.2⟩
  have hPc : ContinuousOn Pf Kb := hP.continuousOn.mono hKbP
  -- coercivity at time `t`
  have hPt : ContinuousOn (fun z' => pullbackMetricCoefficients (c.metric t) c'.symm z') Bz :=
    (contDiffOn_pullback_metric_coefficients _ c'.open_target hcs).continuousOn.mono hBt
  obtain ⟨μ, hμ, hcoer⟩ := exists_coercive_of_pos_on hBc hPt
    (fun z' hz' v hv => pullbackMetricCoefficients_pos (c.metric t)
      (hmd.symm.mfderiv_injective (hBt hz')) hv)
  set θ : ℝ := δ / (1 + δ) ^ 2 with hθ
  have hθ0 : 0 < θ := by positivity
  set μ' : ℝ := μ * θ / 2 with hμ'
  have hμ'0 : 0 < μ' := by positivity
  -- uniform continuity in time
  obtain ⟨η₁, hη₁, huc⟩ :=
    Metric.uniformContinuousOn_iff.1 (hKbc.uniformContinuousOn_of_continuous hPc) μ' hμ'0
  -- joint convergence at order `0`
  set S4 : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim)) :=
    (fun p : (ℝ × EuclideanSpace ℝ (Fin c.dim)) ×
        (EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)) =>
      (p.1.1, p.1.2, p.2.1, p.2.2)) ''
      (Kb ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1)) with hS4
  have hS4c : IsCompact S4 :=
    (hKbc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).image
      (by fun_prop)
  have hint : Ioo (t - ε) (t + ε) ⊆ interior c.times :=
    interior_maximal (Ioo_subset_Icc_self.trans hIcc) isOpen_Ioo
  have hS4s : S4 ⊆ lrstChartRegion c c' Star := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hint (hKbP hp.1).1, hBt hp.1.2, fun h => hslab _ ⟨p.1.1, h⟩
      ⟨by linarith [hp.1.1.1], by linarith [hp.1.1.2]⟩⟩
  obtain ⟨k₀, hk₀⟩ := D.joint_metric c c' hc' S4 hS4c hS4s 0 μ' hμ'0
  -- the domain clause
  let T : Set c.times := {s | (s : ℝ) ∈ Icc (t - ε / 2) (t + ε / 2)}
  have hT : IsCompact T := Topology.IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc
    fun s hs => ⟨⟨s, hIcc ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩, rfl⟩
  have hBs : IsCompact (c'.symm '' Bz) := hBc.image_of_continuousOn (c'.continuousOn_symm.mono hBt)
  have hLc : IsCompact (c.toSpaceTime '' ((c'.symm '' Bz) ×ˢ T)) :=
    (hBs.prod hT).image c.isOpenEmbedding_toSpaceTime.continuous
  have hLs : c.toSpaceTime '' ((c'.symm '' Bz) ×ˢ T) ⊆ Star := by
    rintro _ ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩
    exact hslab y s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨c'.source ∩ c' ⁻¹' Metric.ball (c' z) (r₀ / 2),
    c'.continuousOn.isOpen_inter_preimage c'.open_source Metric.isOpen_ball,
    ⟨hzs, Metric.mem_ball_self (half_pos hr₀)⟩, min (ε / 2) η₁, lt_min (half_pos hε) hη₁, ?_⟩
  filter_upwards [eventually_ge_atTop k₀, D.exhausts _ hLc hLs] with k hk hkL
  intro x hx s hs hst
  obtain ⟨z', hz', rfl⟩ : ∃ z' ∈ Bz, c'.symm z' = x :=
    ⟨c' x, Metric.ball_subset_closedBall hx.2, c'.left_inv hx.1⟩
  have hst1 : |s - t| < ε / 2 := hst.trans_le (min_le_left _ _)
  have hst2 : |s - t| < η₁ := hst.trans_le (min_le_right _ _)
  rw [abs_lt] at hst1
  have hsK : (s, z') ∈ Kb := ⟨⟨by linarith, by linarith⟩, hz'⟩
  have htK : (t, z') ∈ Kb := ⟨⟨by linarith, by linarith⟩, hz'⟩
  have hdom : c.toSpaceTime (c'.symm z', ⟨s, hs⟩) ∈ D.domain k :=
    hkL ⟨(c'.symm z', ⟨s, hs⟩), ⟨⟨z', hz', rfl⟩, by linarith, by linarith⟩, rfl⟩
  refine ⟨hdom, ?_⟩
  set g := (Z (φ k)).S.base.metric ((Z (φ k)).T + s) with hg
  set f : c.Carrier → (Z (φ k)).M := fun y => D.map k (c.toSpaceTime (y, ⟨s, hs⟩)) with hf
  have hιc : Continuous fun y : c.Carrier => c.toSpaceTime (y, ⟨s, hs⟩) :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  have hWo : IsOpen {y' : c.Carrier | c.toSpaceTime (y', ⟨s, hs⟩) ∈ D.domain k} :=
    (D.domain_open k).preimage hιc
  have hfd : MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm z') :=
    ((D.slice_smooth c k s hs).contMDiffAt (hWo.mem_nhds hdom)).mdifferentiableAt (by simp)
  set Pr := pullbackMetricCoefficients g (f ∘ c'.symm) z' with hPr
  set Ps := pullbackMetricCoefficients (c.metric s) c'.symm z' with hPs
  set Pt := pullbackMetricCoefficients (c.metric t) c'.symm z' with hPt'
  -- the unit-vector comparison
  have hunit : ∀ u : EuclideanSpace ℝ (Fin c.dim), ‖u‖ = 1 →
      |Pr u u - Pt u u| ≤ μ * θ ∧ μ ≤ Pt u u := by
    intro u hu
    have hu1 : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 :=
      mem_closedBall_zero_iff.2 hu.le
    have hb := hk₀ k hk 0 le_rfl (s, z', u, u) ⟨((s, z'), (u, u)), ⟨hsK, hu1, hu1⟩, rfl⟩
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hb
    have hb' : |Pr u u - Ps u u| ≤ μ' := by
      convert hb using 3
      · simp only [lrstRowMetricCoord, hs, ↓reduceDIte]
        rfl
      · rfl
    have hd : dist (Pf (s, z')) (Pf (t, z')) < μ' := huc _ hsK _ htK (by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hst2 hη₁)
    rw [dist_eq_norm] at hd
    have hst' : |Ps u u - Pt u u| ≤ μ' := by
      have h1 := (Pf (s, z') - Pf (t, z')).le_opNorm₂ u u
      rw [hu, mul_one, mul_one] at h1
      have h2 : (Pf (s, z') - Pf (t, z')) u u = Ps u u - Pt u u := rfl
      rw [h2, Real.norm_eq_abs] at h1
      linarith
    refine ⟨?_, hcoer z' hz' u hu⟩
    have h3 : |Pr u u - Pt u u| ≤ |Pr u u - Ps u u| + |Ps u u - Pt u u| := abs_sub_le _ _ _
    have h4 : μ * θ = 2 * μ' := by rw [hμ']; ring
    linarith
  have hb2 := bilin_two_sided_of_unit Pr Pt hδ (fun u hu => hunit u hu)
  exact RegularChart.inner_bounds_of_coeff c g t _ f hc' (hBt hz') hfd (fun u => (hb2 u).1)
    (fun u => (hb2 u).2)

/-- **Child B1a, proved.** Take a compact `K' ⊇ K` with `K ⊆ int K'` and `U = int K'`; for each
`δ`, cover `K'` by the neighbourhoods of `slabClause_local`
(`exists_pos_eventually_of_isCompact`). -/
theorem thm1560RowSliceSlabMetric : Thm1560RowSliceSlabMetricStatement.{u} E := by
  intro _ Y Z φ R C M w hI hIn hcompat D c t ε hε hIcc hslab K hK
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
  obtain ⟨K', hK'c, hKK'⟩ := exists_compact_superset hK
  refine ⟨⟨interior K', isOpen_interior⟩, hKK', fun δ hδ => ?_⟩
  obtain ⟨η, hη, hev⟩ := exists_pos_eventually_of_isCompact hK'c
    (P := fun η k x => ∀ (s : ℝ) (hs : s ∈ c.times), |s - t| < η →
      Thm1560SlabClause D c t δ k s hs x)
    (fun η η' k y hη' h s hs hst => h s hs (hst.trans_le hη'))
    (fun z _ => D.slabClause_local c hε hIcc hslab z hδ)
  exact ⟨η, hη, hev.mono fun k hk s hs hst x hx => hk x (interior_subset hx) s hs hst⟩

/-- The translated row metric is the row metric at the untranslated time. -/
theorem LimitRow.shiftMetric_eq_base {Y : ℝ} (Z : LimitRow.{u} E Y) (s : ℝ) :
    Z.shiftMetric s = Z.S.base.metric (Z.T + s) := by
  change scaleMetric 1 one_pos (Z.S.base.metric (Z.T + s / 1)) = _
  rw [div_one]
  exact SmoothRiemannianMetric.ext_inner fun x v w => by
    rw [scaleMetric_inner, one_mul]

/-- **A slice of the glued maps with a lower metric bound on an open set is an injective local
diffeomorphism there** (as in `limitRowChartBallCapture`): the lower bound makes the differential
injective, hence invertible (`dim c = dim E`); `D.injOn` gives injectivity. -/
theorem LimitRowSpacetimeMapsAlong'.localDiffeomorph_injective_of_lower
    [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {w : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)}
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id) (c : R.flow.RegularChart)
    (hdim : c.dim = Module.finrank ℝ E) (k : ℕ) {s : ℝ} (hs : s ∈ c.times)
    (U : TopologicalSpace.Opens c.Carrier)
    (hdom : ∀ x ∈ U, c.toSpaceTime (x, ⟨s, hs⟩) ∈ D.domain k) {t L : ℝ}
    (hlow : ∀ x ∈ U, ∀ v : TangentSpace (𝓡 c.dim) x, (c.metric t).inner x v v ≤
      L * ((Z (φ k)).S.base.metric ((Z (φ k)).T + s)).inner
        (D.map k (c.toSpaceTime (x, ⟨s, hs⟩)))
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun y => D.map k (c.toSpaceTime (y, ⟨s, hs⟩))) x v)
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun y => D.map k (c.toSpaceTime (y, ⟨s, hs⟩))) x v)) :
    IsLocalDiffeomorph (𝓡 c.dim) 𝓘(ℝ, E) ∞
        (fun x : U => D.map k (c.toSpaceTime (x.1, ⟨s, hs⟩))) ∧
      Injective (fun x : U => D.map k (c.toSpaceTime (x.1, ⟨s, hs⟩))) := by
  set f : c.Carrier → (Z (φ k)).M := fun y => D.map k (c.toSpaceTime (y, ⟨s, hs⟩)) with hf
  have hιc : Continuous fun y : c.Carrier => c.toSpaceTime (y, ⟨s, hs⟩) :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  have hWo : IsOpen {y' : c.Carrier | c.toSpaceTime (y', ⟨s, hs⟩) ∈ D.domain k} :=
    (D.domain_open k).preimage hιc
  have hloc : ∀ y' ∈ U, IsLocalDiffeomorphAt (𝓡 c.dim) 𝓘(ℝ, E) ∞ f y' := by
    intro y' hy'
    have hinjd : Function.Injective (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f y') := by
      intro u₁ u₂ h12
      by_contra hne
      have hne' : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
      have hpos := (c.metric t).pos y' (u₁ - u₂) hne'
      have hl := hlow y' hy' (u₁ - u₂)
      have h0 : mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f y' (u₁ - u₂) = 0 := by
        rw [map_sub, h12, sub_self]
      rw [h0] at hl
      simp only [map_zero, mul_zero] at hl
      linarith
    have hdim' : Module.finrank ℝ (TangentSpace (𝓡 c.dim) y') =
        Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) (f y')) := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)) = Module.finrank ℝ E
      rw [finrank_euclideanSpace_fin, hdim]
    refine
      DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      hWo (hdom y' hy') (D.slice_smooth c k s hs)
      ⟨((mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f y' : TangentSpace (𝓡 c.dim) y' →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, E) (f y')).linearEquivOfInjective hinjd
          hdim').toContinuousLinearEquiv, ?_⟩
    ext v
    rfl
  refine ⟨DifferentialGeometry.isLocalDiffeomorph_restrict_open U (fun z => hloc z.val z.2), ?_⟩
  intro z₁ z₂ h12
  have hxx := D.injOn k _ (hdom _ z₁.2) _ (hdom _ z₂.2) rfl h12
  have hpp := c.isOpenEmbedding_toSpaceTime.injective hxx
  exact Subtype.ext (congrArg Prod.fst hpp)

/-- **Child B1 over B1a and B1b.** See the module docstring. -/
theorem thm1560RowSliceChartConvergenceMaps_of_children
    (hA : Thm1560RowSliceSlabMetricStatement.{u} E)
    (hB : Thm1560RowCentreVaryingStatement.{u} E) :
    Thm1560RowSliceChartConvergenceMapsStatement.{u} E := by
  classical
  intro hstar _ Y Z htol φ R C hZ hIR hInR hcR t ht0 q hq a ha ρ c htc ε hε hIcc Q hQ hQreg
    hQc y₀ hy₀ ρ₁ hρ₁ K hK hball
  -- the window, its setting and the glued maps tied to `C`
  have htq : ((q.val.time : ℝ)) = t := by rw [← hy₀]; rfl
  have hR : R.times = Iic 0 := hZ.2.1
  set w : ℝ := t - ε - 1 with hw
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hZ w
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by linarith) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y Z htol φ R C hZ w N hlt hS hI hIn
    hcompat fun σ hσ => by
      obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y Z htol φ R C hZ w N hlt hS hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D', fun x hx s hs hsm =>
        hpt x (D'.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  set Star := limitRowStar Z φ R C N w hI hIn hcompat with hStar
  -- the slab over `[t - ε', t + ε']` is a compact subset of `ℛ*`
  set ε' : ℝ := min ε (-t / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by linarith)
  have hε'1 : ε' ≤ ε := min_le_left _ _
  have hε'2 : ε' ≤ -t / 2 := min_le_right _ _
  have hIcc' : Icc (t - ε') (t + ε') ⊆ c.times :=
    (Icc_subset_Icc (by linarith) (by linarith)).trans hIcc
  set Q' : Set R.flow.SpaceTime :=
    Q ∩ (fun x : R.flow.SpaceTime => (x.time : ℝ)) ⁻¹' Icc (t - ε') (t + ε') with hQ'
  have hQ'c : IsCompact Q' := hQ.inter_right (isClosed_Icc.preimage (continuous_time _))
  have hQ'S : Q' ⊆ Star := fun x hx =>
    mem_limitRowStar_of_regularStar hstar htol hZ hS hI hIn hcompat (hQreg hx.1)
      ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hslabQ : ∀ (y : c.Carrier) (s : c.times), (s : ℝ) ∈ Icc (t - ε') (t + ε') →
      c.toSpaceTime (y, s) ∈ Q' := fun y s hs =>
    ⟨hQc y s ⟨by linarith [hs.1], by linarith [hs.2]⟩, hs⟩
  have hslab : ∀ (y : c.Carrier) (s : c.times), (s : ℝ) ∈ Icc (t - ε') (t + ε') →
      c.toSpaceTime (y, s) ∈ Star := fun y s hs => hQ'S (hslabQ y s hs)
  have htmem : t ∈ Icc (t - ε') (t + ε') := ⟨by linarith, by linarith⟩
  have hp : q.val ∈ Star := hy₀ ▸ hslab y₀ ⟨t, htc⟩ htmem
  have hdim : c.dim = Module.finrank ℝ E := Dg.dim_eq c (y₀, ⟨t, htc⟩) (hslab _ _ htmem)
  -- the maps
  let P : ℕ → Prop := fun k => ∃ hs : ((a k).time : ℝ) ∈ c.times,
    ∀ y, c.toSpaceTime (y, ⟨_, hs⟩) ∈ Dg.domain k
  obtain ⟨f, hf⟩ : ∃ f : ∀ k, C(c.Carrier, (Z (φ k)).M), ∀ k (h : P k) y,
      f k y = Dg.map k (c.toSpaceTime (y, ⟨_, h.1⟩)) := by
    refine ⟨fun k => if h : P k then ⟨fun y => Dg.map k (c.toSpaceTime (y, ⟨_, h.1⟩)),
      continuousOn_univ.1 ((Dg.slice_smooth c k _ h.1).continuousOn.mono
        fun y _ => h.2 y)⟩ else ContinuousMap.const _ (a k).point.val, fun k h y => ?_⟩
    simp only [h, ↓reduceDIte]
    rfl
  have htime : Tendsto (fun k => ((a k).time : ℝ)) atTop (𝓝 t) := htq ▸ ha.tendsto_time
  have hPev : ∀ᶠ k in atTop, P k := by
    filter_upwards [htime.eventually (Icc_mem_nhds (by linarith : t - ε' < t)
      (by linarith : t < t + ε')), Dg.exhausts Q' hQ'c hQ'S] with k hk hkQ
    exact ⟨hIcc' hk, fun y => hkQ (hslabQ y _ hk)⟩
  obtain ⟨U, hKU, hmet⟩ := hA Y Z φ R C N w hI hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' c t ε'
    hε'0 hIcc' hslab K hK
  refine ⟨U, hKU, f, fun δ hδ => ?_, fun r hr => ?_⟩
  · obtain ⟨η, hη, hev⟩ := hmet δ hδ
    have hnear : ∀ᶠ k in atTop, |((a k).time : ℝ) - t| < η := by
      filter_upwards [Metric.tendsto_nhds.1 htime η hη] with k hk
      rwa [Real.dist_eq] at hk
    filter_upwards [hPev, hnear, hev] with k hPk hk hevk
    have hb := hevk _ hPk.1 hk
    have hfeq : (fun x : U => f k x.1) =
        fun x : U => Dg.map k (c.toSpaceTime (x.1, ⟨_, hPk.1⟩)) :=
      funext fun x => hf k hPk x.1
    obtain ⟨hloc, hinj⟩ := Dg.toLimitRowSpacetimeMapsAlong'.localDiffeomorph_injective_of_lower c
      hdim k hPk.1 U (fun x hx => (hb x hx).1) (fun x hx v => (((hb x hx).2) v).2)
    rw [hfeq, LimitRow.shiftMetric_eq_base]
    refine ⟨hloc, hinj, fun x v => ?_⟩
    rw [DifferentialGeometry.mfderiv_restrict_open
      (fun y => Dg.map k (c.toSpaceTime (y, ⟨_, hPk.1⟩))) U x, hf k hPk x.1]
    exact ((hb x.1 x.2).2 v)
  · obtain ⟨U₀, hU₀, hev₀⟩ := limitRowMapLocalDistance htol hZ hlt hS
      Dg.toLimitRowSpacetimeMapsAlong' hp (half_pos hr)
    have hcont : Continuous fun s : c.times => c.toSpaceTime (y₀, s) :=
      c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_const.prodMk continuous_id)
    have hpre : (fun s : c.times => c.toSpaceTime (y₀, s)) ⁻¹' U₀ ∈ 𝓝 (⟨t, htc⟩ : c.times) := by
      refine hcont.continuousAt.preimage_mem_nhds ?_
      rw [hy₀]
      exact hU₀
    obtain ⟨η₁, hη₁, hball₁⟩ := Metric.mem_nhds_iff.1 hpre
    have hnear : ∀ᶠ k in atTop, |((a k).time : ℝ) - t| < η₁ := by
      filter_upwards [Metric.tendsto_nhds.1 htime η₁ hη₁] with k hk
      rwa [Real.dist_eq] at hk
    filter_upwards [hPev, hnear, hev₀, hB Y Z htol φ R C hZ w N hlt hS hI hIn hcompat Dg q.val
      hp a ha (r / 2) (half_pos hr)] with k hPk hk h1 h2
    have hx' : c.toSpaceTime (y₀, ⟨_, hPk.1⟩) ∈ U₀ := hball₁ (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      exact hk)
    have h1' := h1 _ hx' ((a k).time : ℝ) (Or.inr rfl)
    rw [← LimitRow.shiftMetric_eq_base, riemannianEDistOf_comm] at h1'
    rw [hf k hPk y₀]
    calc _ ≤ riemannianEDistOf ((Z (φ k)).shiftMetric (a k).time)
            (Dg.map k (c.toSpaceTime (y₀, ⟨_, hPk.1⟩))) (Dg.map k q.val) +
          riemannianEDistOf ((Z (φ k)).shiftMetric (a k).time) (Dg.map k q.val)
            (a k).point.val := riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) :=
          ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1') h1' h2
      _ = ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **Child B1 over the single child B1b** (B1a is `thm1560RowSliceSlabMetric`). -/
theorem thm1560RowSliceChartConvergenceMaps_of_centre
    (hB : Thm1560RowCentreVaryingStatement.{u} E) :
    Thm1560RowSliceChartConvergenceMapsStatement.{u} E :=
  thm1560RowSliceChartConvergenceMaps_of_children thm1560RowSliceSlabMetric hB

/-- **`Thm1560LimitCutoffStatement' E n 2` over the centre child B1b.** -/
theorem thm1560LimitCutoff'_of_centreVarying {n : ℕ}
    (hB : Thm1560RowCentreVaryingStatement.{u} E) :
    Thm1560LimitCutoffStatement'.{u} E n 2 :=
  thm1560LimitCutoff'_of_convergenceMaps (thm1560RowSliceChartConvergenceMaps_of_centre hB)

end RicciFlow.Bamler.Structure
