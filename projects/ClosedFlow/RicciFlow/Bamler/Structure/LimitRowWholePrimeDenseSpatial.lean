/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowWholePrimeDenseChildren
import RicciFlow.Bamler.MetricFlow.Transport
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair
import RicciFlow.Bamler.MetricFlow.NaturalTopology

/-! # Spatial closeness of the glued images, over two geometric children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430); `W₁`-contraction of backward kernels (journal Section 3).

`limitRowWholePrimeDenseSpatial_of_children` proves the frozen
`LimitRowWholePrimeDenseSpatialStatement E` (`LimitRowWholePrimeDenseChildren.lean`) from two
statements about the row distances alone, with no kernels:

* `LimitRowWholePrimeDenseSpatialSliceStatement E` (**same-slice closeness**): two points of a
  small neighbourhood of `x ∈ ℛ*` at a common time have eventually close images
  `ψ_k q`, `ψ_k q'` in `g_k(T_k + t(q))`;
* `LimitRowWholePrimeDenseSpatialWorldlineStatement E` (**worldline closeness**): for every
  neighbourhood `V` of `x` and every time `τ` close to `t(x)` there is `x' ∈ V ∩ ℛ*` at time `τ`
  whose image is eventually close to `ψ_k x` in `g_k(T_k + τ)`.

The kernel part is proved here (`limitRow_slabPair_wassersteinOnePrimal_le`): backward kernels
of the slab pair contract `W₁`, the slab slices carry the inherited distance, and that distance is
the Riemannian distance of `g(T + t)`. The assembly is the triangle inequality and
`lrwspTime t(q) k = t(q)` eventually.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The translated row metric is the row metric at the untranslated time. -/
private theorem spatial_shiftMetric_eq {Y : ℝ} (Z : LimitRow.{u} E Y) (s : ℝ) :
    Z.shiftMetric s = Z.S.base.metric (Z.T + s) := by
  change scaleMetric 1 one_pos (Z.S.base.metric (Z.T + s / 1)) = _
  rw [div_one]
  exact SmoothRiemannianMetric.ext_inner fun x v w => by
    rw [scaleMetric_inner, one_mul]

/-- **Backward kernels of the slab pair are `1`-Lipschitz in the Riemannian distance.** For two
slab points at a common time `t`, the `W₁` distance of their backward kernels at any earlier
slab time is at most the `g(T + t)`-distance of the two points of the row. -/
theorem limitRow_slabPair_wassersteinOnePrimal_le [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (X : LimitRow.{u} E Y) (y z : X.slabPair.flow.SpaceTime) (h : y.time = z.time)
    (b : X.slabPair.times) (hb : b ≤ y.time) (hb' : b ≤ z.time) (p p' : X.M)
    (hp : Subtype.val y.point = p) (hp' : Subtype.val z.point = p') :
    wassersteinOnePrimal (X.slabPair.flow.kernelProbability b y.time hb y.point)
        (X.slabPair.flow.kernelProbability b z.time hb' z.point) ≤
      riemannianEDistOf (X.S.base.metric (X.T + (y.time : ℝ))) p p' := by
  obtain ⟨ty, py⟩ := y
  obtain ⟨tz, pz⟩ := z
  change ty = tz at h
  subst h
  subst hp hp'
  refine (wassersteinOnePrimal_kernel_le_edist _ b ty hb py pz).trans (le_of_eq ?_)
  rw [← spatial_shiftMetric_eq]
  rfl

variable (E) in
/-- **Child (same-slice closeness of the images).** In the situation of the dense statement, for
glued maps `D` along the whole sequence, `x ∈ ℛ*` and `ε > 0`, there is a neighbourhood `V` of
`x` in the natural topology such that any two points `q, q' ∈ V ∩ ℛ*` at a common time have
images `ψ_k q, ψ_k q'` eventually within `ε` in `g_k(T_k + t(q))`.

*Why true.* `ℛ*` lies in the regular part (`D.star_subset_regular`) and a regular chart `c`
around `x` is an open embedding into the natural topology (`RegularChart.isOpenEmbedding`).
Take `V` the image of `B × (t(x) - η, t(x) + η)` with `B` a small convex closed ball of a chart
`c'` of `c`, so that its closure `K` is a compact subset of `ℛ*`. For `q = c(y, σ)` and
`q' = c(y', σ)` in `V`, the chart segment from `y` to `y'` lies in `B`, so
`d_{g_k(T_k + σ)}(ψ_k q, ψ_k q')` is at most the `g_k(T_k + σ)`-length of `ψ_k ∘ c` along it,
i.e. the integral of `√(ψ_k^* g_k(T_k + σ))(ẏ, ẏ)`. By `joint_metric` on the compact
`{σ} × B × S × S` the coefficients converge uniformly to those of `g^∞_σ`, so the length is
eventually at most `2 × (g^∞_σ`-length of the segment`) ≤ 2 Λ diam B`, with `Λ` a bound for
`g^∞` on `K`; `B` small gives `ε`. -/
def LimitRowWholePrimeDenseSpatialSliceStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id),
        ∀ x ∈ limitRowStar Z φ R C M a hI hIn hcompat, ∀ ε : ℝ≥0∞, 0 < ε →
          ∃ V ∈ 𝓝 x, ∀ q ∈ V, q ∈ limitRowStar Z φ R C M a hI hIn hcompat →
            ∀ q' ∈ V, q' ∈ limitRowStar Z φ R C M a hI hIn hcompat →
            (q'.time : ℝ) = q.time →
            ∀ᶠ k in atTop, riemannianEDistOf ((Z (φ k)).S.base.metric ((Z (φ k)).T + q.time))
              (D.map k q) (D.map k q') ≤ ε

variable (E) in
/-- **Child (worldline closeness of the images).** In the situation of the dense statement,
for glued maps `D` along the whole sequence, `x ∈ ℛ*`, `ε > 0` and a neighbourhood `V` of `x`
in the natural topology, there is `δ > 0` such that every time `τ` with `|τ - t(x)| < δ` carries
a point `x' ∈ V ∩ ℛ*` with `t(x') = τ` whose image is eventually within `ε` of `ψ_k x` in
`g_k(T_k + τ)`.

*Why true.* Take `x' = c(y_x, τ)` for a regular chart `c` with `x = c(y_x, t(x))`; for `τ` close
to `t(x)` it lies in `V ∩ ℛ*` (`ℛ*` is open, `c` is continuous into the natural topology). The
curve `σ ↦ ψ_k c(y_x, σ)` between `t(x)` and `τ` joins `ψ_k x` to `ψ_k x'`. By `time_vector` on
a compact chart neighbourhood `K ⊆ ℛ*`, `g_k(T_k + σ)(∂_σ ψ_k, dψ_k v) → 0` uniformly, and by
`joint_metric` `dψ_k` is eventually a uniform quasi-isometry onto the tangent spaces (equal
dimension, `D.dim_eq`), so `|∂_σ ψ_k|_{g_k(T_k + σ)} → 0` uniformly. By `radius_lower` on `K`
the two-sided curvature radius at `(ψ_k c(y_x, σ), T_k + σ)` is eventually `≥ r`, so
`|Ric| ≤ C r⁻²` there for times within `r²`, and `g_k(T_k + τ) ≤ e^{2C r⁻² |τ - σ|} g_k(T_k + σ)`
at that point; hence the `g_k(T_k + τ)`-length of the curve tends to `0`.

*Strength.* The statement is weaker than "nearly static worldlines": `δ` depends on `ε` and `V`,
and `x'` is any point of `V ∩ ℛ*` at time `τ`, so a family of worldlines drifting at bounded speed
also satisfies it. The argument above proves more; consumers may use only the stated form. -/
def LimitRowWholePrimeDenseSpatialWorldlineStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id),
        ∀ x ∈ limitRowStar Z φ R C M a hI hIn hcompat, ∀ ε : ℝ≥0∞, 0 < ε →
          ∀ V ∈ 𝓝 x, ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, |τ - x.time| < δ →
            ∃ x' ∈ V, x' ∈ limitRowStar Z φ R C M a hI hIn hcompat ∧ (x'.time : ℝ) = τ ∧
              ∀ᶠ k in atTop, riemannianEDistOf ((Z (φ k)).S.base.metric ((Z (φ k)).T + τ))
                (D.map k x') (D.map k x) ≤ ε

/-- Eventually the fixed slab time of a time of `ℛ*` is that time. -/
theorem eventually_lrwspTime_eq {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) {a t : ℝ}
    {M : ℕ} (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a) (ht : t ∈ Ioo a 0) :
    ∀ᶠ k in atTop, lrwspTime Z φ t k = t := by
  filter_upwards [eventually_ge_atTop M] with k hk
  have h1 := hlt (k - M)
  rw [Nat.sub_add_cancel hk] at h1
  unfold lrwspTime
  split_ifs with h
  · rfl
  · exact absurd ⟨by linarith [ht.1], ht.2⟩ h

/-- **The spatial closeness of the images, over two children.** `W₁`-contraction reduces the
kernel bound to the distance `d_{g_k(T_k + t(q))}(ψ_k q, ψ_k x)`; it is at most
`d(ψ_k q, ψ_k x') + d(ψ_k x', ψ_k x)` with `x'` the worldline point at time `t(q)`. -/
theorem limitRowWholePrimeDenseSpatial_of_children
    (hS : LimitRowWholePrimeDenseSpatialSliceStatement.{u} E)
    (hW : LimitRowWholePrimeDenseSpatialWorldlineStatement.{u} E) :
    LimitRowWholePrimeDenseSpatialStatement.{u} E := by
  intro _ Y Z htol φ R C hZ a M hlt hset hI hIn hcompat D x hx ε hε
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨V, hV, hVS⟩ := hS Y Z htol φ R C hZ a M hlt hset hI hIn hcompat D x hx (ε / 2) hε2
  obtain ⟨δ, hδ, hδW⟩ := hW Y Z htol φ R C hZ a M hlt hset hI hIn hcompat D x hx (ε / 2) hε2
    V hV
  have hT : {q : R.flow.SpaceTime | |(q.time : ℝ) - x.time| < δ} ∈ 𝓝 x := by
    have hc : Continuous (fun q : R.flow.SpaceTime => (q.time : ℝ)) :=
      MetricFlow.continuous_time R.flow
    have hopen : IsOpen {q : R.flow.SpaceTime | |(q.time : ℝ) - x.time| < δ} :=
      isOpen_lt ((hc.sub continuous_const).abs) continuous_const
    exact hopen.mem_nhds (by simpa using hδ)
  refine ⟨V ∩ {q : R.flow.SpaceTime | |(q.time : ℝ) - x.time| < δ}, inter_mem hV hT, ?_⟩
  rintro q ⟨hqV, hqT⟩ hq
  obtain ⟨x', hx'V, hx', hx't, hev⟩ := hδW q.time hqT
  obtain ⟨hsw, -⟩ := id hq
  filter_upwards [hVS q hqV hq x' hx'V hx' hx't, hev, eventually_lrwspTime_eq Z φ hlt hsw]
    with k hk1 hk2 hk3 y z hy hyz hyq hzx b hb hb'
  refine (limitRow_slabPair_wassersteinOnePrimal_le (Z (φ k)) y z hyz b hb hb' _ _ hyq
    hzx).trans ?_
  rw [hy, hk3]
  calc riemannianEDistOf ((Z (φ k)).S.base.metric ((Z (φ k)).T + q.time)) (D.map k q) (D.map k x)
      ≤ riemannianEDistOf ((Z (φ k)).S.base.metric ((Z (φ k)).T + q.time)) (D.map k q)
          (D.map k x') +
        riemannianEDistOf ((Z (φ k)).S.base.metric ((Z (φ k)).T + q.time)) (D.map k x')
          (D.map k x) := riemannianEDistOf_triangle _ _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hk1 hk2
    _ = ε := ENNReal.add_halves ε

end RicciFlow.Bamler.Structure
