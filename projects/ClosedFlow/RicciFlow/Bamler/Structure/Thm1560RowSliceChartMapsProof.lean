/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowSliceChartTransferSplit
import RicciFlow.Bamler.Structure.Thm1560RowSliceChartNbhdProof
import RicciFlow.Bamler.Structure.Thm1560LimitCutoffNoLem1527
import DifferentialGeometry.Geometry.Comparison.OpenEmbeddingBallCapture
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Metric.Distance.MetricLocality

/-! # Child B of the row-slice chart transfer over one convergence-maps child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm` (h), l.4862–4864,
with Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.31 (journal Theorem 9.21).

`Thm1560RowSliceChartMapsStatement` (child B, `Thm1560RowSliceChartTransferSplit.lean`) is
proved here (`thm1560RowSliceChartMaps_of_convergenceMaps`) over one Bamler-specific child:

* `Thm1560RowSliceChartConvergenceMapsStatement` (**open child**, Theorem 9.31 (a), (c)): with
  the binders of child B, an open `U ⊇ K` of the chart carrier and continuous maps `f k` from
  the carrier to the rows which, for every `δ > 0`, are eventually injective local
  diffeomorphisms on `U` with `(1 + δ)⁻² g'_t ≤ f_k^* g_{𝔱aₖ} ≤ (1 + δ)² g'_t` on `U`, and with
  `d_{𝔱aₖ}(f_k(y₀), aₖ) → 0`.

Proved here, generically (any two Riemannian manifolds):

* `locallyLipschitz_of_metric_upper_on_opens` (the Lipschitz field): an injective local
  diffeomorphism on an open `U` with `f^* g ≤ L² h` is locally `L`-Lipschitz at points of `U`;
* `ball_subset_image_of_metric_lower_center` (the nest field): if moreover `h ≤ L² f^* g` on
  `U`, the closed `h`-ball `B̄(y₀, R)` lies in a compact `K ⊆ U`, and `d(f y₀, a) < η` with
  `ρ + η ≤ R / L`, then `B_g(a, ρ) ⊆ f(K)` (curve lifting,
  `ball_subset_image_of_metric_lower_on_opens`).

`thm1560RowBallChartTransfer_of_convergenceMaps` and `thm1560LimitCutoff'_of_convergenceMaps`
compose the result with the proved child A and the downstream assemblies.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Function MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Metric
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped ENNReal Topology Manifold ContDiff
universe u uE

namespace RicciFlow.Bamler.Structure

section Generic

variable {F F' H H' M N : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ F H} {J : ModelWithCorners ℝ F' H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

omit [T2Space M] in
/-- **Local Lipschitz bound from an upper metric bound.** If `f` restricted to an open `U` is
an injective local diffeomorphism with `f^* g ≤ L² h` on `U`, then at every point `p ∈ U` there
is a neighbourhood `V` on which `d_g(f y, f z) ≤ L d_h(y, z)`: take `B̄_h(p, r) ⊆ U` and
`V = int B̄_h(p, r/4)`; for `y, z ∈ V`, `B̄_h(y, 3r/4) ⊆ U` and `d_h(y, z) ≤ r/2 < 3r/4`. -/
theorem locallyLipschitz_of_metric_upper_on_opens (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (U : TopologicalSpace.Opens N) (f : N → M)
    (hf : IsLocalDiffeomorph J I ∞ (fun x : U => f x.1))
    (hinj : Injective (fun x : U => f x.1)) {L : ℝ} (hL : 0 < L)
    (hupper : ∀ x : U, ∀ v : TangentSpace J x,
      g.inner (f x.1) (mfderiv J I (fun x : U => f x.1) x v)
          (mfderiv J I (fun x : U => f x.1) x v) ≤ L ^ 2 * h.inner x.1 v v)
    {p : N} (hp : p ∈ U) :
    ∃ V ∈ 𝓝 p, ∀ y ∈ V, ∀ z ∈ V,
      riemannianEDistOf g (f y) (f z) ≤ ENNReal.ofReal L * riemannianEDistOf h y z := by
  obtain ⟨r, hr, hsub⟩ :=
    exists_pos_riemannianClosedBallOf_subset_of_mem_nhds h p (U.isOpen.mem_nhds hp)
  refine ⟨interior (riemannianClosedBallOf h p (r / 4)),
    isOpen_interior.mem_nhds (mem_interior_riemannianClosedBallOf h p (by positivity)), ?_⟩
  intro y hy z hz
  have hy' : y ∈ riemannianClosedBallOf h p (r / 4) := interior_subset hy
  have hz' : z ∈ riemannianClosedBallOf h p (r / 4) := interior_subset hz
  have hyU : y ∈ U := hsub (riemannianClosedBallOf_mono h p (by linarith) hy')
  have hzU : z ∈ U := hsub (riemannianClosedBallOf_mono h p (by linarith) hz')
  have hsource : riemannianClosedBallOf h y (3 * r / 4) ⊆ U :=
    (riemannianClosedBallOf_subset_of_add_radius_le h (by positivity) (by positivity)
      (by linarith) hy').trans hsub
  have hyz : riemannianEDistOf h y z < ENNReal.ofReal (3 * r / 4) := by
    have hy'' : riemannianEDistOf h p y ≤ ENNReal.ofReal (r / 4) := hy'
    have hz'' : riemannianEDistOf h p z ≤ ENNReal.ofReal (r / 4) := hz'
    calc riemannianEDistOf h y z ≤ riemannianEDistOf h y p + riemannianEDistOf h p z :=
          riemannianEDistOf_triangle h y p z
      _ ≤ ENNReal.ofReal (r / 4) + ENNReal.ofReal (r / 4) := by
          rw [riemannianEDistOf_comm h y p]
          exact add_le_add hy'' hz''
      _ = ENNReal.ofReal (r / 4 + r / 4) := (ENNReal.ofReal_add (by positivity)
          (by positivity)).symm
      _ < ENNReal.ofReal (3 * r / 4) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
          (by linarith)
  exact edistOf_map_le_of_metric_upper_on_opens g h U (fun x : U => f x.1) hf hinj
    ⟨y, hyU⟩ ⟨z, hzU⟩ (by positivity) hL hsource (fun x _ v => hupper x v) hyz

/-- **Ball capture about a nearby centre from a lower metric bound.** If `f` restricted to an
open `U` is an injective local diffeomorphism with `h ≤ L² f^* g` on `U`, the closed `h`-ball
`B̄(y₀, R)` lies in a compact `K ⊆ U`, and `d_g(f y₀, a) < η` with `ρ + η ≤ R / L`, then
`B_g(a, ρ) ⊆ B_g(f y₀, R / L) ⊆ f(B̄(y₀, R)) ⊆ f(K)`. -/
theorem ball_subset_image_of_metric_lower_center (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric J N) (U : TopologicalSpace.Opens N) (f : N → M)
    (hf : IsLocalDiffeomorph J I ∞ (fun x : U => f x.1))
    (hinj : Injective (fun x : U => f x.1)) {K : Set N} (hK : IsCompact K) (hKU : K ⊆ U)
    {y₀ : N} {R L ρ η : ℝ} (hR : 0 < R) (hL : 0 < L) (hρ : 0 ≤ ρ)
    (hball : riemannianClosedBallOf h y₀ R ⊆ K)
    (hlower : ∀ x : U, ∀ v : TangentSpace J x,
      h.inner x.1 v v ≤ L ^ 2 * g.inner (f x.1) (mfderiv J I (fun x : U => f x.1) x v)
        (mfderiv J I (fun x : U => f x.1) x v))
    (hRL : ρ + η ≤ R / L) {a : M} (ha : riemannianEDistOf g (f y₀) a < ENNReal.ofReal η) :
    riemannianBallOf g a ρ ⊆ f '' K := by
  have hy₀ : y₀ ∈ riemannianClosedBallOf h y₀ R := by
    change riemannianEDistOf h y₀ y₀ ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact zero_le
  have hy₀U : y₀ ∈ U := hKU (hball hy₀)
  have hcpt : IsCompact (riemannianClosedBallOf h y₀ R) :=
    hK.of_isClosed_subset (isClosed_riemannianClosedBallOf h y₀ R) hball
  have hcap := ball_subset_image_of_metric_lower_on_opens g h U (fun x : U => f x.1) hf hinj
    ⟨y₀, hy₀U⟩ hR hL hcpt (hball.trans hKU) (fun x _ v => hlower x v)
  have hη : 0 < η := ENNReal.ofReal_pos.1 (zero_le.trans_lt ha)
  intro x hx
  have hx' : x ∈ riemannianBallOf g (f y₀) (R / L) := by
    have hx₀ : riemannianEDistOf g a x < ENNReal.ofReal ρ := hx
    change riemannianEDistOf g (f y₀) x < ENNReal.ofReal (R / L)
    calc riemannianEDistOf g (f y₀) x ≤ riemannianEDistOf g (f y₀) a + riemannianEDistOf g a x :=
          riemannianEDistOf_triangle g (f y₀) a x
      _ < ENNReal.ofReal η + ENNReal.ofReal ρ := ENNReal.add_lt_add ha hx₀
      _ = ENNReal.ofReal (η + ρ) := (ENNReal.ofReal_add hη.le hρ).symm
      _ ≤ ENNReal.ofReal (R / L) := ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨q, hq, hfq⟩ := hcap hx'
  exact ⟨q.1, hball hq, hfq⟩

end Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child B1: convergence maps on a neighbourhood of `K`** (Bamler II, Theorem 9.31 (a), (c),
with `ℛ ⊆ ℛ*`). With the binders of `Thm1560RowSliceChartMapsStatement`: there are an open
`U ⊇ K` of the chart carrier and continuous maps `f k` from the carrier to the rows such that,
for every `δ > 0`, eventually `f k` is an injective local diffeomorphism on `U` with
`f_k^* g_{𝔱aₖ} ≤ (1 + δ)² g'_t` and `g'_t ≤ (1 + δ)² f_k^* g_{𝔱aₖ}` on `U`; and
`d_{g_{𝔱aₖ}}(f_k(y₀), aₖ) → 0`.

*Why true.* Fix `ε' ∈ (0, ε]` with `t + ε' < 0`, a window `w < t - ε'` with its `Setting`
(`IsLimitRowSlabLimit.exists_setting_restrict`) and the glued maps `ψₖ = D.map` of Theorem 9.31
along the whole sequence tied to `C` (`limitRowSpacetimeWholeSequence'`). The slab
`c(carrier × [t - ε', t + ε'])` lies in the compact `Q ∩ {𝔱 ∈ [t - ε', t + ε']} ⊆ ℛ ⊆ ℛ*`
(`limitRowRegularStar`), so it lies in `U_k` eventually (`D.exhausts`). Let `U` be a relatively
compact open neighbourhood of `K` and `f k (y) = ψₖ(c(y, 𝔱aₖ))` once `𝔱aₖ ∈ [t - ε', t + ε']`
(a constant map before). `f k` is smooth (`D.slice_smooth`) and injective (`D.injOn`, `c`
injective); `f_k^* g_{𝔱aₖ} → g'_t` uniformly on `Ū` by `D.joint_metric` on the compact
`c(Ū × [t - ε', t + ε'])` and the continuity of `s ↦ g'_s`, which gives both bounds, hence an
injective differential, hence (equal dimensions, `D.dim_eq`) a local diffeomorphism. The centre:
`aₖ → q = c(y₀, t) ∈ ℛ*` within `C` gives, by Theorem 9.31(c) ("only if"), `aₖ = ψₖ(c(yₖ, 𝔱aₖ))`
with `yₖ → y₀`, so `d(f_k(y₀), aₖ) ≤ (1 + δ) d_{g'_t}(y₀, yₖ) → 0`.

*Refute verdict.* Not vacuous (static flat rows, `ψₖ` the identity coordinates). `ρ`, `ρ₁` do
not enter. `aₖ → q` is the only link between `f` and `aₖ`, and is used only through the centre
clause. Junk values: `f k` for small `k` is unconstrained. `U` is chosen before `δ`, `f` before
`δ` and `k`. The centre clause at varying times `𝔱aₖ → t` is Theorem 9.31(c) itself; the
library's `limitRowConvergeImageClose` covers only constant times, so this is the main
mathematical content of the child. -/
def Thm1560RowSliceChartConvergenceMapsStatement : Prop :=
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
      ∀ (t : ℝ), t < 0 →
      ∀ q : R.flow.regularPart, q ∈ (thm1560Spacetime R.flow hI hIn hcompat).slice t →
      ∀ a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime, LimitRowPointConverges C q.val a →
      ∀ (ρ : ℝ) (c : R.flow.RegularChart) (ht : t ∈ c.times) (ε : ℝ), 0 < ε →
        Icc (t - ε) (t + ε) ⊆ c.times →
      ∀ Q : Set R.flow.SpaceTime, IsCompact Q → Q ⊆ R.flow.regularPart →
        (∀ (y : c.Carrier) (s : c.times), (s : ℝ) ∈ Icc (t - ε) (t + ε) →
          c.toSpaceTime (y, s) ∈ Q) →
      ∀ y₀ : c.Carrier, c.toSpaceTime (y₀, ⟨t, ht⟩) = q.val →
      ∀ ρ₁ : ℝ, ρ < ρ₁ → ∀ K : Set c.Carrier, IsCompact K →
        {y | riemannianEDistOf (c.metric t) y₀ y ≤ ENNReal.ofReal ρ₁} ⊆ K →
        ∃ U : TopologicalSpace.Opens c.Carrier, K ⊆ U ∧
        ∃ f : ∀ k, C(c.Carrier, (Z (φ k)).M),
          (∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
            IsLocalDiffeomorph (𝓡 c.dim) 𝓘(ℝ, E) ∞ (fun x : U => f k x.1) ∧
            Injective (fun x : U => f k x.1) ∧
            ∀ x : U, ∀ v : TangentSpace (𝓡 c.dim) x,
              ((Z (φ k)).shiftMetric (a k).time).inner (f k x.1)
                  (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun x : U => f k x.1) x v)
                  (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun x : U => f k x.1) x v) ≤
                (1 + δ) ^ 2 * (c.metric t).inner x.1 v v ∧
              (c.metric t).inner x.1 v v ≤ (1 + δ) ^ 2 *
                ((Z (φ k)).shiftMetric (a k).time).inner (f k x.1)
                  (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun x : U => f k x.1) x v)
                  (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun x : U => f k x.1) x v)) ∧
          ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
            riemannianEDistOf ((Z (φ k)).shiftMetric (a k).time) (f k y₀) (a k).point.val <
              ENNReal.ofReal r

/-- **Child B over the convergence-maps child.** The Lipschitz field is
`locallyLipschitz_of_metric_upper_on_opens` with `L = 1 + δ`; the nest field is empty for
`ρ ≤ 0`, and for `ρ > 0` it is `ball_subset_image_of_metric_lower_center` with `R = ρ₁`,
`η = (ρ₁ - ρ) / 2` and `1 + δ = ρ₁ / (ρ + η)`. -/
theorem thm1560RowSliceChartMaps_of_convergenceMaps
    (hB1 : Thm1560RowSliceChartConvergenceMapsStatement.{u} E) :
    Thm1560RowSliceChartMapsStatement.{u} E := by
  intro hstar _ Y Z hlim φ R C hZ hI hIn hcompat t ht q hq a ha ρ c hct ε hε hIcc Q hQ hQreg
    hQc y₀ hy₀ ρ₁ hρ₁ K hK hball
  obtain ⟨U, hKU, f, hmet, hcen⟩ := hB1 hstar Y Z hlim φ R C hZ hI hIn hcompat t ht q hq a ha
    ρ c hct ε hε hIcc Q hQ hQreg hQc y₀ hy₀ ρ₁ hρ₁ K hK hball
  refine ⟨f, fun δ hδ => ?_, ?_⟩
  · filter_upwards [hmet δ hδ] with k hk
    intro p hp
    exact locallyLipschitz_of_metric_upper_on_opens _ (c.metric t) U (f k) hk.1 hk.2.1
      (by positivity) (fun x v => (hk.2.2 x v).1) (hKU hp)
  · rcases le_or_gt ρ 0 with hρ | hρ
    · refine Eventually.of_forall fun k x hx => ?_
      have hx' : riemannianEDistOf ((Z (φ k)).shiftMetric (a k).time) (a k).point.val x <
          ENNReal.ofReal ρ := hx
      rw [ENNReal.ofReal_eq_zero.2 hρ] at hx'
      exact absurd hx' (not_lt_zero)
    · set η : ℝ := (ρ₁ - ρ) / 2 with hη_def
      have hη : 0 < η := by rw [hη_def]; linarith
      have hρη : 0 < ρ + η := by linarith
      have hlt : ρ + η < ρ₁ := by rw [hη_def]; linarith
      set δ : ℝ := ρ₁ / (ρ + η) - 1 with hδ_def
      have hδ : 0 < δ := by
        rw [hδ_def, sub_pos]
        exact (one_lt_div hρη).2 hlt
      have hLδ : 1 + δ = ρ₁ / (ρ + η) := by rw [hδ_def]; ring
      have hρ₁ : 0 < ρ₁ := by linarith
      have hRL : ρ + η ≤ ρ₁ / (1 + δ) := by
        rw [hLδ, div_div_eq_mul_div, mul_div_cancel_left₀ _ hρ₁.ne']
      filter_upwards [hmet δ hδ, hcen η hη] with k hk hc
      exact ball_subset_image_of_metric_lower_center _ (c.metric t) U (f k) hk.1 hk.2.1 hK hKU
        hρ₁ (by positivity) hρ.le hball (fun x v => (hk.2.2 x v).2) hRL hc

/-- **The row-ball chart transfer over the convergence-maps child**: child A is proved
(`thm1560RowSliceChartNbhd`), child B is `thm1560RowSliceChartMaps_of_convergenceMaps`. -/
theorem thm1560RowBallChartTransfer_of_convergenceMaps
    (hB1 : Thm1560RowSliceChartConvergenceMapsStatement.{u} E) :
    Thm1560RowBallChartTransferStatement.{u} E :=
  thm1560RowBallChartTransfer_of_slice
    (thm1560RowSliceChartTransfer_of_children thm1560RowSliceChartNbhd
      (thm1560RowSliceChartMaps_of_convergenceMaps hB1))

/-- **`Thm1560LimitCutoffStatement' E n 2` over the convergence-maps child.** -/
theorem thm1560LimitCutoff'_of_convergenceMaps {n : ℕ}
    (hB1 : Thm1560RowSliceChartConvergenceMapsStatement.{u} E) :
    Thm1560LimitCutoffStatement'.{u} E n 2 :=
  thm1560LimitCutoff'_of_chartTransfer (thm1560RowBallChartTransfer_of_convergenceMaps hB1)

end RicciFlow.Bamler.Structure
