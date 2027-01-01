/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowWorldlineTransportChildren
import RicciFlow.Bamler.Structure.RowSliceGoodPointsFloorRoute
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsTimeShift
import RicciFlow.Bamler.Structure.LimitRowWholePrimeDenseSpatialWorldline
import RicciFlow.Bamler.Regularity.CurvatureRadiusSpatial
import RicciFlow.Geometry.Flow.RicciFlow.LocalDistortion

/-! # Closeness to the image worldline, over two children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21: (b) `ψ_k^* ∂_t → ∂_t`; `radius_lower`).

`limitRowImageWorldlineClose_of_children` proves the frozen
`LimitRowImageWorldlineCloseStatement` (`LimitRowWorldlineTransportChildren.lean`) from two
children with the same binders, and one proved analytic step:

* `LimitRowImageWorldlineStaticStatement` (**(a), the image worldline is nearly static**):
  `sup_{s ∈ [t', t]} d_{g_k(T_k + s)}(ψ_k c(q, s), ψ_k c(q, t)) → 0`;
* `LimitRowImageWorldlineFloorStatement` (**(c), a curvature-radius floor along the static
  worldline** of `ψ_k c(q, t)` over `[T_k + t', T_k + t]`, uniformly in large `k`);
* `staticDistortion_of_curvatureRadius_floor` (**(b), proved**): along a static worldline with
  `r_Rm ≥ ρ` on `[a, b]`, `d_a(p, y) ≤ e^{K (b - a)} d_b(p, y)` with `K = 4 n² ρ⁻²` for
  `d_b(p, y) < (ρ / 4) e^{-K (b - a)}` (local metric comparison of
  `metric_inner_le_exp_of_local_ricci_norm` on balls of radius `ρ / 4`, iterated in time steps
  `(ρ / 2)²`).

*Assembly.* `d_{t'}(ψ c(q, t'), x_n) ≤ d_{t'}(ψ c(q, t'), ψ c(q, t)) + d_{t'}(ψ c(q, t), x_n)`;
the first term is small by (a) at `s = t'`, the second by (b) on the row, with the floor (c), from
the hypothesis at the time `t`.
Child (c) is moreover proved over child (a) (`limitRowImageWorldlineFloor_of_static`): the radius
floor `limitRowGlueRadiusFloorClosed` on the compact worldline segment, moved to the static point
by (a) and `curvatureRadius_le_add_riemannianEDistOf`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (b) Static distortion under a curvature-radius floor -/

section Distortion

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] {D : RealTimeInterval}

/-- One step of the static distortion: a floor `r_Rm(p, s₁) ≥ ρ` and `0 ≤ σ ≤ (ρ / 2)²` give
`d_{s₁ - σ}(p, y) ≤ e^{K σ} d_{s₁}(p, y)` for `d_{s₁}(p, y) < ρ / 4`, `K = 4 n² ρ⁻²`. -/
theorem staticDistortion_step (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D)
    (hS : IsSolutionOn S) {ρ s₁ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 ≤ σ) (hσρ : σ ≤ (ρ / 2) ^ 2)
    (hslab : Icc (s₁ - σ) s₁ ⊆ D.carrier) (hreg : Ioo (s₁ - σ) s₁ ⊆ D.regular) (p y : N)
    (hfloor : ENNReal.ofReal ρ ≤ curvatureRadius S p s₁)
    (hy : riemannianEDistOf (S.base.metric s₁) p y < ENNReal.ofReal (ρ / 4)) :
    riemannianEDistOf (S.base.metric (s₁ - σ)) p y ≤
      ENNReal.ofReal (Real.exp (4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 * σ)) *
        riemannianEDistOf (S.base.metric s₁) p y := by
  set Kc : ℝ := 4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 with hKc
  have hrad : IsCurvatureRadius S p s₁ (ρ / 2) :=
    isCurvatureRadius_of_lt S (half_pos hρ)
      (((ENNReal.ofReal_lt_ofReal_iff hρ).2 (half_lt_self hρ)).trans_le hfloor)
  have hRic : ∀ r ∈ Icc (s₁ - σ) s₁, ∀ z ∈ riemannianClosedBallOf (S.base.metric s₁) p (ρ / 4),
      Real.sqrt (normSq0S (S.base.metric r) z 2 (S.ricciAt r z)) ≤ Kc := by
    intro r hr z hz
    have hz' : riemannianEDistOf (S.base.metric s₁) p z < ENNReal.ofReal (ρ / 2) :=
      lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff (half_pos hρ)).2 (by linarith))
    have hst : |r - s₁| ≤ (ρ / 2) ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [hr.1, hr.2]
    exact floorRoute_sqrt_ricci_le S hrad (hslab hr) hst hz'
  have hupper : ∀ z ∈ riemannianClosedBallOf (S.base.metric s₁) p (ρ / 4),
      ∀ v : TangentSpace 𝓘(ℝ, E) z, (S.base.metric (s₁ - σ)).inner z v v ≤
        Real.exp (Kc * σ) ^ 2 * (S.base.metric s₁).inner z v v := by
    intro z hz v
    have h := metric_inner_le_exp_of_local_ricci_norm S hS hslab hreg hRic
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ hz v
    have he : Real.exp (2 * Kc * |s₁ - σ - s₁|) = Real.exp (Kc * σ) ^ 2 := by
      rw [← Real.exp_nat_mul, show s₁ - σ - s₁ = -σ by ring, abs_neg, abs_of_nonneg hσ]
      push_cast
      ring_nf
    rwa [he] at h
  exact riemannianEDistOf_le_of_metric_upper_on_closedBall (S.base.metric (s₁ - σ))
    (S.base.metric s₁) p y (by positivity) (Real.exp_pos _) hupper hy

/-- `e^A · e^B = e^{A + B}` in `ℝ≥0∞`. -/
private theorem ofReal_exp_mul_ofReal_exp (A B : ℝ) :
    ENNReal.ofReal (Real.exp A) * ENNReal.ofReal (Real.exp B) =
      ENNReal.ofReal (Real.exp (A + B)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

/-- The static distortion in `m` steps of length at most `(ρ / 2)²`. -/
theorem staticDistortion_of_floor_steps (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D)
    (hS : IsSolutionOn S) {ρ : ℝ} (hρ : 0 < ρ) (p y : N) :
    ∀ (m : ℕ) {a b : ℝ}, a ≤ b → b - a ≤ m * (ρ / 2) ^ 2 → Icc a b ⊆ D.carrier →
      Ioo a b ⊆ D.regular → (∀ s ∈ Icc a b, ENNReal.ofReal ρ ≤ curvatureRadius S p s) →
      riemannianEDistOf (S.base.metric b) p y <
        ENNReal.ofReal (ρ / 4 * Real.exp (-(4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 *
          (b - a)))) →
      riemannianEDistOf (S.base.metric a) p y ≤
        ENNReal.ofReal (Real.exp (4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 * (b - a))) *
          riemannianEDistOf (S.base.metric b) p y := by
  set Kc : ℝ := 4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hsmall : ∀ {a b : ℝ}, a ≤ b → ρ / 4 * Real.exp (-(Kc * (b - a))) ≤ ρ / 4 := by
    intro a b hab
    have h1 : Real.exp (-(Kc * (b - a))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ Kc * (b - a) := mul_nonneg hKc0 (by linarith)
      linarith
    nlinarith
  intro m
  induction m with
  | zero =>
    intro a b hab hba _ _ _ _
    have heq : b = a := by push_cast at hba; linarith
    subst heq
    simp
  | succ m ih =>
    intro a b hab hba hslab hreg hfl hy
    have hy4 : riemannianEDistOf (S.base.metric b) p y < ENNReal.ofReal (ρ / 4) :=
      hy.trans_le (ENNReal.ofReal_le_ofReal (hsmall hab))
    by_cases hshort : b - a ≤ (ρ / 2) ^ 2
    · have h := staticDistortion_step S hS hρ (by linarith) hshort
        (by rw [show b - (b - a) = a by ring]; exact hslab)
        (by rw [show b - (b - a) = a by ring]; exact hreg) p y (hfl b ⟨hab, le_rfl⟩) hy4
      rwa [show b - (b - a) = a by ring] at h
    · replace hshort := not_le.1 hshort
      set h₀ : ℝ := (ρ / 2) ^ 2 with hh₀
      have hh₀0 : 0 ≤ h₀ := by positivity
      set s : ℝ := b - h₀ with hs
      have has : a ≤ s := by linarith
      have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc has le_rfl
      have hstep := staticDistortion_step S hS hρ hh₀0 le_rfl (hsub.trans hslab)
        ((Ioo_subset_Ioo has le_rfl).trans hreg) p y (hfl b ⟨hab, le_rfl⟩) hy4
      have hys : riemannianEDistOf (S.base.metric s) p y <
          ENNReal.ofReal (ρ / 4 * Real.exp (-(Kc * (s - a)))) := by
        refine hstep.trans_lt ?_
        calc ENNReal.ofReal (Real.exp (Kc * h₀)) * riemannianEDistOf (S.base.metric b) p y
            < ENNReal.ofReal (Real.exp (Kc * h₀)) *
                ENNReal.ofReal (ρ / 4 * Real.exp (-(Kc * (b - a)))) :=
              ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
                ENNReal.ofReal_ne_top hy
          _ = ENNReal.ofReal (ρ / 4 * Real.exp (-(Kc * (s - a)))) := by
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
              congr 1
              rw [mul_left_comm, ← Real.exp_add]
              congr 2
              rw [hs]
              ring
      have hih := ih has (by push_cast at hba; rw [hs]; linarith)
        ((Icc_subset_Icc le_rfl (by linarith)).trans hslab)
        ((Ioo_subset_Ioo le_rfl (by linarith)).trans hreg)
        (fun r hr => hfl r ⟨hr.1, by linarith [hr.2]⟩) hys
      calc riemannianEDistOf (S.base.metric a) p y
          ≤ ENNReal.ofReal (Real.exp (Kc * (s - a))) * riemannianEDistOf (S.base.metric s) p y :=
            hih
        _ ≤ ENNReal.ofReal (Real.exp (Kc * (s - a))) *
              (ENNReal.ofReal (Real.exp (Kc * h₀)) * riemannianEDistOf (S.base.metric b) p y) :=
            by gcongr
        _ = ENNReal.ofReal (Real.exp (Kc * (b - a))) *
              riemannianEDistOf (S.base.metric b) p y := by
            rw [← mul_assoc, ofReal_exp_mul_ofReal_exp]
            congr 3
            rw [hs]
            ring

/-- **(b) Static distortion under a curvature-radius floor (proved).** Along a static worldline
`p` with `r_Rm(p, s) ≥ ρ` for `s ∈ [a, b]`, with `K = 4 n² ρ⁻²`, every `y` with
`d_b(p, y) < (ρ / 4) e^{-K (b - a)}` has `d_a(p, y) ≤ e^{K (b - a)} d_b(p, y)`. -/
theorem staticDistortion_of_curvatureRadius_floor (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D)
    (hS : IsSolutionOn S) {ρ a b : ℝ} (hρ : 0 < ρ) (hab : a ≤ b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular) (p y : N)
    (hfl : ∀ s ∈ Icc a b, ENNReal.ofReal ρ ≤ curvatureRadius S p s)
    (hy : riemannianEDistOf (S.base.metric b) p y <
      ENNReal.ofReal (ρ / 4 * Real.exp (-(4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 *
        (b - a))))) :
    riemannianEDistOf (S.base.metric a) p y ≤
      ENNReal.ofReal (Real.exp (4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 * (b - a))) *
        riemannianEDistOf (S.base.metric b) p y := by
  obtain ⟨m, hm⟩ := exists_nat_ge ((b - a) / (ρ / 2) ^ 2)
  have hpos : 0 < (ρ / 2) ^ 2 := by positivity
  exact staticDistortion_of_floor_steps S hS hρ p y m hab
    ((div_le_iff₀ hpos).1 hm) hslab hreg hfl hy

end Distortion

/-! ## The two children -/

variable (E) in
/-- **Child (a): the image worldline is nearly static** (Bamler II Theorem 9.31(b), journal
9.21(b): `ψ_k^* ∂_t → ∂_t`). In the window setting of `LimitRowImageWorldlineCloseStatement`,
for glued maps `D` along the whole sequence, a regular chart `c`, `q` and times `t' ≤ t` with
`[t', t]` interior to the chart times and the worldline segment in `ℛ*`:
`sup_{s ∈ [t', t]} d_{g_k(T_k + s)}(ψ_k c(q, s), ψ_k c(q, t)) → 0`.

*Why true (route).* The segment `K = {c(q, s) : s ∈ [t', t]}` is a compact subset of `ℛ*`. By
`time_vector` and `joint_metric` on a compact chart neighbourhood of `K` in `ℛ*`,
`|∂_s ψ_k c(q, s)|_{g_k(T_k + s)} → 0` uniformly on `[t', t]`; by `radius_lower` on `K`,
`r_Rm ≥ r` near `(ψ_k c(q, s), T_k + s)` eventually, so the metrics `g_k(T_k + σ)` are
`e^{C r⁻² |σ - s|}`-comparable near `ψ_k c(q, s)`. With `f_k(s) = d_{g_k(T_k + s)}(ψ_k c(q, s),
ψ_k c(q, t))`, the upper Dini derivative satisfies `|D f_k| ≤ C r⁻² f_k + |∂_s ψ_k|` while
`f_k < r / 2`, and Grönwall from `t` (where `f_k(t) = 0`) gives the claim (continuity argument
for `f_k < r / 2`). The chart worldline field of `limitRowGlueFloorsWorldlineChart` is the
proved local form. Size: 300–450 lines.

*Refute verdict.* It is the special case `x_n = ψ_{κ n} c(q, t)` (with `κ = id`, `s = t'`) of
the frozen statement, made uniform in `s`. Not vacuous (static flat rows, `ψ_k` the identity
coordinates: both sides are `0`). Quantifier order: one `k`-threshold for all `s ∈ [t', t]`; the
sup of a uniformly small derivative over a compact segment, so uniformity is the true content.
Junk values: `D.map k` is total, but `K ⊆ U_k` eventually (`exhausts`). -/
def LimitRowImageWorldlineStaticStatement : Prop :=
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
        (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id)
        (c : R.flow.RegularChart) (q : c.Carrier) (t t' : ℝ) (ht : t ∈ c.times)
        (_ : t' ∈ c.times), t' ≤ t → Icc t' t ⊆ interior c.times →
        (∀ (s : ℝ) (hs : s ∈ c.times), s ∈ Icc t' t →
          c.toSpaceTime (q, ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat) →
        ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop, ∀ (s : ℝ) (hs : s ∈ c.times), s ∈ Icc t' t →
          riemannianEDistOf ((Z (φ k)).S.base.metric ((Z (φ k)).T + s))
            (D.map k (c.toSpaceTime (q, ⟨s, hs⟩))) (D.map k (c.toSpaceTime (q, ⟨t, ht⟩))) <
            ENNReal.ofReal r

variable (E) in
/-- **Child (c): a curvature-radius floor along the static worldline of `ψ_k c(q, t)`**
(Bamler II Theorem 9.31, `radius_lower`). In the setting of child (a), there is `ρ > 0` with
`r_Rm(ψ_k c(q, t), T_k + s) ≥ ρ` for all `s ∈ [t', t]` and all large `k`.

*Why true (route).* By `radius_lower` on the compact segment `K ⊆ ℛ*`
(`LimitRowGlueFloorsCurvature`), eventually `r_Rm(ψ_k c(q, s), T_k + s) ≥ 2ρ` for all
`s ∈ [t', t]`. By child (a), eventually `d_{g_k(T_k + s)}(ψ_k c(q, s), ψ_k c(q, t)) < ρ` for all
such `s`, and the curvature radius is `1`-Lipschitz in space at a fixed time
(`P(y, s; r - d(x, y)) ⊆ P(x, s; r)`), so `r_Rm(ψ_k c(q, t), T_k + s) ≥ ρ`. Size: 100–200 lines
over (a) and the floors.

*Refute verdict.* Not vacuous (static flat rows: `r_Rm = ∞`). Quantifier order: `ρ` before the
`k`-threshold and uniform in `s`; this is exactly what the static distortion (b) consumes along
`[T_k + t', T_k + t]`. The static point `ψ_k c(q, t)` is the true image only at `s = t`; at other
times it is merely close to the image, which is why (a) is needed for the truth of (c).
`curvatureRadius` is `⊤` where the curvature vanishes, which only helps. -/
def LimitRowImageWorldlineFloorStatement : Prop :=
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
        (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id)
        (c : R.flow.RegularChart) (q : c.Carrier) (t t' : ℝ) (ht : t ∈ c.times)
        (_ : t' ∈ c.times), t' ≤ t → Icc t' t ⊆ interior c.times →
        (∀ (s : ℝ) (hs : s ∈ c.times), s ∈ Icc t' t →
          c.toSpaceTime (q, ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat) →
        ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ k in atTop, ∀ s ∈ Icc t' t,
          ENNReal.ofReal ρ ≤ curvatureRadius (Z (φ k)).S
            (D.map k (c.toSpaceTime (q, ⟨t, ht⟩))) ((Z (φ k)).T + s)

/-! ## The assembly -/

/-- The slab `[T + t', T + t]` of a row whose translated slab starts before `t' ≤ t < 0`. -/
private theorem iwc_slab {Y : ℝ} (X : LimitRow.{u} E Y) {t t' : ℝ} (hX : X.shiftStart < t')
    (ht : t < 0) :
    Icc (X.T + t') (X.T + t) ⊆ X.D.carrier ∧ Ioo (X.T + t') (X.T + t) ⊆ X.D.regular := by
  rw [LimitRow.shiftStart_eq] at hX
  exact ⟨(Icc_subset_Icc (by linarith) (by linarith)).trans X.window,
    (Ioo_subset_Ioo (by linarith) (by linarith)).trans X.regularSlab⟩

/-- **Closeness to the image worldline, over children (a) and (c)** (the frozen
`LimitRowImageWorldlineCloseStatement`); (b) is `staticDistortion_of_curvatureRadius_floor`. -/
theorem limitRowImageWorldlineClose_of_children
    (hA : LimitRowImageWorldlineStaticStatement.{u} E)
    (hC : LimitRowImageWorldlineFloorStatement.{u} E) :
    LimitRowImageWorldlineCloseStatement.{u} E := by
  intro _ Y Z htol φ R C hZ a M hlt hS hI hIn hcompat D c q t t' ht ht' htt' hint hstar κ hκ x
    hx r hr
  have ht'a : a < t' := (hstar t' ht' ⟨le_rfl, htt'⟩).1.1
  have ht0 : t < 0 := (hstar t ht ⟨htt', le_rfl⟩).1.2
  obtain ⟨ρ, hρ, hfl⟩ := hC Y Z htol φ R C hZ a M hlt hS hI hIn hcompat D c q t t' ht ht' htt'
    hint hstar
  have hst := hA Y Z htol φ R C hZ a M hlt hS hI hIn hcompat D c q t t' ht ht' htt' hint hstar
    (r / 2) (half_pos hr)
  set Kc : ℝ := 4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 with hKc
  set L : ℝ := Real.exp (Kc * (t - t')) with hL
  have hL0 : 0 < L := Real.exp_pos _
  set R₀ : ℝ := ρ / 4 * Real.exp (-(Kc * (t - t'))) with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  set e : ℝ := min R₀ (r / 2 / L) with he
  have he0 : 0 < e := lt_min hR₀0 (by positivity)
  have hκt := hκ.tendsto_atTop
  filter_upwards [hκt.eventually (eventually_ge_atTop M), hκt.eventually hfl,
    hκt.eventually hst, hx e he0] with n hnM hnfl hnst hnx
  set X := Z (φ (κ n)) with hX
  have hXa : X.shiftStart < a := by
    have h := hlt (κ n - M)
    rwa [Nat.sub_add_cancel hnM] at h
  obtain ⟨hslab, hreg⟩ := iwc_slab X (hXa.trans ht'a) ht0
  have hfl' : ∀ s ∈ Icc (X.T + t') (X.T + t), ENNReal.ofReal ρ ≤
      curvatureRadius X.S (D.map (κ n) (c.toSpaceTime (q, ⟨t, ht⟩))) s := by
    intro s hs
    have h := hnfl (s - X.T) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rwa [show X.T + (s - X.T) = s by ring] at h
  have hba : X.T + t - (X.T + t') = t - t' := by ring
  have hy : riemannianEDistOf (X.S.base.metric (X.T + t))
      (D.map (κ n) (c.toSpaceTime (q, ⟨t, ht⟩))) (x n) <
      ENNReal.ofReal (ρ / 4 * Real.exp (-(4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 *
        (X.T + t - (X.T + t'))))) := by
    rw [hba]
    exact hnx.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hd := staticDistortion_of_curvatureRadius_floor X.S X.isSolutionOn hρ (by linarith)
    hslab hreg _ (x n) hfl' hy
  rw [hba] at hd
  have h2 : riemannianEDistOf (X.S.base.metric (X.T + t'))
      (D.map (κ n) (c.toSpaceTime (q, ⟨t, ht⟩))) (x n) < ENNReal.ofReal (r / 2) := by
    refine hd.trans_lt ?_
    calc ENNReal.ofReal L * riemannianEDistOf (X.S.base.metric (X.T + t))
          (D.map (κ n) (c.toSpaceTime (q, ⟨t, ht⟩))) (x n)
        < ENNReal.ofReal L * ENNReal.ofReal (r / 2 / L) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hL0).ne' ENNReal.ofReal_ne_top
            (hnx.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
      _ = ENNReal.ofReal (r / 2) := by
          rw [← ENNReal.ofReal_mul hL0.le]
          congr 1
          field_simp
  have h1 := hnst t' ht' ⟨le_rfl, htt'⟩
  calc riemannianEDistOf (X.S.base.metric (X.T + t'))
        (D.map (κ n) (c.toSpaceTime (q, ⟨t', ht'⟩))) (x n)
      ≤ riemannianEDistOf (X.S.base.metric (X.T + t'))
          (D.map (κ n) (c.toSpaceTime (q, ⟨t', ht'⟩)))
          (D.map (κ n) (c.toSpaceTime (q, ⟨t, ht⟩))) +
        riemannianEDistOf (X.S.base.metric (X.T + t'))
          (D.map (κ n) (c.toSpaceTime (q, ⟨t, ht⟩))) (x n) := riemannianEDistOf_triangle _ _ _ _
    _ < ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := ENNReal.add_lt_add h1 h2
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (half_pos hr).le (half_pos hr).le, add_halves]

/-! ## Child (c) over child (a) -/

/-- The glued maps `D` along the whole sequence are the maps of a gluing core along `id` (as in
`limitRowWholePrimeDenseSpatialWorldline`). -/
private theorem iwc_exists_core [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id) :
    ∃ G : LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hZ.2.1 id, G.map = D.map := by
  have hSo : IsOpen (limitRowStar Z φ R C M a hI hIn hcompat) :=
    isOpen_limitRowStar hZ.2.1 hS hI hIn hcompat
  exact ⟨{ domain := D.domain
           map := D.map
           domain_open := D.domain_open
           domain_mono := D.domain_mono
           domain_subset := D.domain_subset
           exhausts := D.exhausts
           injOn := D.injOn
           slice_smooth := D.slice_smooth
           slice_metric := D.slice_metric
           joint_smooth := D.joint_smooth
           joint_metric := D.joint_metric
           time_vector := D.time_vector
           density_joint := fun c c' hc' =>
            (D.density_joint c c' hc').congr (isOpen_lrstChartRegion₀ c c' hSo)
              (fun _ _ _ => rfl) fun q hq => by
                have hq1 : q.1 ∈ c.times := interior_subset hq.1
                simp only [lrstChartFun, hq1, ↓reduceDIte]
                exact (limitRowAlongWholeTestsDensityEq (E := E) _ Z hlim φ R C hZ a M hlt hS
                  hI hIn hcompat id strictMono_id D _ (hq.2.2 hq1)).symm
           kernel_pairs := D.kernel_pairs }, rfl⟩

/-- **Child (c) over child (a).** The radius floor of the glued maps on the compact worldline
segment (`limitRowGlueRadiusFloorClosed`), moved to the static point `ψ_k c(q, t)` by child (a)
and the spatial `1`-Lipschitz bound of the curvature radius
(`curvatureRadius_le_add_riemannianEDistOf`). -/
theorem limitRowImageWorldlineFloor_of_static
    (hA : LimitRowImageWorldlineStaticStatement.{u} E) :
    LimitRowImageWorldlineFloorStatement.{u} E := by
  intro _ Y Z htol φ R C hZ a M hlt hS hI hIn hcompat D c q t t' ht ht' htt' hint hstar
  obtain ⟨G, hG⟩ := iwc_exists_core htol hZ hlt hS D
  have hsub : Icc t' t ⊆ c.times := hint.trans interior_subset
  set T : Set c.times := Subtype.val ⁻¹' Icc t' t with hT
  have hTc : IsCompact T := by
    rw [Subtype.isCompact_iff, hT, Subtype.image_preimage_coe, inter_eq_right.2 hsub]
    exact isCompact_Icc
  set K : Set R.flow.SpaceTime := c.toSpaceTime '' ({q} ×ˢ T) with hK
  have hKc : IsCompact K :=
    (isCompact_singleton.prod hTc).image c.isOpenEmbedding_toSpaceTime.continuous
  have hKs : K ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
    rintro _ ⟨⟨q', s⟩, ⟨hq', hs⟩, rfl⟩
    rw [mem_singleton_iff] at hq'
    subst hq'
    exact hstar s s.2 hs
  obtain ⟨r, hr, hfl⟩ := limitRowGlueRadiusFloorClosed (E := E) Y Z htol φ R C hZ a M hlt hS
    hI hIn hcompat id strictMono_id G K hKc hKs
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [hfl, hA Y Z htol φ R C hZ a M hlt hS hI hIn hcompat D c q t t' ht ht' htt'
    hint hstar (r / 2) (half_pos hr)] with k hk1 hk2
  intro s hs
  have hsc : s ∈ c.times := hsub hs
  have h1 := hk1 (c.toSpaceTime (q, ⟨s, hsc⟩)) ⟨(q, ⟨s, hsc⟩), ⟨rfl, hs⟩, rfl⟩
  rw [hG] at h1
  have h2 := hk2 s hsc hs
  have hlip := curvatureRadius_le_add_riemannianEDistOf (Z (φ k)).S
    (D.map k (c.toSpaceTime (q, ⟨s, hsc⟩))) (D.map k (c.toSpaceTime (q, ⟨t, ht⟩)))
    ((Z (φ k)).T + s)
  by_contra hlt'
  rw [not_le] at hlt'
  have h3 := h1.trans hlip
  have h4 : curvatureRadius (Z (φ k)).S (D.map k (c.toSpaceTime (q, ⟨t, ht⟩)))
        ((Z (φ k)).T + s) +
      riemannianEDistOf ((Z (φ k)).S.base.metric ((Z (φ k)).T + s))
        (D.map k (c.toSpaceTime (q, ⟨s, hsc⟩))) (D.map k (c.toSpaceTime (q, ⟨t, ht⟩))) <
      ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := ENNReal.add_lt_add hlt' h2
  rw [← ENNReal.ofReal_add (half_pos hr).le (half_pos hr).le, add_halves] at h4
  exact absurd (h3.trans_lt h4) (lt_irrefl _)

end RicciFlow.Bamler.Structure
