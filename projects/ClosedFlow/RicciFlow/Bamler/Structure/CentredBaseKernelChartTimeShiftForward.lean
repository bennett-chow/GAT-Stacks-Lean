/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelChartTimeShiftChildren

/-! # Forward worldline transport for limit rows, proved

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21: (b) `ψ_k^* ∂_t → ∂_t`, (c) convergence within `C` of regular points).

`limitRowWorldlineForwardTransport` proves the child `LimitRowWorldlineForwardTransportStatement`
of `CentredBaseKernelChartTimeShiftChildren.lean`, by the mirror of the backward proof
(`limitRowWorldlineTransport_of_children`, `limitRowImageWorldlineClose_of_children`):

* **forward static distortion** (`staticDistortionFwd_of_curvatureRadius_floor`): along a
  static worldline `p` with `r_Rm(p, s) ≥ ρ` on `[a, b]`, `d_b(p, y) ≤ e^{K (b - a)} d_a(p, y)`
  for `d_a(p, y) < (ρ / 4) e^{-K (b - a)}`, `K = 4 n² ρ⁻²` (the local metric comparison
  `metric_inner_le_exp_of_local_ricci_norm` is two-sided in time);
* **forward closeness** (`limitRowImageWorldlineForwardClose`): closeness to `ψ_k c(q, t')` at
  the earlier time `t'` is carried up to `ψ_k c(q, t)` at the later time `t`, from the proved
  static child `limitRowImageWorldlineStatic` (at `s = t'`) and the proved floor along the static
  point `ψ_k c(q, t)` (`limitRowImageWorldlineFloor_of_static`);
* the assembly with `limitRowConvergeImageClose`, `D.point_tendsto` and
  `PointConvergesWithin.of_tendsto_edist`, as in the backward proof.

`centredBaseKernelChartTimeShift_of_localCapture` then closes (β-i-b) over the single open child
`CentredBaseKernelChartLocalCaptureStatement`.

No `hBoot`, Box210 nullity, `Thm214Nash`, `NoncollapsedRFLimit*`, all-`φ`, all-`Δ` or
`ℛ = ℛ*` input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Forward static distortion under a curvature-radius floor -/

section Distortion

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] {D : RealTimeInterval}

/-- One forward step: a floor `r_Rm(p, s₀) ≥ ρ` and `0 ≤ σ ≤ (ρ / 2)²` give
`d_{s₀ + σ}(p, y) ≤ e^{K σ} d_{s₀}(p, y)` for `d_{s₀}(p, y) < ρ / 4`, `K = 4 n² ρ⁻²`. -/
theorem staticDistortionFwd_step (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D)
    (hS : IsSolutionOn S) {ρ s₀ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 ≤ σ) (hσρ : σ ≤ (ρ / 2) ^ 2)
    (hslab : Icc s₀ (s₀ + σ) ⊆ D.carrier) (hreg : Ioo s₀ (s₀ + σ) ⊆ D.regular) (p y : N)
    (hfloor : ENNReal.ofReal ρ ≤ curvatureRadius S p s₀)
    (hy : riemannianEDistOf (S.base.metric s₀) p y < ENNReal.ofReal (ρ / 4)) :
    riemannianEDistOf (S.base.metric (s₀ + σ)) p y ≤
      ENNReal.ofReal (Real.exp (4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 * σ)) *
        riemannianEDistOf (S.base.metric s₀) p y := by
  set Kc : ℝ := 4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 with hKc
  have hrad : IsCurvatureRadius S p s₀ (ρ / 2) :=
    isCurvatureRadius_of_lt S (half_pos hρ)
      (((ENNReal.ofReal_lt_ofReal_iff hρ).2 (half_lt_self hρ)).trans_le hfloor)
  have hRic : ∀ r ∈ Icc s₀ (s₀ + σ), ∀ z ∈ riemannianClosedBallOf (S.base.metric s₀) p (ρ / 4),
      Real.sqrt (normSq0S (S.base.metric r) z 2 (S.ricciAt r z)) ≤ Kc := by
    intro r hr z hz
    have hz' : riemannianEDistOf (S.base.metric s₀) p z < ENNReal.ofReal (ρ / 2) :=
      lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff (half_pos hρ)).2 (by linarith))
    have hst : |r - s₀| ≤ (ρ / 2) ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [hr.1, hr.2]
    exact floorRoute_sqrt_ricci_le S hrad (hslab hr) hst hz'
  have hupper : ∀ z ∈ riemannianClosedBallOf (S.base.metric s₀) p (ρ / 4),
      ∀ v : TangentSpace 𝓘(ℝ, E) z, (S.base.metric (s₀ + σ)).inner z v v ≤
        Real.exp (Kc * σ) ^ 2 * (S.base.metric s₀).inner z v v := by
    intro z hz v
    have h := metric_inner_le_exp_of_local_ricci_norm S hS hslab hreg hRic
      ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ hz v
    have he : Real.exp (2 * Kc * |s₀ + σ - s₀|) = Real.exp (Kc * σ) ^ 2 := by
      rw [← Real.exp_nat_mul, show s₀ + σ - s₀ = σ by ring, abs_of_nonneg hσ]
      push_cast
      ring_nf
    rwa [he] at h
  exact riemannianEDistOf_le_of_metric_upper_on_closedBall (S.base.metric (s₀ + σ))
    (S.base.metric s₀) p y (by positivity) (Real.exp_pos _) hupper hy

/-- `e^A · e^B = e^{A + B}` in `ℝ≥0∞`. -/
private theorem fwd_ofReal_exp_mul_ofReal_exp (A B : ℝ) :
    ENNReal.ofReal (Real.exp A) * ENNReal.ofReal (Real.exp B) =
      ENNReal.ofReal (Real.exp (A + B)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

/-- The forward static distortion in `m` steps of length at most `(ρ / 2)²`. -/
theorem staticDistortionFwd_of_floor_steps (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D)
    (hS : IsSolutionOn S) {ρ : ℝ} (hρ : 0 < ρ) (p y : N) :
    ∀ (m : ℕ) {a b : ℝ}, a ≤ b → b - a ≤ m * (ρ / 2) ^ 2 → Icc a b ⊆ D.carrier →
      Ioo a b ⊆ D.regular → (∀ s ∈ Icc a b, ENNReal.ofReal ρ ≤ curvatureRadius S p s) →
      riemannianEDistOf (S.base.metric a) p y <
        ENNReal.ofReal (ρ / 4 * Real.exp (-(4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 *
          (b - a)))) →
      riemannianEDistOf (S.base.metric b) p y ≤
        ENNReal.ofReal (Real.exp (4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 * (b - a))) *
          riemannianEDistOf (S.base.metric a) p y := by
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
    have hy4 : riemannianEDistOf (S.base.metric a) p y < ENNReal.ofReal (ρ / 4) :=
      hy.trans_le (ENNReal.ofReal_le_ofReal (hsmall hab))
    by_cases hshort : b - a ≤ (ρ / 2) ^ 2
    · have h := staticDistortionFwd_step S hS hρ (by linarith) hshort
        (by rw [show a + (b - a) = b by ring]; exact hslab)
        (by rw [show a + (b - a) = b by ring]; exact hreg) p y (hfl a ⟨le_rfl, hab⟩) hy4
      rwa [show a + (b - a) = b by ring] at h
    · replace hshort := not_le.1 hshort
      set h₀ : ℝ := (ρ / 2) ^ 2 with hh₀
      have hh₀0 : 0 ≤ h₀ := by positivity
      set s : ℝ := a + h₀ with hs
      have hsb : s ≤ b := by linarith
      have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hsb
      have hstep := staticDistortionFwd_step S hS hρ hh₀0 le_rfl (hsub.trans hslab)
        ((Ioo_subset_Ioo le_rfl hsb).trans hreg) p y (hfl a ⟨le_rfl, hab⟩) hy4
      have hys : riemannianEDistOf (S.base.metric s) p y <
          ENNReal.ofReal (ρ / 4 * Real.exp (-(Kc * (b - s)))) := by
        refine hstep.trans_lt ?_
        calc ENNReal.ofReal (Real.exp (Kc * h₀)) * riemannianEDistOf (S.base.metric a) p y
            < ENNReal.ofReal (Real.exp (Kc * h₀)) *
                ENNReal.ofReal (ρ / 4 * Real.exp (-(Kc * (b - a)))) :=
              ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
                ENNReal.ofReal_ne_top hy
          _ = ENNReal.ofReal (ρ / 4 * Real.exp (-(Kc * (b - s)))) := by
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
              congr 1
              rw [mul_left_comm, ← Real.exp_add]
              congr 2
              rw [hs]
              ring
      have hih := ih hsb (by push_cast at hba; rw [hs]; linarith)
        ((Icc_subset_Icc (by linarith) le_rfl).trans hslab)
        ((Ioo_subset_Ioo (by linarith) le_rfl).trans hreg)
        (fun r hr => hfl r ⟨by linarith [hr.1], hr.2⟩) hys
      calc riemannianEDistOf (S.base.metric b) p y
          ≤ ENNReal.ofReal (Real.exp (Kc * (b - s))) * riemannianEDistOf (S.base.metric s) p y :=
            hih
        _ ≤ ENNReal.ofReal (Real.exp (Kc * (b - s))) *
              (ENNReal.ofReal (Real.exp (Kc * h₀)) * riemannianEDistOf (S.base.metric a) p y) :=
            by gcongr
        _ = ENNReal.ofReal (Real.exp (Kc * (b - a))) *
              riemannianEDistOf (S.base.metric a) p y := by
            rw [← mul_assoc, fwd_ofReal_exp_mul_ofReal_exp]
            congr 3
            rw [hs]
            ring

/-- **Forward static distortion under a curvature-radius floor (proved).** Along a static
worldline `p` with `r_Rm(p, s) ≥ ρ` for `s ∈ [a, b]`, with `K = 4 n² ρ⁻²`, every `y` with
`d_a(p, y) < (ρ / 4) e^{-K (b - a)}` has `d_b(p, y) ≤ e^{K (b - a)} d_a(p, y)`. -/
theorem staticDistortionFwd_of_curvatureRadius_floor
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D) (hS : IsSolutionOn S) {ρ a b : ℝ} (hρ : 0 < ρ)
    (hab : a ≤ b) (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) (p y : N)
    (hfl : ∀ s ∈ Icc a b, ENNReal.ofReal ρ ≤ curvatureRadius S p s)
    (hy : riemannianEDistOf (S.base.metric a) p y <
      ENNReal.ofReal (ρ / 4 * Real.exp (-(4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 *
        (b - a))))) :
    riemannianEDistOf (S.base.metric b) p y ≤
      ENNReal.ofReal (Real.exp (4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 * (b - a))) *
        riemannianEDistOf (S.base.metric a) p y := by
  obtain ⟨m, hm⟩ := exists_nat_ge ((b - a) / (ρ / 2) ^ 2)
  have hpos : 0 < (ρ / 2) ^ 2 := by positivity
  exact staticDistortionFwd_of_floor_steps S hS hρ p y m hab
    ((div_le_iff₀ hpos).1 hm) hslab hreg hfl hy

end Distortion

/-! ## Forward closeness to the image worldline -/

/-- The slab `[T + t', T + t]` of a row whose translated slab starts before `t' ≤ t < 0`. -/
private theorem fwd_slab {Y : ℝ} (X : LimitRow.{u} E Y) {t t' : ℝ} (hX : X.shiftStart < t')
    (ht : t < 0) :
    Icc (X.T + t') (X.T + t) ⊆ X.D.carrier ∧ Ioo (X.T + t') (X.T + t) ⊆ X.D.regular := by
  rw [LimitRow.shiftStart_eq] at hX
  exact ⟨(Icc_subset_Icc (by linarith) (by linarith)).trans X.window,
    (Ioo_subset_Ioo (by linarith) (by linarith)).trans X.regularSlab⟩

variable (E) in
/-- **Forward closeness to the image worldline.** The setting of
`LimitRowImageWorldlineCloseStatement`, run forwards: if row points `x_n` are eventually
arbitrarily close to `ψ_{κ n}(c(q, t'))` in `g(T + t')`, then they are eventually arbitrarily
close to `ψ_{κ n}(c(q, t))` in `g(T + t)`, for `t' ≤ t`. -/
def LimitRowImageWorldlineForwardCloseStatement : Prop :=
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
        (ht' : t' ∈ c.times), t' ≤ t → Icc t' t ⊆ interior c.times →
        (∀ (s : ℝ) (hs : s ∈ c.times), s ∈ Icc t' t →
          c.toSpaceTime (q, ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat) →
        ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x : ∀ n, (Z (φ (κ n))).M,
        (∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
          riemannianEDistOf ((Z (φ (κ n))).S.base.metric ((Z (φ (κ n))).T + t'))
            (D.map (κ n) (c.toSpaceTime (q, ⟨t', ht'⟩))) (x n) < ENNReal.ofReal r) →
        ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
          riemannianEDistOf ((Z (φ (κ n))).S.base.metric ((Z (φ (κ n))).T + t))
            (D.map (κ n) (c.toSpaceTime (q, ⟨t, ht⟩))) (x n) < ENNReal.ofReal r

/-- **Forward closeness, proved.** The static child at `s = t'` and the hypothesis put `x_n`
close to the static point `P = ψ_{κ n} c(q, t)` at time `t'`; the floor along `P` and the
forward static distortion carry this up to time `t`. -/
theorem limitRowImageWorldlineForwardClose :
    LimitRowImageWorldlineForwardCloseStatement.{u} E := by
  intro _ Y Z htol φ R C hZ a M hlt hS hI hIn hcompat D c q t t' ht ht' htt' hint hstar κ hκ x
    hx r hr
  have ht'a : a < t' := (hstar t' ht' ⟨le_rfl, htt'⟩).1.1
  have ht0 : t < 0 := (hstar t ht ⟨htt', le_rfl⟩).1.2
  obtain ⟨ρ, hρ, hfl⟩ := limitRowImageWorldlineFloor_of_static limitRowImageWorldlineStatic Y Z
    htol φ R C hZ a M hlt hS hI hIn hcompat D c q t t' ht ht' htt' hint hstar
  set Kc : ℝ := 4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 with hKc
  set L : ℝ := Real.exp (Kc * (t - t')) with hL
  have hL0 : 0 < L := Real.exp_pos _
  set R₀ : ℝ := ρ / 4 * Real.exp (-(Kc * (t - t'))) with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  set e : ℝ := min R₀ (r / L) with he
  have he0 : 0 < e := lt_min hR₀0 (by positivity)
  have hst := limitRowImageWorldlineStatic (E := E) Y Z htol φ R C hZ a M hlt hS hI hIn hcompat
    D c q t t' ht ht' htt' hint hstar (e / 2) (half_pos he0)
  have hκt := hκ.tendsto_atTop
  filter_upwards [hκt.eventually (eventually_ge_atTop M), hκt.eventually hfl,
    hκt.eventually hst, hx (e / 2) (half_pos he0)] with n hnM hnfl hnst hnx
  set X := Z (φ (κ n)) with hX
  have hXa : X.shiftStart < a := by
    have h := hlt (κ n - M)
    rwa [Nat.sub_add_cancel hnM] at h
  obtain ⟨hslab, hreg⟩ := fwd_slab X (hXa.trans ht'a) ht0
  set P := D.map (κ n) (c.toSpaceTime (q, ⟨t, ht⟩)) with hP
  have hfl' : ∀ s ∈ Icc (X.T + t') (X.T + t), ENNReal.ofReal ρ ≤ curvatureRadius X.S P s := by
    intro s hs
    have h := hnfl (s - X.T) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rwa [show X.T + (s - X.T) = s by ring] at h
  have hba : X.T + t - (X.T + t') = t - t' := by ring
  -- closeness to `P` at the earlier time
  have h1 := hnst t' ht' ⟨le_rfl, htt'⟩
  have hPx : riemannianEDistOf (X.S.base.metric (X.T + t')) P (x n) < ENNReal.ofReal e := by
    calc riemannianEDistOf (X.S.base.metric (X.T + t')) P (x n)
        ≤ riemannianEDistOf (X.S.base.metric (X.T + t')) P
            (D.map (κ n) (c.toSpaceTime (q, ⟨t', ht'⟩))) +
          riemannianEDistOf (X.S.base.metric (X.T + t'))
            (D.map (κ n) (c.toSpaceTime (q, ⟨t', ht'⟩))) (x n) :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) := by
          refine ENNReal.add_lt_add ?_ hnx
          rw [riemannianEDistOf_comm]
          exact h1
      _ = ENNReal.ofReal e := by
          rw [← ENNReal.ofReal_add (half_pos he0).le (half_pos he0).le, add_halves]
  have hy : riemannianEDistOf (X.S.base.metric (X.T + t')) P (x n) <
      ENNReal.ofReal (ρ / 4 * Real.exp (-(4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 *
        (X.T + t - (X.T + t'))))) := by
    rw [hba]
    exact hPx.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hd := staticDistortionFwd_of_curvatureRadius_floor X.S X.isSolutionOn hρ (by linarith)
    hslab hreg P (x n) hfl' hy
  rw [hba] at hd
  refine hd.trans_lt ?_
  calc ENNReal.ofReal L * riemannianEDistOf (X.S.base.metric (X.T + t')) P (x n)
      < ENNReal.ofReal L * ENNReal.ofReal (r / L) :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hL0).ne' ENNReal.ofReal_ne_top
          (hPx.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_mul hL0.le]
        congr 1
        field_simp

/-! ## Forward worldline transport -/

/-- The translated row metric is the row metric at the untranslated time. -/
private theorem fwd_shiftMetric_eq {Y : ℝ} (Z : LimitRow.{u} E Y) (s : ℝ) :
    Z.shiftMetric s = Z.S.base.metric (Z.T + s) := by
  change scaleMetric 1 one_pos (Z.S.base.metric (Z.T + s / 1)) = _
  rw [div_one]
  exact SmoothRiemannianMetric.ext_inner fun x v w => by
    rw [scaleMetric_inner, one_mul]

/-- The distance of two points of a slab slice is the row distance at the untranslated time. -/
private theorem fwd_slab_edist_eq [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : LimitRow.{u} E Y)
    (τ : Z.slabPair.times) (s : ℝ) (hs : (τ : ℝ) = s) (y z : Z.slabPair.flow.Slice τ) :
    edist y z = riemannianEDistOf (Z.S.base.metric (Z.T + s)) y.val z.val := by
  subst hs
  rw [← fwd_shiftMetric_eq]
  rfl

/-- **Forward worldline transport, proved** (`LimitRowWorldlineForwardTransportStatement`). The
mirror of `limitRowWorldlineTransport_of_children`, with the window `(t - 1, 0)` and the forward
closeness `limitRowImageWorldlineForwardClose`. -/
theorem limitRowWorldlineForwardTransport : LimitRowWorldlineForwardTransportStatement.{u} E := by
  intro _ Y Z htol φ R C hZ κ hκ x c q t t' ht ht' htt' hint hstart hconv
  have hneg : ∀ s ∈ Icc t t', s < 0 := fun s hs => by
    have h1 := interior_mono (c.times_subset.trans R.subset) (hint hs)
    rw [interior_Iic] at h1
    exact h1
  have ht'0 : t' < 0 := hneg t' ⟨htt', le_rfl⟩
  have ht0 : t < 0 := hneg t ⟨le_rfl, htt'⟩
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hZ (t - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by linarith) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨D⟩ := limitRowSpacetimeWholeSequence' (E := E) Y Z htol φ R C hZ (t - 1) N hlt hS hI
    hIn hcompat fun σ hσ => by
      obtain ⟨ns, hns, D, -, hpt⟩ := hglue Y Z htol φ R C hZ (t - 1) N hlt hS hI hIn hcompat
        σ hσ
      exact ⟨ns, hns, ⟨⟨D, fun x hx s hs hsm =>
        hpt x (D.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  -- `ℛ → ℛ*` along the worldline segment
  have hstar : ∀ (s : ℝ) (hs : s ∈ c.times), s ∈ Icc t t' →
      c.toSpaceTime (q, ⟨s, hs⟩) ∈ limitRowStar Z φ R C N (t - 1) hI hIn hcompat :=
    fun s hs hsI =>
      mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hZ hS hI hIn hcompat
        (c.isRegularPoint (q, ⟨s, hs⟩)
          (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hint hsI))))
        (show s ∈ Ioo (t - 1) 0 from ⟨by linarith [hsI.1], hneg s hsI⟩)
  -- the converse of Theorem 9.31(c) at `c(q, t)`, then forward closeness up to `t'`
  have h1 := limitRowConvergeImageClose htol hZ hlt D (hstar t ht ⟨le_rfl, htt'⟩) hκ hconv
  have h2 := limitRowImageWorldlineForwardClose (E := E) Y Z htol φ R C hZ (t - 1) N hlt hS hI
    hIn hcompat D.toLimitRowSpacetimeMapsAlong' c q t' t ht' ht htt' hint hstar κ hκ x h1
  -- the images of `c(q, t')` converge to it within `C` along `κ`
  let s' : ℕ → ℝ := fun k => max (Z (φ k)).shiftStart t'
  have hs'mem : ∀ k, s' k ∈ Ico (Z (φ k)).shiftStart 0 :=
    fun k => ⟨le_max_left _ _, max_lt (Z (φ k)).shiftStart_lt ht'0⟩
  have hs'lim : Tendsto s' atTop (𝓝 t') := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have h := hlt (k - N)
    rw [Nat.sub_add_cancel hk] at h
    exact (max_eq_right (by linarith)).symm
  have hsκ : ∀ n, s' (κ n) = t' := fun n => max_eq_right ((hstart n).trans htt')
  obtain ⟨ys, hys, hc⟩ := (D.point_tendsto (c.toSpaceTime (q, ⟨t', ht'⟩))
    (hstar t' ht' ⟨htt', le_rfl⟩) s' hs'lim hs'mem).comp' hκ
  have hyneg : ∀ n, ((ys n).time : ℝ) < 0 := fun n =>
    ((hys n).1.trans (hsκ n)).trans_lt ht'0
  -- the row points `x n` at the same slab times
  let xs : ∀ n, (Z (φ (κ n))).slabPair.flow.SpaceTime :=
    fun n => (Z (φ (κ n))).slabPointAt (ys n).time (hyneg n) (x n)
  unfold CentredLimitPointsConverge
  refine ⟨xs, fun n => ⟨(hys n).1.trans (hsκ n), rfl⟩, ?_⟩
  let X : ∀ o : Option ℕ, (limitRowFamily Z φ R (o.map κ)).flow.SpaceTime :=
    MetricFlow.SmoothConvergence.extend (P := fun o => limitRowFamily Z φ R (o.map κ))
      (c.toSpaceTime (q, ⟨t', ht'⟩)) ys
  let yo : ∀ o : Option ℕ, (limitRowFamily Z φ R (o.map κ)).flow.Slice (X o).time := fun o =>
    match o with
    | none => (c.toSpaceTime (q, ⟨t', ht'⟩)).point
    | some n => (xs n).point
  have hd : Tendsto (fun n => edist (yo (some n)) (X (some n)).point) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact Eventually.of_forall fun _ => le_top
    filter_upwards [h2 ε.toReal (ENNReal.toReal_pos hε.ne' hεt)] with n hn
    have he := fwd_slab_edist_eq (Z (φ (κ n))) (ys n).time t' ((hys n).1.trans (hsκ n))
      (ys n).point (xs n).point
    rw [(hys n).2] at he
    exact ((edist_comm _ _).trans he).trans_le (hn.trans_eq (ENNReal.ofReal_toReal hεt)).le
  have h := hc.of_tendsto_edist (x' := yo) rfl hd
  have hY : (fun o : Option ℕ => (⟨(X o).time, yo o⟩ :
      (limitRowFamily Z φ R (o.map κ)).flow.SpaceTime)) =
      MetricFlow.SmoothConvergence.extend (P := fun o => limitRowFamily Z φ R (o.map κ))
        (c.toSpaceTime (q, ⟨t', ht'⟩)) xs := by
    funext o
    cases o <;> rfl
  exact (pointConvergesWithin_congr hY ∅).1 h

/-! ## (β-i-b) over the local capture child -/

/-- **(β-i-b) over one child.** `CentredBaseKernelChartTimeShiftStatement` from the open child
`CentredBaseKernelChartLocalCaptureStatement`, with the forward transport proved here and the
backward transport proved (`limitRowWorldlineTransport_of_children
limitRowImageWorldlineClose`). Conditional on the local capture child. -/
theorem centredBaseKernelChartTimeShift_of_localCapture
    (hcap : CentredBaseKernelChartLocalCaptureStatement.{u} E) :
    CentredBaseKernelChartTimeShiftStatement.{u} E :=
  centredBaseKernelChartTimeShift_of_children hcap limitRowWorldlineForwardTransport

end RicciFlow.Bamler.Structure
