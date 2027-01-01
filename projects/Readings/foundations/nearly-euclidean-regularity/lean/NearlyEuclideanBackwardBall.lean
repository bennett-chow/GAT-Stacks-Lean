import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegion
import DifferentialGeometry.Geometry.Comparison.SectionalLowerBound

import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.EnhancedProfileDefsC11E
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.L862KL82R_O79
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.CanonicalNbhdP6Seed_S23
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SliceSeeds_CX2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.KL83Core_CX7
import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormScaling
import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale

/-!
# Nearly Euclidean backward regularity on a surgical Ricci flow
Standalone companion to the Ricci Flow Stacks Project, Foundations.
Verified environment: qinz1yang/differential-geometry at
bafefb7ce5ce7e40417641d67e6e95727b7bba1f, Lean 4.35.0-rc3.
-/
set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.PDE.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.PDE.RicciFlow GC.LongTime GC.LongTime.Ch12
open scoped NNReal Manifold ContDiff ENNReal

namespace RicciFlow.Book.NearlyEuclidean

universe u

private theorem center_mem {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] (g : SmoothRiemannianMetric ThreeModel M)
    (p : M) {r : ℝ} (hr : 0 < r) : p ∈ riemannianBallOf g p r := by
  change riemannianEDistOf g p p < ENNReal.ofReal r
  rw [riemannianEDistOf_self]
  exact ENNReal.ofReal_pos.mpr hr

/-- One application of the triangle inequality, stated for open intrinsic balls.
The strict inequality at the first end is retained. -/
private theorem add_ball {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] (g : SmoothRiemannianMetric ThreeModel M)
    {p y z : M} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : y ∈ riemannianBallOf g p a) (hz : z ∈ riemannianBallOf g y b) :
    z ∈ riemannianBallOf g p (a + b) := by
  change riemannianEDistOf g p z < ENNReal.ofReal (a + b)
  rw [ENNReal.ofReal_add ha hb]
  exact (riemannianEDistOf_triangle g p y z).trans_lt
    (ENNReal.add_lt_add_of_lt_of_le (ne_top_of_lt hz) hy hz.le)

/-- Uniform traces on small balls centered at *every* point of a terminal ball
give one traced region on that entire ball, with the same depth and curvature bound. -/
theorem assemble_centered_traces {H : ObservedHistory.{u}} {t : Icc (0 : ℝ) H.horizon}
    {p : (H.stageAt t).Carrier} {R τ K : ℝ} (hR : 0 < R)
    (h : ∀ z ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p R,
      ∃ σ : ℝ, H.isTracedRegion t z σ τ K) : H.isTracedRegion t p R τ K := by
  obtain ⟨_, _, hτ, a, hat, ha, _⟩ := h p (center_mem _ p hR)
  refine ⟨hR, hτ, a, hat, ha, ?_⟩
  intro z hz
  obtain ⟨σ, hσ, _, az, _, haz, hztrace⟩ := h z hz
  have he : az = a := Subtype.ext (haz.trans ha.symm)
  subst az
  exact hztrace z (center_mem _ z hσ)

/-- The volume test only quantifies over positive-radius intrinsic balls contained
in the stated terminal ball. The center-to-boundary buffer is supplied in the proof. -/
def VolumeLowerOnSubballs {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric ThreeModel M) (p : M) (r ε : ℝ) : Prop :=
  ∀ (z : M) (b : ℝ), 0 < b → b ≤ r → riemannianBallOf g z b ⊆ riemannianBallOf g p r →
    ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * b ^ 3) ≤
      DifferentialGeometry.Geometry.Collapse.ballVolume g z b

/-- Scale, sectional curvature, and volume information supplied at the single observation time. -/
structure TerminalBall {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (s : RegularSlice F.observation) (p : (s.history.stageAt (sliceTop_S8 s)).Carrier)
    (r ε L b : ℝ) : Prop where
  radius_pos : 0 < r
  macro_scale : r ≤ b * Real.sqrt s.time
  cutoff_scale : ∀ n (i : Fin (F.tower.history n).eventCount),
    (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
    ∀ h, L * (Hp.records n i).nominalRadius h ≤ r
  sectional_lower : ∀ x ∈ riemannianBallOf
      (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time) p r,
    SectionalBoundedBelowAt (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time)
      x (-(r ^ 2)⁻¹)
  volume_lower : VolumeLowerOnSubballs
    (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time) p r ε

/-- The regular-terminal-slice, contained-subball form of nearly Euclidean
backward regularity on an enhanced surgery flow. Every worldline in the quarter
ball lasts the same time and has the same curvature bound on each smooth stage
and on the incoming side of every intervening surgery. -/
theorem nearly_euclidean_backward_ball {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ} (E : Ch11.EnhancedSurgeryProfile_C11E F δ)
    (hdec : ∀ e : ℝ, 0 < e → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < e) :
    ∃ ε L b T τ K : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 1 ≤ L ∧ 0 < b ∧ 0 < T ∧ 0 < τ ∧ 0 < K ∧
      ∀ (s : RegularSlice F.observation), T ≤ s.time →
      ∀ (p : (s.history.stageAt (sliceTop_S8 s)).Carrier) (r : ℝ),
        TerminalBall E.toAnalyticSurgeryProfile s p r ε L b →
        s.history.isTracedRegion (sliceTop_S8 s) p (r / 4) (τ * r ^ 2) (K / r ^ 2) := by
  obtain ⟨ε, C, K, α, β, κ, b, T, hε, hε', hC, hK, _, hβ, _, hb, _, hT, regular⟩ :=
    hG2c_R_closed_O79 E.toAnalyticSurgeryProfile hdec E.time_derivative E.model_constraints
  refine ⟨ε, 4 * C, b, T, β / 16, 16 * K, hε, hε', by linarith, hb, hT,
    by positivity, by positivity, ?_⟩
  intro s hs p r B
  have hr := B.radius_pos
  set gT := s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time
  apply assemble_centered_traces (by positivity)
  intro z hz
  have hsub {y} (hy : y ∈ riemannianBallOf gT z (r / 4)) :
      y ∈ riemannianBallOf gT p (r / 4 + r / 4) :=
    add_ball gT (by positivity) (by positivity) hz hy
  obtain ⟨a, hat, X, _, traces⟩ := regular s hs z (r / 4) (by positivity)
    (by linarith [B.macro_scale])
    (fun n i hi h => by linarith [B.cutoff_scale n i hi h])
    (fun y hy => by
      have hsec := B.sectional_lower y (riemannianBallOf_mono gT p (by linarith : r/4+r/4 ≤ r) (hsub hy))
      apply hsec.mono
      exact neg_le_neg (inv_anti₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith : r / 4 ≤ r) 2)))
    (fun y hy σ hσ hσr => by
      apply B.volume_lower y σ hσ (by linarith)
      intro x hx
      apply riemannianBallOf_mono gT p (show r/4+r/4+σ ≤ r by linarith)
      exact add_ball gT (by positivity) hσ.le (hsub hy) hx)
  have hztr := traces (sliceTop_S8 s) hat le_rfl
  rw [X.endpoint_eq] at hztr
  refine ⟨κ * (r / 4), ?_⟩
  rw [show (β/16)*r^2 = β*(r/4)^2 by ring,
    show (16*K)/r^2 = K*((r/4)^2)⁻¹ by field_simp; ring]
  exact hztr

/-- A dimensionless fraction meeting the curvature, time, and space budgets of
the sharp 84.1 test. It depends only on the constants in the backward estimate. -/
private theorem exists_test_fraction {τ K : ℝ} (hτ : 0 < τ) (hK : 0 < K) :
    ∃ factor : ℝ, 0 < factor ∧ factor ≤ 1 / 4 ∧ factor ^ 2 ≤ τ ∧ 3 * K * factor ^ 2 ≤ 1 := by
  let factor := min (1/4 : ℝ) (min τ (1 / (1 + 3 * K)))
  have hpos : 0 < factor := lt_min (by norm_num) (lt_min hτ (by positivity))
  have hquart : factor ≤ 1 / 4 := min_le_left _ _
  have hval : factor ≤ τ := (min_le_right _ _).trans (min_le_left _ _)
  have hrec : factor ≤ 1 / (1 + 3*K) := (min_le_right _ _).trans (min_le_right _ _)
  have hsq : factor ^ 2 ≤ factor := by nlinarith [mul_nonneg hpos.le (show 0 ≤ 1 - factor by linarith)]
  have hprod := (le_div_iff₀ (by positivity : 0 < 1 + 3*K)).mp hrec
  refine ⟨factor, hpos, hquart, hsq.trans hval, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 3*K by positivity)]

/-- Findings at one radius supply the exact hypotheses needed for bounded curvature
of the 84.1 test region at a smaller radius. The native test bounds
`|Rm| ≤ 1/(3d²)` on the whole worldline region of radius d, depth d². -/
theorem sharp_test_of_backward_ball {τ K : ℝ} (hτ : 0 < τ) (hK : 0 < K) :
    ∃ factor : ℝ, 0 < factor ∧ factor ≤ 1/4 ∧
    ∀ (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier)
      {r : ℝ}, 0 < r →
      H.isTracedRegion t p (r / 4) (τ * r ^ 2) (K / r ^ 2) →
      hasSmallParabolicCurvature H t p (factor * r) := by
  obtain ⟨factor, hfrac, hq, ht, hc⟩ := exists_test_fraction hτ hK
  refine ⟨factor, hfrac, hq, ?_⟩
  intro H t p r hr htr
  apply hasSmall_of_traced_S23 htr (by positivity)
  · nlinarith [mul_le_mul_of_nonneg_right hq hr.le]
  · simpa [mul_pow] using mul_le_mul_of_nonneg_right ht (sq_nonneg r)
  · positivity
  · rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), mul_pow,
      Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ)), mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg r)]

/-- A single uniform function of the derivative order bounds every covariant
derivative on the inner eighth of the terminal ball. Only the backward
curvature, the domain and the dimensional local Shi theorem enter the proof. -/
theorem terminal_shi_on_eighth_ball {τ K : ℝ} (hτ : 0 < τ) (hK : 0 < K) :
    ∃ A : ℕ → ℝ, ∀ (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
      (p : (H.stageAt t).Carrier) (r : ℝ), 0 < r →
      H.isTracedRegion t p (r / 4) (τ * r ^ 2) (K / r ^ 2) →
      ∀ (m : ℕ) (x : (H.stageAt t).Carrier),
        x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (r / 8) →
        curvatureDerivativeNorm (H.stageMetric (H.activeStage t) t) m x ≤ A m / r ^ (m + 2) := by
  let τ' := 64 * τ
  let C := K / 64
  have hτ' : 0 < τ' := by dsimp [τ']; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  let A := fun m : ℕ => shiLocalUniformBound 3 m (C * τ' / 2)
    (Real.sqrt C / (8 * Real.exp ((3 : ℝ)^2 * (C * τ'/2)))) * C / Real.sqrt (τ'/2)^m
  refine ⟨fun m => A m * (8:ℝ)^(m+2), ?_⟩
  intro H t p r hr htr m x hx
  have htr' : H.isTracedRegion t p (2 * (r / 8)) (τ' * (r / 8)^2) (C / (r/8)^2) := by
    rw [show 2 * (r/8) = r/4 by ring,
      show τ' * (r/8)^2 = τ * r^2 by dsimp [τ']; ring,
      show C/(r/8)^2 = K/r^2 by dsimp [C]; field_simp; ring]
    exact htr
  have hs := FILL910.curvatureDerivativeNorm_le_whole_ball_of_isTracedRegion H t p
    hτ' (show 0 < r / 8 by positivity) hC htr' m x hx
  change curvatureDerivativeNorm _ m x ≤ A m / (r / 8)^(m+2) at hs
  rw [div_pow, div_div_eq_mul_div] at hs
  exact hs

/-- The complete application at a regular terminal observation: one radius
fraction supplies the exact KL 84.1 curvature test, and every derivative has
the correct scale on the inner eighth. All constants precede the choice of
time, marked point and radius. -/
theorem regularity_and_derivatives_of_terminal_volume
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ}
    (E : Ch11.EnhancedSurgeryProfile_C11E F δ)
    (hdec : ∀ e : ℝ, 0 < e → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < e) :
    ∃ ε L b T τ K factor : ℝ, ∃ A : ℕ → ℝ,
      0 < ε ∧ ε ≤ 1/2 ∧ 1 ≤ L ∧ 0 < b ∧ 0 < T ∧ 0 < τ ∧ 0 < K ∧
      0 < factor ∧ factor ≤ 1/4 ∧
      ∀ (s : RegularSlice F.observation), T ≤ s.time →
      ∀ (p : (s.history.stageAt (sliceTop_S8 s)).Carrier) (r : ℝ),
        TerminalBall E.toAnalyticSurgeryProfile s p r ε L b →
        s.history.isTracedRegion (sliceTop_S8 s) p (r/4) (τ*r^2) (K/r^2) ∧
        hasSmallParabolicCurvature s.history (sliceTop_S8 s) p (factor*r) ∧
        ∀ (m : ℕ) (x : (s.history.stageAt (sliceTop_S8 s)).Carrier),
          x ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time)
            p (r/8) →
          curvatureDerivativeNorm (s.history.stageMetric (s.history.activeStage (sliceTop_S8 s))
            s.time) m x ≤ A m/r^(m+2) := by
  obtain ⟨ε, L, b, T, τ, K, he, he', hL, hb, hT, hτ, hK, regular⟩ :=
    nearly_euclidean_backward_ball E hdec
  obtain ⟨factor, hf, hq, tests⟩ := sharp_test_of_backward_ball.{u} hτ hK
  obtain ⟨A, derivatives⟩ := terminal_shi_on_eighth_ball.{u} hτ hK
  refine ⟨ε, L, b, T, τ, K, factor, A, he, he', hL, hb, hT, hτ, hK, hf, hq, ?_⟩
  intro s hs p r B
  have htr := regular s hs p r B
  exact ⟨htr, tests s.history (sliceTop_S8 s) p B.radius_pos htr,
    derivatives s.history (sliceTop_S8 s) p r B.radius_pos htr⟩


/-- At every fixed positive radius in the normalized metric, the cutoff lower
scale is automatic at sufficiently large times. This uses the actual recorded
surgery radii, the relative cutoff estimate, and the nonincreasing canonical radius. -/
theorem eventual_cutoff_bound_at_normalized_scale {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    {L α : ℝ} (hL : 0 < L) (hα : 0 < α) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t →
      ∀ n (i : Fin (F.tower.history n).eventCount),
        (F.tower.history n).time i.succ ∈ Icc (t/2) t →
        ∀ h, L * (Hp.records n i).nominalRadius h ≤ α * Real.sqrt t := by
  let D := Hp.parameters.neckRadius 0
  have hD : 0 < D := Hp.parameters.neckRadius_pos 0 le_rfl
  let η := α/(L*D)
  have hη : 0 < η := div_pos hα (mul_pos hL hD)
  obtain ⟨T, _, hcut⟩ := Hp.recent_cutoff_smallness η hη
  refine ⟨max 1 T, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro t ht n i hi h
  have hone : 1 ≤ t := (le_max_left _ _).trans ht
  have ht₀ : 0 ≤ t := zero_le_one.trans hone
  have hrad : Hp.parameters.neckRadius t ≤ D :=
    Hp.radius_antitone (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr ht₀) ht₀
  calc L * (Hp.records n i).nominalRadius h
      ≤ L * (η * Hp.parameters.neckRadius t) :=
        mul_le_mul_of_nonneg_left (hcut t ((le_max_right _ _).trans ht) n i hi h) hL.le
    _ ≤ L * (η * D) := by gcongr
    _ = α := by dsimp [η]; field_simp
    _ ≤ α * Real.sqrt t := le_mul_of_one_le_right hα.le (by simpa using Real.sqrt_le_sqrt hone)

private theorem normalized_region_to_physical {M : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric ThreeModel M) (p : M) {t α ε : ℝ} (ht : 0 < t)
    (hsec : ∀ x ∈ riemannianBallOf (scaleMetric t⁻¹ (inv_pos.mpr ht) g) p α,
      SectionalBoundedBelowAt (scaleMetric t⁻¹ (inv_pos.mpr ht) g) x (-(α^2)⁻¹))
    (hvol : VolumeLowerOnSubballs (scaleMetric t⁻¹ (inv_pos.mpr ht) g) p α ε) :
    (∀ x ∈ riemannianBallOf g p (α * Real.sqrt t),
        SectionalBoundedBelowAt g x (-((α * Real.sqrt t)^2)⁻¹)) ∧
      VolumeLowerOnSubballs g p (α * Real.sqrt t) ε := by
  have hrt := Real.sqrt_pos.mpr ht
  have hc := inv_pos.mpr ht
  have hscale : Real.sqrt t⁻¹ * (α * Real.sqrt t) = α := by
    rw [Real.sqrt_inv]; field_simp
  have hball := riemannianBallOf_scaleMetric t⁻¹ hc g p (α * Real.sqrt t)
  rw [hscale] at hball
  constructor
  · intro x hx
    have bounds := (DifferentialGeometry.Geometry.Collapse.sectionalBoundedBelowAt_scaleMetric_iff hc).mp (hsec x (hball.symm ▸ hx))
    convert bounds using 1
    rw [mul_pow, Real.sq_sqrt ht.le, mul_inv_rev]; ring
  · intro z b hb hbr hsub
    have hsub' : riemannianBallOf (scaleMetric t⁻¹ hc g) z (Real.sqrt t⁻¹ * b) ⊆
        riemannianBallOf (scaleMetric t⁻¹ hc g) p α := by
      rwa [riemannianBallOf_scaleMetric, hball]
    have hbr' : Real.sqrt t⁻¹ * b ≤ α := by
      rw [← hscale]
      exact mul_le_mul_of_nonneg_left hbr (Real.sqrt_nonneg _)
    exact (DifferentialGeometry.Geometry.Collapse.le_ballVolume_scaleMetric_iff
      (show Module.finrank ℝ ThreeSpace = 3 by simp) t⁻¹ hc).mp
        (hvol z _ (mul_pos (Real.sqrt_pos.mpr hc) hb) hbr' hsub')

/-- The fixed-scale application on the time-normalized metric. For every small
fixed normalized radius α, recent cutoffs automatically pass the scale test.
The contained-volume and sectional tests there give a uniform curvature bound on
the concentric ball of radius 20α at that time, and all derivative bounds on
the ball of radius α/8. The 20α bound is a single-time conclusion of the
profile's larger-ball scalar estimate and Hamilton–Ivey pinching. -/
theorem normalized_enlargement_and_interior_derivatives
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ}
    (E : Ch11.EnhancedSurgeryProfile_C11E F δ)
    (hdec : ∀ e : ℝ, 0 < e → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < e) :
    ∃ ε b K₂₀ : ℝ, ∃ A : ℕ → ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ 0 < b ∧ 0 < K₂₀ ∧
      ∀ α : ℝ, 0 < α → α ≤ b → ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ (s : RegularSlice F.observation), T₀ ≤ s.time →
      ∀ (p : (s.history.stageAt (sliceTop_S8 s)).Carrier),
        let gT := s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time
        let gN := scaleMetric s.time⁻¹ (inv_pos.mpr s.positive) gT
        (∀ x ∈ riemannianBallOf gN p α, SectionalBoundedBelowAt gN x (-(α^2)⁻¹)) →
        VolumeLowerOnSubballs gN p α ε →
        (∀ x ∈ riemannianBallOf gN p (20*α), curvatureDerivativeNorm gN 0 x ≤ K₂₀/α^2) ∧
        ∀ m : ℕ, ∀ x ∈ riemannianBallOf gN p (α/8),
          curvatureDerivativeNorm gN m x ≤ A m/α^(m+2) := by
  obtain ⟨ε, L, b, T, τ, K, factor, A, he, he', hL, hb, hT, _, _, hf, hfq, regular⟩ :=
    regularity_and_derivatives_of_terminal_volume E hdec
  let w := (1-ε) * euclideanUnitBallVolume 3
  have hw : 0 < w := by
    dsimp [w]; rw [DifferentialGeometry.Geometry.Collapse.euclideanUnitBallVolume_three_eq]
    exact mul_pos (by linarith) (by positivity)
  obtain ⟨T', b', K₂₀, _, hb', hK₂₀, enlarge⟩ :=
    enlarged_rm_bound_of_slice_seed_CX2 E.toAnalyticSurgeryProfile hf hw
  refine ⟨ε, min b b', K₂₀, A, he, he', lt_min hb hb', hK₂₀, ?_⟩
  intro α hα hαb
  obtain ⟨Tcut, _, cut⟩ := eventual_cutoff_bound_at_normalized_scale E.toAnalyticSurgeryProfile
    (lt_of_lt_of_le zero_lt_one hL) hα
  refine ⟨max T (max T' Tcut), hT.trans_le (le_max_left _ _), ?_⟩
  intro s hs p gT gN hsec hvol
  let r := α * Real.sqrt s.time
  have hsqrt := Real.sqrt_pos.mpr s.positive
  have hr : 0 < r := mul_pos hα hsqrt
  have hαb' := hαb.trans (min_le_right _ _)
  have hlarge := (le_max_right T (max T' Tcut)).trans hs
  obtain ⟨lower, vols⟩ := normalized_region_to_physical gT p s.positive hsec hvol
  have B : TerminalBall E.toAnalyticSurgeryProfile s p r ε L b :=
    ⟨hr, mul_le_mul_of_nonneg_right (hαb.trans (min_le_left _ _)) hsqrt.le,
      cut s.time ((le_max_right _ _).trans hlarge), lower, vols⟩
  obtain ⟨_, test, derivatives⟩ := regular s ((le_max_left _ _).trans hs) p r B
  have hd : factor*r ≤ r := mul_le_of_le_one_left hr.le (by linarith)
  have hvolume := vols p (factor*r) (mul_pos hf hr) hd (riemannianBallOf_mono gT p hd)
  have hcurv := enlarge s (sliceTop_S8 s) p r hr ((le_max_left _ _).trans hlarge)
    (mul_le_mul_of_nonneg_right hαb' hsqrt.le) test hvolume
  have ball (v : ℝ) : riemannianBallOf gN p v = riemannianBallOf gT p (v * Real.sqrt s.time) := by
    have beq := riemannianBallOf_scaleMetric s.time⁻¹ (inv_pos.mpr s.positive) gT p (v*Real.sqrt s.time)
    have hsx : Real.sqrt s.time⁻¹ * (v*Real.sqrt s.time) = v := by rw [Real.sqrt_inv]; field_simp
    rwa [hsx] at beq
  have scale (m : ℕ) (x : (s.history.stageAt (sliceTop_S8 s)).Carrier) (C : ℝ)
      (bound : curvatureDerivativeNorm gT m x ≤ C/r^(m+2)) :
      curvatureDerivativeNorm gN m x ≤ C/α^(m+2) := by
    rw [show gN = scaleMetric s.time⁻¹ (inv_pos.mpr s.positive) gT from rfl,
      curvatureDerivativeNorm_scaleMetric_inv gT s.time s.positive m x]
    refine (mul_le_mul_of_nonneg_left bound (pow_nonneg hsqrt.le _)).trans_eq ?_
    dsimp [r]
    rw [mul_pow]; field_simp [hsqrt.ne', hα.ne', s.positive.ne']
  constructor
  · intro x hx
    rw [ball] at hx
    have hx' : x ∈ riemannianBallOf gT p (20*r) := by simpa only [r, mul_assoc] using hx
    have curv : curvatureDerivativeNorm gT 0 x ≤ K₂₀/r^2 := hcurv x hx'
    exact scale 0 x K₂₀ curv
  · intro m x hx
    rw [ball] at hx
    have heq : (α/8)*Real.sqrt s.time = r/8 := by dsimp [r]; ring
    rw [heq] at hx
    exact scale m x (A m) (derivatives m x hx)


/-- Start at the measured thick point. A good subball of definite relative
radius gives a nearby regular backward patch. The resulting small seed at q
also bounds full curvature at the terminal time on the tenfold ball about the
*original* p, by the larger-ball estimate and pinching. All constants are
chosen before the time, p and r. -/
theorem controlled_patch_of_thick_terminal_ball
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ}
    (E : Ch11.EnhancedSurgeryProfile_C11E F δ)
    (hdec : ∀ e : ℝ, 0 < e → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < e)
    {w : ℝ} (hw : 0 < w) :
    ∃ ε θ L b T τ K K' : ℝ, ∃ A : ℕ → ℝ,
      0 < ε ∧ ε ≤ 1/2 ∧ 0 < θ ∧ θ ≤ 1/2 ∧ 0 < L ∧
      0 < b ∧ 0 < T ∧ 0 < τ ∧ 0 < K ∧ 0 < K' ∧
      ∀ (s : RegularSlice F.observation), T ≤ s.time →
      ∀ (p : (s.history.stageAt (sliceTop_S8 s)).Carrier) (r : ℝ), 0 < r →
      r ≤ b * Real.sqrt s.time →
      (∀ n (i : Fin (F.tower.history n).eventCount),
        (F.tower.history n).time i.succ ∈ Icc (s.time/2) s.time →
        ∀ h, L * (E.toAnalyticSurgeryProfile.records n i).nominalRadius h ≤ r) →
      let gT := s.history.stageMetric (s.history.activeStage (sliceTop_S8 s)) s.time
      (∀ x ∈ riemannianBallOf gT p r, SectionalBoundedBelowAt gT x (-(r^2)⁻¹)) →
      ENNReal.ofReal (w*r^3) ≤ DifferentialGeometry.Geometry.Collapse.ballVolume gT p r →
      ∃ q ∈ riemannianBallOf gT p r,
        riemannianBallOf gT q (θ*r) ⊆ riemannianBallOf gT p r ∧
        VolumeLowerOnSubballs gT q (θ*r) ε ∧
        s.history.isTracedRegion (sliceTop_S8 s) q ((θ*r)/4) (τ*(θ*r)^2) (K/(θ*r)^2) ∧
        (∀ x ∈ riemannianBallOf gT p (10*r), curvatureDerivativeNorm gT 0 x ≤ K'/r^2) ∧
        ∀ m : ℕ, ∀ x ∈ riemannianBallOf gT q ((θ*r)/8),
          curvatureDerivativeNorm gT m x ≤ A m/(θ*r)^(m+2) := by
  obtain ⟨ε, L, b, T, τ, K, factor, A, he, he', hL, hb, hT, hτ, hK, hf, hfq, regular⟩ :=
    regularity_and_derivatives_of_terminal_volume E hdec
  obtain ⟨θ₀, hθ₀, findBall⟩ := almost_euclidean_subball_CX7.{u} w hw ε he
  let θ := min (1/2 : ℝ) θ₀
  have hθ : 0 < θ := lt_min (by norm_num) hθ₀
  have hθq : θ ≤ 1/2 := min_le_left _ _
  let v := (1-ε) * euclideanUnitBallVolume 3
  have hv : 0 < v := by
    dsimp [v]; rw [DifferentialGeometry.Geometry.Collapse.euclideanUnitBallVolume_three_eq]
    exact mul_pos (by linarith) (by positivity)
  obtain ⟨T', b', K', _, hb', hK', enlarge⟩ :=
    enlarged_rm_bound_of_slice_seed_CX2 E.toAnalyticSurgeryProfile (mul_pos hf hθ) hv
  refine ⟨ε, θ, L/θ, min b b', max T T', τ, K, K', A, he, he', hθ, hθq,
    div_pos (lt_of_lt_of_le zero_lt_one hL) hθ, lt_min hb hb',
    hT.trans_le (le_max_left _ _), hτ, hK, hK', ?_⟩
  intro s hs p r hr hmacro hcut gT hsec hvol
  obtain ⟨q, hinc, hsub⟩ := findBall _ gT p r hr hsec hvol
  have hρ := mul_pos hθ hr
  have hθr : θ*r ≤ r := mul_le_of_le_one_left hr.le (by linarith)
  have hbq : riemannianBallOf gT q (θ*r) ⊆ riemannianBallOf gT q (θ₀*r) :=
    riemannianBallOf_mono _ _ (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)
  have hroom := hbq.trans hinc
  have hq := hroom (center_mem gT q hρ)
  have good : VolumeLowerOnSubballs gT q (θ*r) ε := by
    intro z d hd hdr hfit
    exact hsub z (hbq (hfit (center_mem _ _ hd))) d hd
      (hdr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le))
  have B : TerminalBall E.toAnalyticSurgeryProfile s q (θ*r) ε L b := by
    refine ⟨hρ, hθr.trans (hmacro.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.sqrt_nonneg _))), ?_, ?_, good⟩
    · intro n i hi h
      have hh := mul_le_mul_of_nonneg_left (hcut n i hi h) hθ.le
      calc L * (E.toAnalyticSurgeryProfile.records n i).nominalRadius h
          = θ*((L/θ)*(E.toAnalyticSurgeryProfile.records n i).nominalRadius h) := by field_simp
        _ ≤ θ*r := hh
    · intro z hz
      exact (hsec z (hroom hz)).mono (neg_le_neg (inv_anti₀ (by positivity)
        (pow_le_pow_left₀ hρ.le hθr 2)))
  obtain ⟨htr, test, derivs⟩ := regular s ((le_max_left _ _).trans hs) q (θ*r) B
  have hseed : hasSmallParabolicCurvature s.history (sliceTop_S8 s) q ((factor*θ)*r) := by
    simpa [mul_assoc] using test
  have hsmall : (factor*θ)*r ≤ θ*r := by
    rw [mul_assoc]
    exact mul_le_of_le_one_left hρ.le (by linarith)
  have hseedVol := good q ((factor*θ)*r) (mul_pos (mul_pos hf hθ) hr) hsmall
    (riemannianBallOf_mono gT q hsmall)
  have hbig := enlarge s (sliceTop_S8 s) q r hr ((le_max_right _ _).trans hs)
    (hmacro.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)))
    hseed hseedVol
  refine ⟨q, hq, hroom, good, htr, ?_, derivs⟩
  intro x hx
  have hpq : p ∈ riemannianBallOf gT q r := by
    change riemannianEDistOf gT q p < ENNReal.ofReal r
    rwa [riemannianEDistOf_comm gT q p]
  have hnear := add_ball gT hr.le (show 0 ≤ 10*r by positivity) hpq hx
  exact hbig x (riemannianBallOf_mono gT q (show r+10*r ≤ 20*r by linarith) hnear)

end RicciFlow.Book.NearlyEuclidean
