/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowMeasure
import RicciFlow.Analysis.FixedPoleTelescoping

/-! # Forcing inequalities with one coherent terminal row -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {U : Type*} [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]

/-- The same source law is used before and after each restart.
The quadratic error constant is allowed to depend on the trial. -/
def nativeRowForcingContract (a T : ℝ) (ν : ℝ → Measure U)
    (P : ℝ → ℝ → (U →ᵇ ℝ) → U →ᵇ ℝ) : Prop :=
  nativeFixedPoleHeat a T ν P → ∀ s b C : ℝ, a ≤ s → s < b → b < T → 0 ≤ C →
    ∀ Y W : ℝ → U →ᵇ ℝ,
    (∀ v w : ℝ, s ≤ v → v < w → w ≤ b → ∀ x,
      |P v w (W v) x - W w x| ≤ C * (w - v) ∧
      P v w (Y v) x - Y w x + (w - v) * W w x ≤ C / 2 * (w - v) ^ 2) →
      let A := fun r => ∫ x, W r x ∂ν r
      ContinuousOn A (Icc s b) ∧ IntervalIntegrable A volume s b ∧
      (∫ r in s..b, A r) ≤ (∫ x, Y b x ∂ν b) - ∫ x, Y s x ∂ν s

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Bounded solutions from each smooth bounded source, with the actual
initial trace. The right endpoint lies inside the smooth time interval. -/
def nativeForcingHeat {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (s b d : ℝ) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) : Prop :=
  ∀ v ∈ Ico s b, ∀ (f : M →ᵇ ℝ) (h : C^∞⟮I, M; ℝ⟯), (∀ x, f x = h x) →
    ∃ u, nativeInteriorHeat S v d u ∧
      ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc v b ×ˢ (univ : Set M)) ∧
      (∀ x, u v x = h x) ∧ (∀ w ∈ Ioc v b, ∀ x, u w x = P v w f x) ∧
      ∃ L : ℝ, ∀ w ∈ Ioc v b, ∀ x, |u w x| ≤ L

/-- Analytic inputs on a proper slab. No spatial energy of the row is used. -/
def nativeForcingSlab {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (s b d : ℝ) : Prop :=
  Ico s d ⊆ D.regular ∧ ∀ v ∈ Ico s b, slabLogLaplacian S v (b - v) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioc v b, ∀ x, -K ≤ metricScalarAt (S.family.metric t) x

/-- Regularity for a single bounded trial through the last proper time. -/
def nativeBoundedTrial (s b d : ℝ) (Y : ℝ → C^∞⟮I, M; ℝ⟯) : Prop :=
  ContinuousOn (fun p : ℝ × M => Y p.1 p.2) (Icc s b ×ˢ (univ : Set M)) ∧
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × M => Y p.1 p.2) (Ioo s d ×ˢ (univ : Set M)) ∧
  ∃ B : ℝ, ∀ t ∈ Icc s b, ∀ x, |Y t x| ≤ B

/-- A lower forcing is enough. Its own residual bound disappears
before any change of cutoff or proper slab. -/
def nativeSmoothForcingContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (a T : ℝ) (ν : ℝ → Measure M)
    (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) : Prop :=
  IsSolutionOn S → nativeFixedPoleHeat a T ν P →
  ∀ s b d : ℝ, a ≤ s → s < b → b < d → d ≤ T →
    nativeForcingSlab S s b d → nativeForcingHeat S s b d P →
    ∀ Y W : ℝ → C^∞⟮I, M; ℝ⟯, nativeBoundedTrial s b d Y → nativeBoundedTrial s b d W →
    (∀ r ∈ Ioc s b, ∀ x,
      W r x ≤ deriv (fun t => Y t x) r - ΔG (S.family.metric r) (Y r) x) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc s b, ∀ x,
      |deriv (fun t => W t x) r - ΔG (S.family.metric r) (W r) x| ≤ C) →
      let A := fun r => ∫ x, W r x ∂ν r
      ContinuousOn A (Icc s b) ∧ IntervalIntegrable A volume s b ∧
      (∫ r in s..b, A r) ≤ (∫ x, Y b x ∂ν b) - ∫ x, Y s x ∂ν s

private lemma forcing_integral {s b C : ℝ} (hs : s ≤ b) (hc : 0 ≤ C) (A Z : ℝ → ℝ)
    (h : ∀ v w : ℝ, s ≤ v → v < w → w ≤ b →
      |A v - A w| ≤ C * (w - v) ∧ (w - v) * A w - C / 2 * (w - v) ^ 2 ≤ Z w - Z v) :
    ContinuousOn A (Icc s b) ∧ IntervalIntegrable A volume s b ∧
      (∫ r in s..b, A r) ≤ Z b - Z s := by
  have hl : LipschitzOnWith ⟨C, hc⟩ A (Icc s b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    rcases lt_trichotomy v w with hlt | he | hgt
    · rw [Real.dist_eq, dist_comm v, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlt.le)]
      exact (h v w hv.1 hlt hw.2).1
    · simp [he]
    rw [dist_comm (A v), Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hgt.le)]
    exact (h w v hw.1 hgt hv.2).1
  have hi {v w} (hv : s ≤ v) (hvw : v ≤ w) (hw : w ≤ b) :
      IntervalIntegrable A volume v w :=
    (hl.continuousOn.mono (Icc_subset_Icc hv hw)).intervalIntegrable_of_Icc hvw
  refine ⟨hl.continuousOn, hi le_rfl hs le_rfl, ?_⟩
  let F := fun w => (∫ r in s..w, A r) - Z w
  have hm : AntitoneOn F (Icc s b) := by
    apply antitoneOn_of_increment_bound (Q := fun w => 2 * C * w)
    intro v w hv hvw hw
    rcases hvw.eq_or_lt with he | hlt
    · simp [he]
    have ih := hi hv hvw hw
    have hu : (∫ r in v..w, A r) ≤ (w - v) * (A w + C * (w - v)) := by
      rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      apply intervalIntegral.integral_mono_on hvw ih intervalIntegrable_const
      intro r hr
      rcases hr.2.eq_or_lt with he | ht
      · rw [he]
        exact le_add_of_nonneg_right (mul_nonneg hc (sub_nonneg.mpr hvw))
      have hd := (le_abs_self _).trans (h r w (hv.trans hr.1) ht hw).1
      exact sub_le_iff_le_add'.mp (hd.trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hr.1 w) hc))
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hi le_rfl hv (hvw.trans hw)) ih
    dsimp only [F]
    linarith only [hu, ha, (h v w hv hlt hw).2, mul_nonneg hc (sq_nonneg (w - v))]
  have hh := hm (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  dsimp only [F] at hh
  rw [intervalIntegral.integral_same] at hh
  linarith only [hh]

private lemma forcing_average {μ : Measure U} [IsProbabilityMeasure μ]
    (u v y w : U →ᵇ ℝ) (C l : ℝ) (h : ∀ x,
      |u x - w x| ≤ C * l ∧ v x - y x + l * w x ≤ C / 2 * l ^ 2) :
    |(∫ x, u x ∂μ) - ∫ x, w x ∂μ| ≤ C * l ∧
    l * (∫ x, w x ∂μ) - C / 2 * l ^ 2 ≤ (∫ x, y x ∂μ) - ∫ x, v x ∂μ := by
  have hi (f : U →ᵇ ℝ) : Integrable f μ := (integrable_const ‖f‖).mono'
    f.continuous.aestronglyMeasurable (ae_of_all _ f.norm_coe_le_norm)
  constructor
  · rw [← integral_sub (hi u) (hi w), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const (C * l))
      (ae_of_all μ fun x => (h x).1)).trans_eq ?_
    simp
  have he := integral_mono (((hi v).sub (hi y)).add ((hi w).const_mul l))
    (integrable_const (C / 2 * l ^ 2)) (fun x => (h x).2)
  have hd : Integrable (fun x => v x - y x) μ := (hi v).sub (hi y)
  have hm : Integrable (fun x => l * w x) μ := (hi w).const_mul l
  change (∫ x, v x - y x + l * w x ∂μ) ≤ ∫ _x, C / 2 * l ^ 2 ∂μ at he
  rw [integral_add hd hm, integral_sub (hi v) (hi y), integral_const_mul,
    integral_const, probReal_univ, one_smul] at he
  linarith only [he]

/-- The pointwise barriers imply an exact integral inequality without any
time regularity hypothesis on the expectations. -/
theorem native_row_forcing (a T : ℝ) (ν : ℝ → Measure U)
    (P : ℝ → ℝ → (U →ᵇ ℝ) → U →ᵇ ℝ) : nativeRowForcingContract a T ν P := by
  intro hν s b C hs hb ht hc Y W h
  apply forcing_integral hb.le hc _ (fun r => ∫ x, Y r x ∂ν r)
  intro v w hv hvw hw
  have ha : v ∈ Ico a T := ⟨hs.trans hv, hvw.trans_le hw |>.trans ht⟩
  have hj : w ∈ Ioo v T := ⟨hvw, hw.trans_lt ht⟩
  have hprob := hν.1 w ⟨ha.1.trans hvw.le, hj.2⟩
  have he := forcing_average (μ := ν w) (P v w (W v)) (P v w (Y v)) (Y w) (W w)
    C (w - v) (h v w hv hvw hw)
  rw [hν.2 v ha w hj, hν.2 v ha w hj] at he
  exact he

open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.DivergenceTheorem
open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
open private heat_slice_dt from RicciFlow.Geometry.Flow.RicciFlow.NativeSlabComparison

local notation "Sc" => C^∞⟮I, M; ℝ⟯
variable {D : RealTimeInterval}

private def forcingField (u Y W : ℝ → Sc) (σ β A C v r : ℝ) : Sc :=
  σ • (u r + (-1 : ℝ) • Y r) + ((r - v) * β) • W r +
    ContMDiffMap.const (-(A * (r - v) + C / 2 * ((r - v) * (r - v))))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private lemma forcing_value (u Y W : ℝ → Sc) (σ β A C v r : ℝ) (x : M) :
    forcingField u Y W σ β A C v r x =
      σ * (u r x - Y r x) + (r - v) * β * W r x -
        (A * (r - v) + C / 2 * (r - v) ^ 2) := by
  change σ * (u r x + -1 * Y r x) + (r - v) * β * W r x +
    -(A * (r - v) + C / 2 * ((r - v) * (r - v))) = _
  rw [neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg, sq]

omit [T2Space M] [SigmaCompactSpace M] in
private lemma forcing_sign (g : SmoothRiemannianMetric I M)
    (u Y W : ℝ → Sc) (σ β A C v r : ℝ) (x : M) (hr : v < r)
    (hu : HasDerivAt (fun t => u t x) (ΔG g (u r) x) r)
    (hy : HasDerivAt (fun t => Y t x) (deriv (fun t => Y t x) r) r)
    (hw : HasDerivAt (fun t => W t x) (deriv (fun t => W t x) r) r)
    (hl : β * W r x - A ≤ σ * (deriv (fun t => Y t x) r - ΔG g (Y r) x))
    (hb : β * (deriv (fun t => W t x) r - ΔG g (W r) x) ≤ C) :
    deriv (fun t => forcingField u Y W σ β A C v t x) r ≤
      ΔG g (forcingField u Y W σ β A C v r) x := by
  have ht := (hasDerivAt_id' r).sub_const v
  have hd := (((hu.add (hy.const_mul (-1))).const_mul σ).add
    ((ht.mul_const β).mul hw)).add ((ht.const_mul A).add ((ht.mul ht).const_mul (C / 2))).neg
  have he : deriv (fun t => forcingField u Y W σ β A C v t x) r =
      σ * (ΔG g (u r) x + -1 * deriv (fun t => Y t x) r) +
      (1 * β * W r x + (r - v) * β * deriv (fun t => W t x) r) +
      -(A * 1 + C / 2 * (1 * (r - v) + (r - v) * 1)) := hd.deriv
  rw [he]
  unfold forcingField
  rw [Δ_g_add, Δ_g_add, laplace_scale, Δ_g_add, laplace_scale, laplace_scale, Δ_g_const]
  linarith only [hl, mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hr.le)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private lemma trial_slices {s b d : ℝ} {Y : ℝ → Sc} (h : nativeBoundedTrial s b d Y) :
    ∃ f : ℝ → M →ᵇ ℝ, ∀ t ∈ Icc s b, ∀ x, f t x = Y t x := by
  classical
  obtain ⟨B, hb⟩ := h.2.2
  exact ⟨fun t => if ht : t ∈ Icc s b then
    BoundedContinuousFunction.ofNormedAddCommGroup (Y t) (Y t).contMDiff.continuous B
      (hb t ht) else 0, fun t ht x => by
        simp only [dite_eq_left ht, BoundedContinuousFunction.coe_ofNormedAddCommGroup]⟩

omit [T2Space M] [SigmaCompactSpace M] in
private lemma forcing_regular (S : SolutionOn (I := I) (M := M) D)
    {s b d v : ℝ} (hv : s ≤ v) {u Y W : ℝ → Sc}
    (hu : nativeInteriorHeat S v d u)
    (hc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc v b ×ˢ (univ : Set M)))
    (hy : nativeBoundedTrial s b d Y) (hw : nativeBoundedTrial s b d W)
    (σ β A C : ℝ) :
    let V := forcingField u Y W σ β A C v
    ContinuousOn (fun p : ℝ × M => V p.1 p.2) (Icc v b ×ˢ (univ : Set M)) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (Ioo v d ×ˢ (univ : Set M)) := by
  have hj : Icc v b ×ˢ (univ : Set M) ⊆ Icc s b ×ˢ univ :=
    prod_mono (Icc_subset_Icc_left hv) Subset.rfl
  have hk : Ioo v d ×ˢ (univ : Set M) ⊆ Ioo s d ×ˢ univ :=
    prod_mono (Ioo_subset_Ioo_left hv) Subset.rfl
  have h1 : Continuous (fun p : ℝ × M => p.1 - v) := continuous_fst.sub continuous_const
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => p.1 - v) :=
    contMDiff_fst.sub contMDiff_const
  exact ⟨((continuousOn_const.mul (hc.add (continuousOn_const.mul (hy.1.mono hj)))).add
    ((h1.mul continuous_const).continuousOn.mul (hw.1.mono hj))).add
      ((continuous_const.mul h1).add (continuous_const.mul (h1.mul h1))).neg.continuousOn,
    ((contMDiffOn_const.mul (hu.1.add (contMDiffOn_const.mul (hy.2.1.mono hk)))).add
      ((h2.mul contMDiff_const).contMDiffOn.mul (hw.2.1.mono hk))).add
        ((contMDiff_const.mul h2).add (contMDiff_const.mul (h2.mul h2))).neg.contMDiffOn⟩

private lemma forcing_step (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {s b d v w : ℝ} (hbd : b < d) (hv : s ≤ v) (hvw : v < w) (hw : w ≤ b)
    (hg : nativeForcingSlab S s b d) {P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ}
    (hp : nativeForcingHeat S s b d P) {Y W : ℝ → Sc}
    (hy : nativeBoundedTrial s b d Y) (hz : nativeBoundedTrial s b d W)
    (f : M →ᵇ ℝ) (hf : ∀ x, f x = Y v x)
    (σ β A C : ℝ) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (h : ∀ r ∈ Ioc s b, ∀ x, β * W r x - A ≤
      σ * (deriv (fun t => Y t x) r - ΔG (S.family.metric r) (Y r) x) ∧
      β * (deriv (fun t => W t x) r - ΔG (S.family.metric r) (W r) x) ≤ C) :
    ∀ x, σ * (P v w f x - Y w x) + (w - v) * β * W w x ≤ A * (w - v) + C / 2 * (w - v) ^ 2 := by
  have hv' : v ∈ Ico s b := ⟨hv, hvw.trans_le hw⟩
  obtain ⟨u, hu, hj, h0, he, L, hL⟩ := hp v hv' f (Y v) hf
  obtain ⟨hl, K, hk, hr⟩ := hg.2 v hv'
  obtain ⟨B, hB⟩ := hy.2.2
  obtain ⟨R, hR⟩ := hz.2.2
  have hm : Ioc v w ⊆ Ioc v b := Ioc_subset_Ioc_right hw
  have ht : Ioc v w ⊆ Ioo v d := fun _ h' => ⟨h'.1, (hm h').2.trans_lt hbd⟩
  have hd : Ioo v d ⊆ Ico s d := fun _ h' => ⟨hv.trans h'.1.le, h'.2⟩
  have hi : Ioc v w ⊆ Ioc s b := fun _ h' => ⟨hv.trans_lt h'.1, (hm h').2⟩
  have hl' : slabLogLaplacian S v (w - v) := by
    obtain ⟨l, N, hN, hn, hcost⟩ := hl
    exact ⟨l, N, hN, hn, fun r h' => hcost r ⟨h'.1, h'.2.trans (sub_le_sub_right hw _)⟩⟩
  have hu' := forcing_regular S hv hu hj hy hz σ β A C
  let V := forcingField u Y W σ β A C v
  have hlast : ∀ x, V w x ≤ 0 := by
    refine native_bounded_comparison S hS v w K
      (|σ| * (L + B) + (b - v) * (|β| * |R|)) (Ioo v d) hvw
      (hg.1 ⟨hv, hv'.2.trans hbd⟩) hk isOpen_Ioo (hd.trans hg.1) ht hl'
      (fun r h' => hr r (hm h')) V
      (hu'.1.mono (prod_mono (Icc_subset_Icc_right hw) Subset.rfl)) hu'.2 ?_ ?_ ?_
    · intro x
      simp [V, forcing_value, h0]
    · intro r h' x
      have hrv := sub_nonneg.mpr h'.1.le
      have hri := Ioc_subset_Icc_self (hi h')
      unfold V
      rw [forcing_value]
      refine (sub_le_self _ (add_nonneg (mul_nonneg ha hrv)
        (mul_nonneg (div_nonneg hc zero_le_two) (sq_nonneg _)))).trans ?_
      apply add_le_add
      · refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
          (add_le_add (hL r (hm h') x) (hB r hri x))) (abs_nonneg _)
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hrv, mul_assoc]
      exact mul_le_mul (sub_le_sub_right (hm h').2 v)
        (mul_le_mul_of_nonneg_left ((hR r hri x).trans (le_abs_self R)) (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (sub_nonneg.mpr hv'.2.le)
    intro r h' x
    have hd' : r ∈ Ioo s d := ⟨(hi h').1, (ht h').2⟩
    exact forcing_sign _ u Y W σ β A C v r x h'.1 (hu.2 r (ht h') x)
      (heat_slice_dt isOpen_Ioo hy.2.1 hd' x) (heat_slice_dt isOpen_Ioo hz.2.1 hd' x)
      (h r (hi h') x).1 (h r (hi h') x).2
  intro x
  have hle := hlast x
  unfold V at hle
  rw [forcing_value, he w ⟨hvw, hw⟩ x] at hle
  exact sub_nonpos.mp hle

private lemma forcing_pair (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {s b d v w : ℝ} (hbd : b < d) (hv : s ≤ v) (hvw : v < w) (hw : w ≤ b)
    (hg : nativeForcingSlab S s b d) {P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ}
    (hp : nativeForcingHeat S s b d P) {Y W : ℝ → Sc}
    (hy : nativeBoundedTrial s b d Y) (hz : nativeBoundedTrial s b d W)
    (f g : M →ᵇ ℝ) (hf : ∀ x, f x = Y v x) (hh : ∀ x, g x = W v x)
    (C : ℝ) (hc : 0 ≤ C)
    (hl : ∀ r ∈ Ioc s b, ∀ x, W r x ≤ deriv (fun t => Y t x) r - ΔG (S.family.metric r) (Y r) x)
    (hb : ∀ r ∈ Ioc s b, ∀ x,
      |deriv (fun t => W t x) r - ΔG (S.family.metric r) (W r) x| ≤ C)
    (x : M) :
    |P v w g x - W w x| ≤ C * (w - v) ∧
      P v w f x - Y w x + (w - v) * W w x ≤ C / 2 * (w - v) ^ 2 := by
  have he (σ : ℝ) (hs : |σ| = 1) : σ * (P v w g x - W w x) ≤ C * (w - v) := by
    have h := forcing_step S hS hbd hv hvw hw hg hp hz hz g hh σ 0 C 0 hc le_rfl
      (fun r hr y => by
        have hm := neg_abs_le (σ * (deriv (fun t => W t y) r - ΔG (S.family.metric r) (W r) y))
        rw [abs_mul, hs, one_mul] at hm
        simp only [zero_mul, zero_sub, le_refl, and_true]
        exact (neg_le_neg (hb r hr y)).trans hm) x
    simpa using h
  refine ⟨abs_le.mpr ⟨by linarith only [he (-1) (by simp)],
    by simpa using he 1 (by simp)⟩, ?_⟩
  simpa using forcing_step S hS hbd hv hvw hw hg hp hy hz f hf 1 1 0 C le_rfl hc
    (fun r hr y => by simpa using And.intro (hl r hr y) (abs_le.mp (hb r hr y)).2) x

/-- Test a bounded lower forcing on the fixed row, without differentiating a density. -/
theorem native_smooth_forcing (S : SolutionOn (I := I) (M := M) D) (a T : ℝ)
    (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) :
    nativeSmoothForcingContract S a T ν P := by
  intro hS hν s b d hs hsb hbd hd hg hp Y W hy hw hl h
  obtain ⟨C, hc, hb⟩ := h
  obtain ⟨f, hf⟩ := trial_slices hy
  obtain ⟨g, hh⟩ := trial_slices hw
  have he := native_row_forcing a T ν P hν s b C hs hsb (hbd.trans_le hd) hc f g
    (fun v w hv hvw hwb x => by
      have hv' : v ∈ Icc s b := ⟨hv, hvw.le.trans hwb⟩
      have hw' : w ∈ Icc s b := ⟨hv.trans hvw.le, hwb⟩
      rw [hh w hw', hf w hw']
      exact forcing_pair S hS hbd hv hvw hwb hg hp hy hw (f v) (g v) (hf v hv') (hh v hv')
        C hc hl hb x)
  let A := fun r => ∫ x, W r x ∂ν r
  have hA : EqOn A (fun r => ∫ x, g r x ∂ν r) (Icc s b) := fun r hr =>
    integral_congr_ae (ae_of_all _ fun x => (hh r hr x).symm)
  have hcont := he.1.congr hA
  refine ⟨hcont, hcont.intervalIntegrable_of_Icc hsb.le, ?_⟩
  have hy' (r) (hr : r ∈ Icc s b) : (∫ x, Y r x ∂ν r) = ∫ x, f r x ∂ν r :=
    integral_congr_ae (ae_of_all _ fun x => (hf r hr x).symm)
  change (∫ r in s..b, A r) ≤ _
  have hi : (∫ r in s..b, A r) = ∫ r in s..b, (∫ x, g r x ∂ν r) :=
    intervalIntegral.integral_congr (by rw [uIcc_of_le hsb.le]; exact hA)
  rw [hi, hy' s (left_mem_Icc.mpr hsb.le), hy' b (right_mem_Icc.mpr hsb.le)]
  exact he.2.2

end DifferentialGeometry.PDE.RicciFlow
end
