/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFrameRadial

/-! # Green transfer by symmetric tangential cutoffs -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- The real tangential trace in an orthonormal complex frame. -/
def nativeDiscPlaneTrace {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] {j : ℕ}
    (v : N → Fin j → N) (f : N → ℝ) (z : N) : ℝ :=
  ∑ i, 2 * nativeDiscLevi f z (v z i)

/-- Compact Green on the smooth part. Only the second
function needs compact support relative to the piece,
away from the ambient boundary. -/
def nativeDiscCompactGreen {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    [MeasurableSpace N] {j : ℕ} (μ : Measure N) (v : N → Fin j → N) (S K : Set N) : Prop :=
  let T := nativeDiscPlaneTrace v
  ∀ f g : N → ℝ, (∀ z ∈ S, ContDiffAt ℝ ∞ f z) → (∀ z ∈ S, ContDiffAt ℝ ∞ g z) →
    (∃ D : Set N, IsCompact D ∧ D ⊆ S ∩ interior K ∧ ∀ z ∈ S, g z ≠ 0 → z ∈ D) →
    Integrable (fun z => f z * T g z) μ ∧ Integrable (fun z => g z * T f z) μ ∧
      (∫ z, f z * T g z ∂μ) = ∫ z, g z * T f z ∂μ

/-- A bounded subharmonic exhaustion on the same piece.
Convergence of the first differential is pointwise. -/
def nativeDiscCutGreen {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    [MeasurableSpace N] (S K : Set N) (x : N) : Prop :=
  ∃ (μ : Measure N) (j : ℕ) (c : ℝ) (v : N → Fin j → N),
    IsFiniteMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ S) ∧ 0 < j ∧ 0 < c ∧
    (∀ i, Measurable (fun z => v z i)) ∧ (∀ᵐ z ∂μ, Orthonormal ℂ (v z)) ∧
    (∀ᶠ y in 𝓝[S] x, ∀ᶠ t in 𝓝[>] (0 : ℝ), c * t ^ (2 * j) ≤ μ.real (Metric.ball y t)) ∧
    nativeDiscCompactGreen μ v S K ∧
    ∃ χ : ℕ → N → ℝ,
      (∀ m, (∃ D : Set N, IsCompact D ∧ D ⊆ S ∧ ∀ z ∈ S, χ m z ≠ 0 → z ∈ D) ∧
        (∀ z ∈ S, ContDiffAt ℝ ∞ (χ m) z ∧ χ m z ∈ Icc 0 1) ∧
        (∀ᵐ z ∂μ, 0 ≤ nativeDiscPlaneTrace v (χ m) z)) ∧
      ∀ z ∈ S, Tendsto (fun m => χ m z) atTop (𝓝 1) ∧
        Tendsto (fun m => fderiv ℝ (χ m) z) atTop (𝓝 0)

/-- Remove the auxiliary boundary with a finite measure
and compact Green identities. No uniform derivative bound
on the exhaustion is assumed. -/
def nativeDiscCutStokesContract : Prop :=
  ∀ {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N] [FiniteDimensional ℂ N]
    [MeasurableSpace N] [BorelSpace N] (S K : Set N) (x : N),
    S ⊆ K → IsCompact K → nativeDiscCutGreen S K x → nativeDiscFrameGreen S K x

private lemma flux_limit {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : ℕ → X → ℝ) (hi : ∀ n, Integrable (f n) μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0))
    (B : ℝ) (hb : ∀ n, ∃ G : X → ℝ, Integrable G μ ∧ (∫ x, G x ∂μ) ≤ B ∧
      ∀ᵐ x ∂μ, (f n x) ^ 2 ≤ G x) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let c := (|B| + 1) / (ε / 2)
  have hc : 0 < c := by unfold c; positivity
  have hb' : B < c * (ε / 2) := by
    unfold c
    rw [div_mul_cancel₀ _ (by positivity)]
    linarith only [le_abs_self B]
  let g := fun n x => min |f n x| c
  have hg (n) : Integrable (g n) μ := (hi n).abs.inf (integrable_const _)
  have hl : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => c)
      (fun n => (hg n).aestronglyMeasurable) (integrable_const _)
    · intro n
      exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) hc.le : 0 ≤ g n x)]
        exact min_le_right _ _
    filter_upwards [ht] with x hx
    simpa [g, min_eq_left hc.le] using hx.abs.min (tendsto_const_nhds (x := c))
  rw [integral_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds (half_pos hε))] with n hn
  obtain ⟨G, hG, hB, hsq⟩ := hb n
  have hle : c * ∫ x, |f n x| ∂μ ≤ (∫ x, G x ∂μ) + c * ∫ x, g n x ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hG ((hg n).const_mul c)]
    apply integral_mono_ae ((hi n).abs.const_mul _) (hG.add ((hg n).const_mul c))
    filter_upwards [hsq] with x hx
    change c * |f n x| ≤ G x + c * min |f n x| c
    rcases le_total |f n x| c with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_left ((sq_nonneg _).trans hx)
    rw [min_eq_right h]
    nlinarith only [hx, sq_abs (f n x), mul_le_mul_of_nonneg_right h (abs_nonneg (f n x)),
      sq_nonneg c]
  rw [dist_zero_right]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  simp only [Real.norm_eq_abs]
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only [hle, hB, hb', mul_lt_mul_of_pos_left hn hc]

section Tangential

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] {j : ℕ}

private def mixedAt (f g : N → ℝ) (x u : N) : ℝ :=
  fderiv ℝ f x u * fderiv ℝ g x u +
    fderiv ℝ f x (Complex.I • u) * fderiv ℝ g x (Complex.I • u)

private def mixed (v : N → Fin j → N) (f g : N → ℝ) (x : N) : ℝ :=
  ∑ i, mixedAt f g x (v x i)

private lemma pair_rule (f g : N → ℝ) (x u : N)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    let H := fun (a : N → ℝ) => fderiv ℝ (fderiv ℝ a) x u u
    H (f * g) = f x * H g + g x * H f + 2 * (fderiv ℝ f x u * fderiv ℝ g x u) := by
  intro H
  have he : fderiv ℝ (f * g) =ᶠ[𝓝 x] fun y =>
      f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp),
      (hg.of_le (m := 1) (by simp)).eventually (by simp)] with y hy hy'
    exact fderiv_mul hy.differentiableAt_one hy'.differentiableAt_one
  have hf' := (hf.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have hg' := (hg.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have hd := (((hf.differentiableAt (by simp)).hasFDerivAt.smul hg'.hasFDerivAt).add
    ((hg.differentiableAt (by simp)).hasFDerivAt.smul hf'.hasFDerivAt)).fderiv
  unfold H
  rw [he.fderiv_eq]
  erw [hd]
  simp
  ring

private lemma trace_product (v : N → Fin j → N) (f g : N → ℝ) (x : N)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    nativeDiscPlaneTrace v (f * g) x =
      f x * nativeDiscPlaneTrace v g x + g x * nativeDiscPlaneTrace v f x +
        2 * mixed v f g x := by
  unfold nativeDiscPlaneTrace mixed
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold nativeDiscLevi mixedAt
  dsimp only
  have hr := pair_rule f g x (v x i) hf hg
  have hi := pair_rule f g x (Complex.I • v x i) hf hg
  dsimp only at hr hi
  rw [hr, hi]
  ring

end Tangential

section Bounds

variable {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
  [FiniteDimensional ℂ N] [MeasurableSpace N] [BorelSpace N] {j : ℕ}

private lemma trace_integrable (v : N → Fin j → N) (μ : Measure N) [IsFiniteMeasure μ]
    (K : Set N) (hk : IsCompact K) (ha : ∀ᵐ x ∂μ, x ∈ K)
    (hm : ∀ i, Measurable (fun x => v x i)) (hv : ∀ᵐ x ∂μ, Orthonormal ℂ (v x))
    (w g : N → ℝ) (hw : ∀ x ∈ K, ContDiffAt ℝ ∞ w x) (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) :
    Integrable (fun z => w z * nativeDiscPlaneTrace v g z) μ := by
  let H := fderiv ℝ (fderiv ℝ g)
  have hc : ContinuousOn H K := fun x hx =>
    (((hg x hx).fderiv_right (m := 1) (by simp)).fderiv_right
      (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hw' : ContinuousOn w K := fun x hx => (hw x hx).continuousAt.continuousWithinAt
  obtain ⟨A, hA⟩ := hk.exists_bound_of_continuousOn hw'
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn hc
  have hwμ : AEStronglyMeasurable w μ := by
    have h := hw'.aestronglyMeasurable (μ := μ) hk.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem ha] at h
  have hH : Measurable H := measurable_fderiv ℝ _
  have hpair (u : N → N) (hu : Measurable u) (hu' : ∀ᵐ x ∂μ, ‖u x‖ = 1) :
      Integrable (fun z => w z * H z (u z) (u z)) μ := by
    have hm' : Measurable (fun z => H z (u z) (u z)) := by
      have hv' : Continuous (fun q : (N →L[ℝ] N →L[ℝ] ℝ) × N => q.1 q.2 q.2) :=
        (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
      exact hv'.measurable.comp (hH.prodMk hu)
    apply (Integrable.of_bound hwμ A (ha.mono fun z hz => hA z hz)).mul_bdd
      hm'.aestronglyMeasurable (c := B)
    filter_upwards [ha, hu'] with z hz hu''
    refine ((H z (u z)).le_opNorm (u z)).trans ?_
    rw [hu'', mul_one]
    exact ((H z).le_opNorm (u z)).trans (by rw [hu'', mul_one]; exact hB z hz)
  have he (z) : w z * nativeDiscPlaneTrace v g z =
      ∑ i, (w z * H z (v z i) (v z i) +
        w z * H z (Complex.I • v z i) (Complex.I • v z i)) := by
    unfold nativeDiscPlaneTrace
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold nativeDiscLevi H
    dsimp only
    ring
  simp_rw [he]
  refine integrable_finsetSum _ fun i _ => (hpair _ (hm i)
    (hv.mono fun z hz => hz.norm_eq_one i)).add ?_
  apply hpair _ (measurable_const.smul (hm i))
  filter_upwards [hv] with z hz
  change ‖Complex.I • v z i‖ = 1
  rw [norm_smul, Complex.norm_I, hz.norm_eq_one, one_mul]

end Bounds

section Estimates

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] {j : ℕ}

private lemma plane_germ (v : N → Fin j → N) {f g : N → ℝ} {x : N}
    (h : f =ᶠ[𝓝 x] g) : nativeDiscPlaneTrace v f x = nativeDiscPlaneTrace v g x := by
  unfold nativeDiscPlaneTrace nativeDiscLevi
  rw [(h.fderiv (𝕜 := ℝ)).fderiv_eq]

private lemma plate (K W : Set N) [FiniteDimensional ℂ N] (hw : IsCompact W)
    (hs : W ⊆ interior K) :
    ∃ b : N → ℝ, ContDiff ℝ ∞ b ∧ tsupport b ⊆ interior K ∧ (∀ x, b x ∈ Icc 0 1) ∧
      ∀ x ∈ W, b =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨U, hu, hwu, hus, huc⟩ := exists_open_between_and_isCompact_closure hw isOpen_interior hs
  obtain ⟨V, hv, huv, hvs, _⟩ :=
    exists_open_between_and_isCompact_closure huc isOpen_interior hus
  obtain ⟨b, hb, hr, he, h1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hv isClosed_closure huv
  refine ⟨b, hb, by rw [tsupport, he]; exact hvs, fun x => hr (mem_range_self x), ?_⟩
  intro x hx
  filter_upwards [hu.mem_nhds (hwu hx)] with z hz
  exact (h1 z).mp (subset_closure hz)

private lemma mixed_limit (v : N → Fin j → N) (g : N → ℝ) (χ : ℕ → N → ℝ) (z : N)
    (hd : Tendsto (fun m => fderiv ℝ (χ m) z) atTop (𝓝 0)) :
    Tendsto (fun m => mixed v (χ m) g z) atTop (𝓝 0) := by
  have he (u : N) : Tendsto (fun m => fderiv ℝ (χ m) z u) atTop (𝓝 0) :=
    (ContinuousLinearMap.apply ℝ ℝ u).continuous.continuousAt.tendsto.comp hd
  have hi (u : N) : Tendsto (fun m => mixedAt (χ m) g z u) atTop (𝓝 0) := by
    simpa only [mixedAt, zero_mul, zero_add] using
      ((he u).mul_const (fderiv ℝ g z u)).add
        ((he (Complex.I • u)).mul_const (fderiv ℝ g z (Complex.I • u)))
  simpa only [mixed, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i _ => hi (v z i))

private lemma mixed_positive (f : N → ℝ) (x u : N) : 0 ≤ mixedAt f f x u := by
  unfold mixedAt
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma square_positive (v : N → Fin j → N) (f : N → ℝ) (z : N)
    (hf : ContDiffAt ℝ ∞ f z) (hp : 0 ≤ f z) (ht : 0 ≤ nativeDiscPlaneTrace v f z) :
    0 ≤ nativeDiscPlaneTrace v (f * f) z ∧
      mixed v f f z ≤ nativeDiscPlaneTrace v (f * f) z := by
  have h : 0 ≤ mixed v f f z := Finset.sum_nonneg fun i _ => mixed_positive _ _ _
  rw [trace_product v f f z hf hf]
  constructor <;> linarith only [h, mul_nonneg hp ht]

end Estimates

section Flux

variable {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N] {j : ℕ}

private lemma mixed_bound (v : N → Fin j → N) (χ g : N → ℝ) (z : N) (B E : ℝ)
    (hv : Orthonormal ℂ (v z)) (hg : ‖fderiv ℝ g z‖ ≤ B) (he : mixed v χ χ z ≤ E) :
    |mixed v χ g z| ≤ j * (2 * (Real.sqrt E * B)) := by
  have h (i : Fin j) : mixedAt χ χ z (v z i) ≤ E :=
    (Finset.single_le_sum (f := fun k => mixedAt χ χ z (v z k))
      (fun k _ => mixed_positive χ z (v z k)) (Finset.mem_univ i)).trans he
  have ht (u : N) (hu : ‖u‖ = 1) (hd : (fderiv ℝ χ z u) ^ 2 ≤ E) :
      |fderiv ℝ χ z u * fderiv ℝ g z u| ≤ Real.sqrt E * B := by
    rw [abs_mul]
    apply mul_le_mul _ _ (abs_nonneg _) (Real.sqrt_nonneg E)
    · exact Real.abs_le_sqrt hd
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ g z).le_opNorm u).trans (by rwa [hu, mul_one])
  unfold mixed
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb (i : Fin j) : |mixedAt χ g z (v z i)| ≤ 2 * (Real.sqrt E * B) := by
    have hi := h i
    unfold mixedAt at hi ⊢
    rw [two_mul]
    refine (abs_add_le _ _).trans (add_le_add
      (ht _ (hv.norm_eq_one i) ?_) (ht _ ?_ ?_))
    · rw [sq]
      exact (le_add_of_nonneg_right (mul_self_nonneg _)).trans hi
    · rw [norm_smul, Complex.norm_I, hv.norm_eq_one, one_mul]
    rw [sq]
    exact (le_add_of_nonneg_left (mul_self_nonneg _)).trans hi
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i)

private def cutError (v : N → Fin j → N) (w g χ : N → ℝ) (z : N) : ℝ :=
  2 * χ z * (w z * mixed v χ g z - g z * mixed v χ w z)

private lemma error_bound (v : N → Fin j → N) (w g χ : N → ℝ) (z : N) (B b : ℝ)
    (hv : Orthonormal ℂ (v z)) (hc : ContDiffAt ℝ ∞ χ z) (hp : χ z ∈ Icc 0 1)
    (ht : 0 ≤ nativeDiscPlaneTrace v χ z)
    (hw : |w z| ≤ B) (hg : |g z| ≤ B)
    (hdw : ‖fderiv ℝ w z‖ ≤ B) (hdg : ‖fderiv ℝ g z‖ ≤ B)
    (hb : 0 ≤ b) (he : z ∈ tsupport g → b = 1) :
    (cutError v w g χ z) ^ 2 ≤ (8 * j * B ^ 2) ^ 2 * (b * nativeDiscPlaneTrace v (χ * χ) z) := by
  let E := nativeDiscPlaneTrace v (χ * χ) z
  obtain ⟨hE, hE'⟩ := square_positive v χ z hc hp.1 ht
  change 0 ≤ E at hE
  have hB := (abs_nonneg _).trans hw
  by_cases hz : z ∈ tsupport g
  · rw [he hz, one_mul]
    have h₁ := mixed_bound v χ g z B E hv hdg hE'
    have h₂ := mixed_bound v χ w z B E hv hdw hE'
    have hu : |cutError v w g χ z| ≤ 8 * j * B ^ 2 * Real.sqrt E := by
      rw [cutError, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hp.1)]
      refine (mul_le_mul (show 2 * χ z ≤ 2 by linarith only [hp.2]) (abs_sub _ _)
        (abs_nonneg _) (by norm_num)).trans ?_
      rw [abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul hw h₁ (abs_nonneg _) hB) (mul_le_mul hg h₂ (abs_nonneg _) hB))
        (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
    have hh := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt hE] at hh
  have hzero : g =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hz
  have hmix : mixed v χ g z = 0 := by
    simp [mixed, mixedAt, hzero.fderiv_eq]
  have hz' : cutError v w g χ z = 0 := by simp [cutError, hmix, hzero.eq_of_nhds]
  rw [hz', zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg hb hE)

end Flux

section Compact

variable {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N] [FiniteDimensional ℂ N]
  [MeasurableSpace N] [BorelSpace N] {j : ℕ} {μ : Measure N} {v : N → Fin j → N}
  {S K : Set N}

omit [InnerProductSpace ℂ N] [FiniteDimensional ℂ N] [MeasurableSpace N] [BorelSpace N] in
private lemma restrict_support {χ g : N → ℝ}
    (hd : ∃ D : Set N, IsCompact D ∧ D ⊆ S ∧ ∀ z ∈ S, χ z ≠ 0 → z ∈ D)
    (hg : tsupport g ⊆ interior K) :
    ∃ D : Set N, IsCompact D ∧ D ⊆ S ∩ interior K ∧
      ∀ z ∈ S, (χ * g) z ≠ 0 → z ∈ D := by
  obtain ⟨D, hc, hs, he⟩ := hd
  refine ⟨D ∩ tsupport g, hc.inter_right (isClosed_tsupport _), inter_subset_inter hs hg, ?_⟩
  intro z hz h
  exact ⟨he z hz (left_ne_zero_of_mul h),
    subset_closure (show z ∈ Function.support g from right_ne_zero_of_mul h)⟩

omit [BorelSpace N] in
private lemma cut_energy (hk : IsCompact K) (ha : ∀ᵐ z ∂μ, z ∈ S)
    (hc : nativeDiscCompactGreen μ v S K) (b χ : N → ℝ)
    (hb : ContDiff ℝ ∞ b) (hbs : tsupport b ⊆ interior K)
    (hi : Integrable (nativeDiscPlaneTrace v b) μ)
    (hd : ∃ D : Set N, IsCompact D ∧ D ⊆ S ∧ ∀ z ∈ S, χ z ≠ 0 → z ∈ D)
    (hχ : ∀ z ∈ S, ContDiffAt ℝ ∞ χ z ∧ χ z ∈ Icc 0 1) :
    let T := nativeDiscPlaneTrace v
    Integrable (fun z => b z * T (χ * χ) z) μ ∧
    (∫ z, b z * T (χ * χ) z ∂μ) ≤ ∫ z, |T b z| ∂μ := by
  intro T
  have hbk := hk.of_isClosed_subset (isClosed_tsupport b) (hbs.trans interior_subset)
  obtain ⟨a, h₁, h₂, h₃, h₄⟩ := plate K _ hbk hbs
  let G := (χ * χ) * a
  have hd' : ∃ D : Set N, IsCompact D ∧ D ⊆ S ∧ ∀ z ∈ S, (χ * χ) z ≠ 0 → z ∈ D := by
    obtain ⟨D, hD, hs, h⟩ := hd
    exact ⟨D, hD, hs, fun z hz hn => h z hz (left_ne_zero_of_mul hn)⟩
  obtain ⟨hG, hG', he⟩ := hc b G (fun _ _ => hb.contDiffAt)
    (fun z hz => ((hχ z hz).1.mul (hχ z hz).1).mul h₁.contDiffAt)
    (restrict_support hd' h₂)
  have heq : (fun z => b z * T G z) = fun z => b z * T (χ * χ) z := by
    funext z
    by_cases hz : b z = 0
    · simp only [hz, zero_mul]
    have h : G =ᶠ[𝓝 z] (χ * χ) := by
      filter_upwards [h₄ z (subset_closure (show z ∈ Function.support b from hz))] with u hu
      rw [show G u = (χ * χ) u * a u from rfl, hu, mul_one]
    exact congrArg (b z * ·) (plane_germ v h)
  rw [← heq]
  refine ⟨hG, he.trans_le (integral_mono_ae hG' hi.abs ?_)⟩
  filter_upwards [ha] with z hz
  have hχz := (hχ z hz).2
  have hgz : G z ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (mul_self_nonneg _) (h₃ z).1, (mul_le_of_le_one_right
      (mul_self_nonneg _) (h₃ z).2).trans ((mul_le_of_le_one_right hχz.1 hχz.2).trans hχz.2)⟩
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) hgz.1).trans
    (mul_le_of_le_one_left (abs_nonneg _) hgz.2)

end Compact

section Cancellation

variable {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
  [MeasurableSpace N] {j : ℕ} {μ : Measure N} {v : N → Fin j → N}
  {S K : Set N}

private lemma cancellation (ha : ∀ᵐ z ∂μ, z ∈ S) (hc : nativeDiscCompactGreen μ v S K)
    (w g χ : N → ℝ) (hw : ∀ z ∈ S, ContDiffAt ℝ ∞ w z)
    (hg : ∀ z ∈ S, ContDiffAt ℝ ∞ g z) (hgs : tsupport g ⊆ interior K)
    (hd : ∃ D : Set N, IsCompact D ∧ D ⊆ S ∧ ∀ z ∈ S, χ z ≠ 0 → z ∈ D)
    (hχ : ∀ z ∈ S, ContDiffAt ℝ ∞ χ z ∧ χ z ∈ Icc 0 1)
    (hm : AEStronglyMeasurable χ μ) :
    let T := nativeDiscPlaneTrace v
    let D := fun z => w z * T g z - g z * T w z
    Integrable D μ →
    Integrable (cutError v w g χ) μ ∧
      (∫ z, cutError v w g χ z ∂μ) = -(∫ z, χ z ^ 2 * D z ∂μ) := by
  intro T D hD
  obtain ⟨h₁, h₂, he⟩ := hc (χ * w) (χ * g)
    (fun z hz => (hχ z hz).1.mul (hw z hz))
    (fun z hz => (hχ z hz).1.mul (hg z hz)) (restrict_support hd hgs)
  have hi : Integrable (fun z => χ z ^ 2 * D z) μ := by
    have hm' : AEStronglyMeasurable (fun z => χ z ^ 2) μ := by
      simp only [sq]
      exact hm.mul hm
    apply hD.bdd_mul hm' (c := 1)
    filter_upwards [ha] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hχ z hz).2.1 (hχ z hz).2.2
  have h : cutError v w g χ =ᵐ[μ] fun z =>
      ((χ * w) z * T (χ * g) z - (χ * g) z * T (χ * w) z) - χ z ^ 2 * D z := by
    filter_upwards [ha] with z hz
    dsimp only [cutError, D, T]
    rw [trace_product v χ g z (hχ z hz).1 (hg z hz),
      trace_product v χ w z (hχ z hz).1 (hw z hz), Pi.mul_apply, Pi.mul_apply]
    ring
  refine ⟨(((h₁.sub h₂).sub hi).congr h.symm), ?_⟩
  rw [integral_congr_ae h]
  refine (integral_sub (h₁.sub h₂) hi).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub h₁ h₂, he, sub_self, zero_sub]

end Cancellation

section Passage

variable {N : Type*} [NormedAddCommGroup N] [MeasurableSpace N] [BorelSpace N]
  {μ : Measure N} {S : Set N}

private lemma cut_meas (ha : ∀ᵐ z ∂μ, z ∈ S) (χ : ℕ → N → ℝ)
    (hd : ∀ m, ∃ D : Set N, IsCompact D ∧ D ⊆ S ∧ ∀ z ∈ S, χ m z ≠ 0 → z ∈ D)
    (hc : ∀ m, ContinuousOn (χ m) S)
    (hl : ∀ z ∈ S, Tendsto (fun m => χ m z) atTop (𝓝 1)) (m : ℕ) :
    AEStronglyMeasurable (χ m) μ := by
  choose D hD hs he using hd
  have hu : S = ⋃ i, D i := by
    refine Subset.antisymm (fun z hz => ?_) (iUnion_subset hs)
    obtain ⟨i, hi⟩ := ((hl z hz).eventually (lt_mem_nhds zero_lt_one)).exists
    exact mem_iUnion.mpr ⟨i, he i z hz (ne_of_gt hi)⟩
  have hS : MeasurableSet S := by
    rw [hu]
    exact MeasurableSet.iUnion fun i => (hD i).measurableSet
  have h := (hc m).aestronglyMeasurable (μ := μ) hS
  rwa [Measure.restrict_eq_self_of_ae_mem ha] at h

omit [NormedAddCommGroup N] [BorelSpace N] in
private lemma cut_limit {D : N → ℝ} (hD : Integrable D μ) (ha : ∀ᵐ z ∂μ, z ∈ S)
    (χ : ℕ → N → ℝ) (hm : ∀ m, AEStronglyMeasurable (χ m) μ)
    (hb : ∀ m, ∀ z ∈ S, χ m z ∈ Icc 0 1)
    (hl : ∀ z ∈ S, Tendsto (fun m => χ m z) atTop (𝓝 1)) :
    Tendsto (fun m => ∫ z, χ m z ^ 2 * D z ∂μ) atTop (𝓝 (∫ z, D z ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => ‖D z‖) _ hD.norm
  · intro m
    filter_upwards [ha] with z hz
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hb m z hz).1 (hb m z hz).2)
  · filter_upwards [ha] with z hz
    simpa using ((hl z hz).pow 2).mul_const (D z)
  intro m
  simp only [sq]
  exact ((hm m).mul (hm m)).mul hD.aestronglyMeasurable

end Passage

private lemma jet_bound {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    {K : Set N} (hk : IsCompact K) (w : N → ℝ) (hw : ∀ z ∈ K, ContDiffAt ℝ ∞ w z) :
    ∃ A : ℝ, ∀ z ∈ K, |w z| ≤ A ∧ ‖fderiv ℝ w z‖ ≤ A := by
  have h : ContinuousOn w K := fun z hz => (hw z hz).continuousAt.continuousWithinAt
  have h' : ContinuousOn (fderiv ℝ w) K := fun z hz =>
    ((hw z hz).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨a, ha⟩ := hk.exists_bound_of_continuousOn h
  obtain ⟨b, hb⟩ := hk.exists_bound_of_continuousOn h'
  exact ⟨max a b, fun z hz => ⟨(ha z hz).trans (le_max_left _ _),
    (hb z hz).trans (le_max_right _ _)⟩⟩

private lemma error_limit {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    [FiniteDimensional ℂ N] [MeasurableSpace N] {j : ℕ}
    {μ : Measure N} [IsFiniteMeasure μ] {v : N → Fin j → N}
    {S K : Set N} (hk : IsCompact K) (ha : ∀ᵐ z ∂μ, z ∈ S)
    (hsk : S ⊆ K) (hv : ∀ᵐ z ∂μ, Orthonormal ℂ (v z)) (hc : nativeDiscCompactGreen μ v S K)
    (w g b : N → ℝ) (hw : ∀ z ∈ K, ContDiffAt ℝ ∞ w z) (hg : ContDiff ℝ ∞ g)
    (hb : ContDiff ℝ ∞ b) (hbs : tsupport b ⊆ interior K) (hp : ∀ z, b z ∈ Icc 0 1)
    (he : ∀ z ∈ tsupport g, b =ᶠ[𝓝 z] fun _ => 1)
    (hib : Integrable (nativeDiscPlaneTrace v b) μ)
    (χ : ℕ → N → ℝ)
    (hχ : ∀ m, (∃ D : Set N, IsCompact D ∧ D ⊆ S ∧ ∀ z ∈ S, χ m z ≠ 0 → z ∈ D) ∧
        (∀ z ∈ S, ContDiffAt ℝ ∞ (χ m) z ∧ χ m z ∈ Icc 0 1) ∧
        (∀ᵐ z ∂μ, 0 ≤ nativeDiscPlaneTrace v (χ m) z))
    (hl : ∀ z ∈ S, Tendsto (fun m => χ m z) atTop (𝓝 1) ∧
        Tendsto (fun m => fderiv ℝ (χ m) z) atTop (𝓝 0))
    (hi : ∀ m, Integrable (cutError v w g (χ m)) μ) :
    Tendsto (fun m => ∫ z, cutError v w g (χ m) z ∂μ) atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := jet_bound hk w hw
  obtain ⟨C, hC⟩ := jet_bound hk g (fun _ _ => hg.contDiffAt)
  let B := max A C
  let R := (8 * j * B ^ 2) ^ 2
  refine flux_limit μ _ hi ?_ (R * ∫ z, |nativeDiscPlaneTrace v b z| ∂μ) ?_
  · filter_upwards [ha] with z hz
    obtain ⟨h, h'⟩ := hl z hz
    simpa [cutError] using (h.const_mul 2).mul
      (((mixed_limit v g χ z h').const_mul (w z)).sub
        ((mixed_limit v w χ z h').const_mul (g z)))
  intro m
  obtain ⟨hd, h₀, ht⟩ := hχ m
  obtain ⟨hi', hle⟩ := cut_energy hk ha hc b (χ m) hb hbs hib hd h₀
  refine ⟨_, hi'.const_mul R, ?_, ?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  filter_upwards [ha, hv, ht] with z hz hz' ht'
  have h₁ := hA z (hsk hz)
  have h₂ := hC z (hsk hz)
  exact error_bound v w g (χ m) z B (b z) hz' (h₀ z hz).1 (h₀ z hz).2 ht'
    (h₁.1.trans (le_max_left _ _)) (h₂.1.trans (le_max_right _ _))
    (h₁.2.trans (le_max_left _ _)) (h₂.2.trans (le_max_right _ _))
    (hp z).1 (fun hz => (he z hz).eq_of_nhds)

/-- Apply compact Green to both functions cut by the same factor.
The errors have uniformly bounded square integrals and vanish pointwise. -/
theorem native_disc_cut_stokes : nativeDiscCutStokesContract := by
  intro N _ _ _ _ _ S K x hsk hk h
  obtain ⟨μ, j, c, v, hμ, ha, hj, hc, hm, hv, hd, hgreen, χ, hχ, hl⟩ := h
  refine ⟨μ, j, c, v, hμ, ha, hj, hc, hm, hv, hd, ?_⟩
  intro T w g hw hg hgs
  have ha' : ∀ᵐ z ∂μ, z ∈ K := ha.mono fun _ hz => hsk hz
  have hi := trace_integrable v μ K hk ha' hm hv
  have hg' : ∀ z ∈ K, ContDiffAt ℝ ∞ g z := fun _ _ => hg.contDiffAt
  have h₁ := hi w g hw hg'
  have h₂ := hi g w hg' hw
  let D := fun z => w z * nativeDiscPlaneTrace v g z - g z * nativeDiscPlaneTrace v w z
  have hD : Integrable D μ := h₁.sub h₂
  have hχm := cut_meas ha χ (fun m => (hχ m).1)
    (fun m z hz => ((hχ m).2.1 z hz).1.continuousAt.continuousWithinAt)
    (fun z hz => (hl z hz).1)
  have hid (m : ℕ) := cancellation ha hgreen w g (χ m) (fun z hz => hw z (hsk hz))
    (fun _ _ => hg.contDiffAt) hgs (hχ m).1 (hχ m).2.1 (hχm m) hD
  have hwc := hk.of_isClosed_subset (isClosed_tsupport g) (hgs.trans interior_subset)
  obtain ⟨b, hb, hbs, hp, he⟩ := plate K _ hwc hgs
  have hib : Integrable (nativeDiscPlaneTrace v b) μ := by
    simpa using hi (fun _ => 1) b (fun _ _ => contDiffAt_const) (fun _ _ => hb.contDiffAt)
  have hzero := error_limit hk ha hsk hv hgreen w g b hw hg hb hbs hp he hib χ hχ hl
    (fun m => (hid m).1)
  have hlim := cut_limit hD ha χ hχm (fun m z hz => ((hχ m).2.1 z hz).2)
    (fun z hz => (hl z hz).1)
  have hsum := tendsto_nhds_unique hzero
    (hlim.neg.congr' (Eventually.of_forall fun m => (hid m).2.symm))
  have hz : (∫ z, D z ∂μ) = 0 := neg_eq_zero.mp hsum.symm
  unfold D at hz
  rw [integral_sub h₁ h₂] at hz
  exact sub_eq_zero.mp hz

end DifferentialGeometry.PDE.RicciFlow
end
