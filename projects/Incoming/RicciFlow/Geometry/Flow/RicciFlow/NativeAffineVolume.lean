/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLogLine

/-! # Variation of the two-factor projective volume -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- On a complex plane of dimension n+1 the affine factors have
multiplicities n and one. The coefficient bound can depend on the
fixed scale and center. No uniform positive lower bound enters. -/
def nativeAffineVolumeContract : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (n : ℕ) (a b : X → ℝ) (C : ℝ), Measurable a → Measurable b →
    (∀ x, 0 < a x ∧ a x ≤ C ∧ 0 < b x ∧ b x ≤ C) →
    let A := fun (s : ℝ) x => 1 - s + s * a x
    let B := fun (s : ℝ) x => 1 - s + s * b x
    let K := fun s x => A s x ^ n * B s x
    let σ := fun s => μ.withDensity (fun x => ENNReal.ofReal (K s x))
    let R := fun s x => (n : ℝ) * ((a x - 1) / A s x) + (b x - 1) / B s x
    let T := fun s x => (n : ℝ) / A s x + 1 / B s x
    σ 0 = μ ∧ (∀ s ∈ Icc (0 : ℝ) 1, IsFiniteMeasure (σ s)) ∧
    (∀ f : X → ℝ, Integrable f μ →
      ContinuousOn (fun s => ∫ x, f x ∂σ s) (Icc 0 1) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, Integrable (fun x => f x * R s x) (σ s) ∧
        HasDerivAt (fun v => ∫ x, f x ∂σ v) (∫ x, f x * R s x ∂σ s) s) ∧
    ((∀ s ∈ Ioo (0 : ℝ) 1, (∫ x, R s x ∂σ s) = 0) →
      (∀ s ∈ Icc (0 : ℝ) 1, (σ s).real univ = μ.real univ) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, Integrable (T s) (σ s) ∧
        (∫ x, T s x ∂σ s) = (n + 1 : ℝ) * μ.real univ)

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Test the signed polynomial for all real parameters. Require the
logarithmic rate only where every factor is positive. -/
private def VolumeRate (μ : Measure X) (K R : ℝ → X → ℝ) : Prop :=
  ∀ f : X → ℝ, Integrable f μ →
    (∀ s : ℝ, Integrable (fun x => K s x * f x) μ) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, Integrable (fun x => K s x * (f x * R s x)) μ ∧
      HasDerivAt (fun v => ∫ x, K v x * f x ∂μ) (∫ x, K s x * (f x * R s x) ∂μ) s

private theorem factor_pos {s a : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ha : 0 < a) :
    0 < 1 - s + s * a := by
  rcases hs.1.eq_or_lt with h | h
  · simp [← h]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hs.2) (mul_pos h ha)

private theorem rate_mul {K R : ℝ → X → ℝ} (hr : VolumeRate μ K R)
    {a : X → ℝ} {C : ℝ} (ha : Measurable a) (hc : ∀ x, 0 < a x ∧ a x ≤ C) :
    VolumeRate μ (fun s x => (1 - s + s * a x) * K s x)
      (fun s x => (a x - 1) / (1 - s + s * a x) + R s x) := by
  intro f hf
  let g := fun x => (a x - 1) * f x
  have hg : Integrable g μ := by
    have hh := hf.bdd_mul ha.aestronglyMeasurable (c := C)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (hc x).1]
        exact (hc x).2)
    exact (hh.sub hf).congr (Eventually.of_forall fun x => by simp [g, sub_mul])
  obtain ⟨h1, d1⟩ := hr f hf
  obtain ⟨h2, d2⟩ := hr g hg
  have he (s : ℝ) : (fun x => (1 - s + s * a x) * K s x * f x) =
      fun x => K s x * f x + s * (K s x * g x) := by
    funext x
    unfold g
    ring
  constructor
  · intro s
    rw [he]
    exact (h1 s).add ((h2 s).const_mul s)
  intro s hs
  obtain ⟨hi, hd⟩ := d1 s hs
  obtain ⟨hj, hd'⟩ := d2 s hs
  have he' : (fun x => (1 - s + s * a x) * K s x *
      (f x * ((a x - 1) / (1 - s + s * a x) + R s x))) =
      fun x => K s x * (f x * R s x) + (K s x * g x + s * (K s x * (g x * R s x))) := by
    funext x
    have hp := factor_pos hs (hc x).1
    unfold g
    field_simp
    ring
  rw [he']
  refine ⟨hi.add ((h2 s).add (hj.const_mul s)), ?_⟩
  have huk : Integrable (fun x => K s x * g x + s * (K s x * (g x * R s x))) μ :=
    (h2 s).add (hj.const_mul s)
  rw [integral_add hi huk, integral_add (h2 s) (hj.const_mul s),
    integral_const_mul]
  have h := hd.add ((hasDerivAt_id' s).mul hd')
  rw [one_mul] at h
  apply h.congr_of_eventuallyEq
  filter_upwards with v
  rw [he, integral_add (h1 v) ((h2 v).const_mul v), integral_const_mul]
  rfl

private theorem rate_prod (n : ℕ) {a b : X → ℝ} {C : ℝ}
    (ha : Measurable a) (hb : Measurable b)
    (hc : ∀ x, 0 < a x ∧ a x ≤ C ∧ 0 < b x ∧ b x ≤ C) :
    VolumeRate μ (fun s x => (1 - s + s * a x) ^ n * (1 - s + s * b x))
      (fun s x => (n : ℝ) * ((a x - 1) / (1 - s + s * a x)) +
        (b x - 1) / (1 - s + s * b x)) := by
  induction n with
  | zero =>
    have hu : VolumeRate μ (fun _ _ => 1) (fun _ _ => 0) := by
      intro f hf
      simp only [one_mul, mul_zero, integral_zero]
      exact ⟨fun _ => hf, fun s _ => ⟨integrable_zero _ _ _, hasDerivAt_const s _⟩⟩
    simpa only [pow_zero, one_mul, mul_one, Nat.cast_zero, zero_mul, zero_add, add_zero]
      using rate_mul hu hb (fun x => (hc x).2.2)
  | succ n ih =>
    have h := rate_mul ih ha (C := C) (fun x => ⟨(hc x).1, (hc x).2.1⟩)
    convert h using 1
    · funext s x
      rw [pow_succ', mul_assoc]
    funext s x
    rw [Nat.cast_succ]
    ring

private theorem rate_change (μ : Measure X) {k : X → ℝ} (hk : Measurable k)
    (hp : ∀ x, 0 < k x) (f : X → ℝ) :
    let ν := μ.withDensity (fun x => ENNReal.ofReal (k x))
    (Integrable f ν ↔ Integrable (fun x => k x * f x) μ) ∧
    (∫ x, f x ∂ν) = ∫ x, k x * f x ∂μ := by
  have hm := hk.ennreal_ofReal.aemeasurable (μ := μ)
  have ht : ∀ᵐ x ∂μ, ENNReal.ofReal (k x) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (fun x => (ENNReal.ofReal (k x)).toReal • f x) =ᵐ[μ]
      (fun x => k x * f x) := by
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (hp x).le, smul_eq_mul]
  exact ⟨(integrable_withDensity_iff_integrable_smul₀' hm ht).trans (integrable_congr he),
    (integral_withDensity_eq_integral_toReal_smul₀ hm ht f).trans (integral_congr_ae he)⟩

private theorem constant_mass (σ : ℝ → Measure X) (hf : ∀ s ∈ Icc (0 : ℝ) 1,
    IsFiniteMeasure (σ s)) (h : ContinuousOn (fun s => ∫ _ : X, (1 : ℝ) ∂σ s) (Icc 0 1))
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun v => ∫ _ : X, (1 : ℝ) ∂σ v) 0 s)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (σ s).real univ = (σ 0).real univ := by
  rcases hs.1.eq_or_lt with h0 | h0
  · rw [h0]
  have := hf 0 (left_mem_Icc.mpr zero_le_one)
  have := hf s hs
  obtain ⟨v, hv, he⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) h0
    (h.mono (Icc_subset_Icc_right hs.2)) (fun r hr => hd r ⟨hr.1, hr.2.trans_le hs.2⟩)
  have hz := (div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr h0.ne')
  simpa using sub_eq_zero.mp hz

end

private theorem inverse_trace (a b s n : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    n / (1 - s + s * a) + 1 / (1 - s + s * b) =
      n + 1 - s * (n * ((a - 1) / (1 - s + s * a)) + (b - 1) / (1 - s + s * b)) := by
  have h1 := factor_pos hs ha
  have h2 := factor_pos hs hb
  field_simp
  ring

/-- The signed polynomial integral agrees with the volume integral
on the closed segment. Transfer derivatives only on the interior,
then use the constant test to integrate the inverse trace. -/
theorem native_affine_volume : nativeAffineVolumeContract := by
  intro X _ μ _ n a b C ha hb hc A B K σ R T
  have h0 : σ 0 = μ := by
    simp [σ, K, A, B]
  have hp (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : X) : 0 < K s x :=
    mul_pos (pow_pos (factor_pos hs (hc x).1) _) (factor_pos hs (hc x).2.2.1)
  have hm (s : ℝ) : Measurable (K s) := by
    unfold K A B
    fun_prop
  have hj : VolumeRate μ K R := rate_prod n ha hb hc
  have hfin (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : IsFiniteMeasure (σ s) := by
    have hi : Integrable (K s) μ := by simpa using (hj _ (integrable_const (1 : ℝ))).1 s
    exact isFiniteMeasure_withDensity_ofReal hi.2
  have hrate (f : X → ℝ) (hf : Integrable f μ) :
      ContinuousOn (fun s => ∫ x, f x ∂σ s) (Icc 0 1) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, Integrable (fun x => f x * R s x) (σ s) ∧
        HasDerivAt (fun v => ∫ x, f x ∂σ v) (∫ x, f x * R s x ∂σ s) s := by
    have he : EqOn (fun s => ∫ x, f x ∂σ s) (fun s => ∫ x, K s x * f x ∂μ) (Icc 0 1) :=
      fun s hs => (rate_change μ (hm s) (hp s hs) f).2
    have hd := (hj f hf).2
    constructor
    · exact (show ContinuousOn (fun s => ∫ x, K s x * f x ∂μ) (Icc 0 1) from
        fun s hs => (hd s hs).2.continuousAt.continuousWithinAt).congr he
    intro s hs
    have hsi := Ioo_subset_Icc_self hs
    obtain ⟨hi, ht⟩ := rate_change μ (hm s) (hp s hsi) (fun x => f x * R s x)
    refine ⟨hi.mpr (hd s hsi).1, ?_⟩
    rw [ht]
    exact (hd s hsi).2.congr_of_eventuallyEq
      (he.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2))
  refine ⟨h0, hfin, hrate, ?_⟩
  intro hz
  obtain ⟨hmass, hder⟩ := hrate _ (integrable_const (1 : ℝ))
  have hconst (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (σ s).real univ = μ.real univ := by
    refine (constant_mass σ hfin hmass ?_ s hs).trans (congrArg (fun ν : Measure X =>
      ν.real univ) h0)
    intro v hv
    simpa only [one_mul, hz v hv] using (hder v hv).2
  refine ⟨hconst, ?_⟩
  intro s hs
  have hsi := Ioo_subset_Icc_self hs
  have := hfin s hsi
  have hi : Integrable (R s) (σ s) := by simpa using (hder s hs).1
  have ht : T s = fun x => (n + 1 : ℝ) - s * R s x :=
    funext fun x => inverse_trace _ _ _ _ (hc x).1 (hc x).2.2.1 hsi
  rw [ht]
  refine ⟨(integrable_const _).sub (hi.const_mul s), ?_⟩
  rw [integral_sub (integrable_const _) (hi.const_mul s), integral_const_mul, hz s hs,
    integral_const, smul_eq_mul, hconst s hsi]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
