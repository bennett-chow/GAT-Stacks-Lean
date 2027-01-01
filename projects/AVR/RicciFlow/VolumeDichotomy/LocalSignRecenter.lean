/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.LocalSignCanonical

/-! # Recentring estimates on bounded scalar-scale time patches

These estimates allow the time and spatial points to vary arbitrarily with the
sequence. They make the loss from θ=1-s/Q explicit instead of assuming θ converges.
-/
noncomputable section
open Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Uniform control of the canonical homothety factor on a bounded two-sided time patch. -/
theorem localSign_shift_factor_bounds {m L Q s : ℝ} (hm : 0 < m) (hL : 0 ≤ L)
    (hQ : m ≤ Q) (hs : |s| ≤ L) (hforward : s ≤ m / 2) :
    (1 / 2 : ℝ) ≤ 1 - s / Q ∧ 1 - s / Q ≤ 1 + L / m := by
  have hQpos : 0 < Q := hm.trans_le hQ
  constructor
  · have hdiv : s / Q ≤ (1 / 2 : ℝ) := (div_le_iff₀ hQpos).mpr (by linarith)
    linarith
  · have hneg : -s ≤ L := by have hh := (abs_le.mp hs).1; linarith
    have hd : (-s) / Q ≤ L / m :=
      (div_le_div_of_nonneg_right hneg hQpos.le).trans
        (div_le_div_of_nonneg_left hL hm hQ)
    rw [neg_div] at hd
    linarith

/-- A positive bounded canonical factor and F/f₀→1 preserve escape of the potential. -/
theorem localSign_shifted_potential_tendsto_atTop
    {α : Type*} {l : Filter α} {f₀ F θ : α → ℝ} {B : ℝ}
    (hB : 0 < B) (hfpos : ∀ᶠ i in l, 0 < f₀ i)
    (hθ : ∀ᶠ i in l, 0 < θ i ∧ θ i ≤ B)
    (hf : Tendsto f₀ l atTop) (hF : Tendsto (fun i => F i / f₀ i) l (𝓝 1)) :
    Tendsto (fun i => F i / θ i) l atTop := by
  have he := hF.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hb : ∀ᶠ i in l, f₀ i / (2 * B) ≤ F i / θ i := by
    filter_upwards [hfpos, hθ, he] with i hfi hti hri
    have hlarge : f₀ i / 2 ≤ F i := by
      have hh := (lt_div_iff₀ hfi).mp hri
      linarith
    have hFpos : 0 ≤ F i := (half_pos hfi).le.trans hlarge
    calc
      f₀ i / (2 * B) = (f₀ i / 2) / B := by ring
      _ ≤ F i / B := div_le_div_of_nonneg_right hlarge hB.le
      _ ≤ F i / θ i := div_le_div_of_nonneg_left hFpos hti.1 hti.2
  exact tendsto_atTop_mono' l hb (hf.atTop_div_const (by positivity))

/-- Recentring preserves a vanishing scalar/potential ratio when patch scalar is bounded.
The exact transferred ratio is (Q θ R)/(F/θ). No convergence of θ or R is assumed. -/
theorem localSign_shifted_scalar_ratio_tendsto_zero
    {α : Type*} {l : Filter α} {Q f₀ F θ R : α → ℝ} {B C : ℝ}
    (hB : 0 < B) (hC : 0 ≤ C)
    (hQ : ∀ᶠ i in l, 0 ≤ Q i) (hfpos : ∀ᶠ i in l, 0 < f₀ i)
    (hθ : ∀ᶠ i in l, 0 < θ i ∧ θ i ≤ B)
    (hR : ∀ᶠ i in l, 0 ≤ R i ∧ R i ≤ C)
    (hratio : Tendsto (fun i => Q i / f₀ i) l (𝓝 0))
    (hF : Tendsto (fun i => F i / f₀ i) l (𝓝 1)) :
    Tendsto (fun i => (Q i * θ i * R i) / (F i / θ i)) l (𝓝 0) := by
  have he := hF.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hbound : ∀ᶠ i in l, 0 ≤ (Q i * θ i * R i) / (F i / θ i) ∧
      (Q i * θ i * R i) / (F i / θ i) ≤ (2 * B ^ 2 * C) * (Q i / f₀ i) := by
    filter_upwards [hQ, hfpos, hθ, hR, he] with i hqi hfi hti hri hlarge
    have hrpos : 0 < F i / f₀ i := (by norm_num : (0 : ℝ) < 1 / 2).trans hlarge
    have hFi : 0 < F i := by
      have hh := (lt_div_iff₀ hfi).mp hrpos
      simpa using hh
    have hθsq : θ i ^ 2 ≤ B ^ 2 := (sq_le_sq₀ hti.1.le hB.le).mpr hti.2
    have hprod : θ i ^ 2 * R i ≤ B ^ 2 * C :=
      mul_le_mul hθsq hri.2 hri.1 (sq_nonneg _)
    have hcoef : θ i ^ 2 * R i / (F i / f₀ i) ≤ 2 * B ^ 2 * C := by
      apply (div_le_iff₀ hrpos).mpr
      have hbc : 0 ≤ B ^ 2 * C := mul_nonneg (sq_nonneg _) hC
      nlinarith
    have hid : (Q i * θ i * R i) / (F i / θ i) =
        (Q i / f₀ i) * (θ i ^ 2 * R i / (F i / f₀ i)) := by
      field_simp
    constructor
    · exact div_nonneg (mul_nonneg (mul_nonneg hqi hti.1.le) hri.1)
        (div_nonneg hFi.le hti.1.le)
    · rw [hid]
      exact (mul_le_mul_of_nonneg_left hcoef (div_nonneg hqi hfi.le)).trans_eq (mul_comm _ _)
  apply squeeze_zero' (hbound.mono fun _ hi => hi.1) (hbound.mono fun _ hi => hi.2)
  simpa using hratio.const_mul (2 * B ^ 2 * C)

section CanonicalSequence
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Recentring at arbitrary points and bounded scaled times preserves escape. -/
theorem localSign_canonical_recenter_sequence
    {α : Type*} {l : Filter α}
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (Q f₀ s : α → ℝ) (y : α → M)
    {m L C : ℝ} (hm : 0 < m) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hQ : ∀ i, m ≤ Q i) (hfpos : ∀ᶠ i in l, 0 < f₀ i)
    (hs : ∀ i, |s i| ≤ L) (hforward : ∀ i, s i ≤ m / 2)
    (hf : Tendsto f₀ l atTop) (hratio : Tendsto (fun i => Q i / f₀ i) l (𝓝 0))
    (hF : Tendsto (fun i => scalarCanonicalPotential hn (s i / Q i) (y i) / f₀ i) l (𝓝 1))
    (hR : ∀ᶠ i in l, metricScalarAt (localSignScaledMetric hn (Q i)
      (hm.trans_le (hQ i)) (s i)) (y i) ≤ C) :
    Tendsto (fun i => f (localSignCanonicalPoint hn (s i / Q i) (y i))) l atTop ∧
      Tendsto (fun i => metricScalarAt g (localSignCanonicalPoint hn (s i / Q i) (y i)) /
        f (localSignCanonicalPoint hn (s i / Q i) (y i))) l (𝓝 0) := by
  let θ := fun i => 1 - s i / Q i
  let F := fun i => scalarCanonicalPotential hn (s i / Q i) (y i)
  let R := fun i => metricScalarAt (localSignScaledMetric hn (Q i)
    (hm.trans_le (hQ i)) (s i)) (y i)
  have hbound (i : α) := localSign_shift_factor_bounds hm hL (hQ i) (hs i) (hforward i)
  have hθ : ∀ᶠ i in l, 0 < θ i ∧ θ i ≤ 1 + L / m :=
    Filter.Eventually.of_forall fun i => ⟨lt_of_lt_of_le (by norm_num) (hbound i).1, (hbound i).2⟩
  have hB : 0 < 1 + L / m := by positivity
  have hsQ (i : α) : s i < Q i := by
    have hi := hQ i
    have hj := hforward i
    linarith
  have hRnon : ∀ᶠ i in l, 0 ≤ R i ∧ R i ≤ C := by
    filter_upwards [hR] with i hi
    refine ⟨?_, hi⟩
    dsimp only [R, localSignScaledMetric]
    rw [metricScalarAt_scaleMetric]
    exact mul_nonneg (inv_nonneg.mpr (hm.trans_le (hQ i)).le)
      (scalarCanonicalScalar_nonneg hn ((div_lt_one (hm.trans_le (hQ i))).mpr (hsQ i)) (y i))
  have hpot := localSign_shifted_potential_tendsto_atTop hB hfpos hθ hf hF
  have hrat := localSign_shifted_scalar_ratio_tendsto_zero hB hC
    (Filter.Eventually.of_forall fun i => (hm.trans_le (hQ i)).le) hfpos hθ hRnon hratio hF
  constructor
  · apply hpot.congr'
    exact Filter.Eventually.of_forall fun i =>
      (localSign_original_potential hn (hm.trans_le (hQ i)) (hsQ i) (y i)).symm
  · apply hrat.congr'
    apply Filter.Eventually.of_forall
    intro i
    change Q i * θ i * R i / (F i / θ i) =
      metricScalarAt g (localSignCanonicalPoint hn (s i / Q i) (y i)) /
        f (localSignCanonicalPoint hn (s i / Q i) (y i))
    rw [localSign_original_scalar hn (hm.trans_le (hQ i)) (hsQ i) (y i),
      localSign_original_potential hn (hm.trans_le (hQ i)) (hsQ i) (y i)]
    dsimp only [θ, F, R]
    have heq : Q i * (1 - s i / Q i) = Q i - s i := by
      field_simp [(hm.trans_le (hQ i)).ne']
    rw [heq]

end CanonicalSequence
end RicciFlow.VolumeDichotomy
