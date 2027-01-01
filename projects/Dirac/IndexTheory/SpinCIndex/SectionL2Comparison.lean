import IndexTheory.SpinCIndex.DependentSeries
import IndexTheory.SpinCIndex.HeatSeries
import IndexTheory.SpinCIndex.SpectralHeatSemigroup
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Uniform section convergence and the original L² heat operator

The same measure and pointwise norm law compare original sections with their
original Hilbert completion. A smooth representative of the spectral section
series, when supplied by geometric regularity, represents the already
constructed heat operator. It is not identified by an assumed heat equation.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace IndexTheory.SpinCIndex

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {B : X → Type*} [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℂ (B x)]

/-- The actual integrated squared-norm law controls the original L² norm by
a uniform pointwise bound on the same finite measure space. -/
theorem norm_le_of_uniform_section_bound
    (μ : Measure X) [IsFiniteMeasure μ] (ev : E →ₗ[ℂ] ∀ x, B x)
    (hn : ∀ s, ‖s‖ ^ 2 = ∫ x, ‖ev s x‖ ^ 2 ∂μ)
    (s : E) {A : ℝ} (hA : 0 ≤ A) (hb : ∀ x, ‖ev s x‖ ≤ A) :
    ‖s‖ ≤ A * Real.sqrt (μ.real Set.univ) := by
  have hh : ‖s‖ ^ 2 ≤ μ.real Set.univ * A ^ 2 := by
    rw [hn s]
    have hi := integral_mono_of_nonneg
      (ae_of_all μ (fun x => sq_nonneg ‖ev s x‖)) (integrable_const (A ^ 2))
      (ae_of_all μ (fun x => pow_le_pow_left₀ (norm_nonneg _) (hb x) 2))
    simpa only [integral_const, smul_eq_mul] using hi
  have hs := Real.sq_sqrt (show 0 ≤ μ.real Set.univ from ENNReal.toReal_nonneg)
  nlinarith [norm_nonneg s, Real.sqrt_nonneg (μ.real Set.univ),
    mul_nonneg hA (Real.sqrt_nonneg (μ.real Set.univ))]

/-- Uniform convergence in the original varying fibers implies convergence
in the original section L² norm. The smooth-section space need not be complete. -/
theorem tendsto_of_uniform_section_norm
    {κ : Type*} {l : Filter κ} (μ : Measure X) [IsFiniteMeasure μ]
    (ev : E →ₗ[ℂ] ∀ x, B x)
    (hn : ∀ s, ‖s‖ ^ 2 = ∫ x, ‖ev s x‖ ^ 2 ∂μ)
    (s : κ → E) (v : E)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, ∀ x, ‖ev (s a) x - ev v x‖ < ε) :
    Tendsto s l (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (Real.sqrt (μ.real Set.univ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδeq : δ * (Real.sqrt (μ.real Set.univ) + 1) = ε :=
    div_mul_cancel₀ ε (by positivity)
  filter_upwards [hu δ hδ] with a ha
  rw [dist_eq_norm]
  have hb : ∀ x, ‖ev (s a - v) x‖ ≤ δ := by
    intro x
    simpa only [map_sub, Pi.sub_apply] using (ha x).le
  have hh := norm_le_of_uniform_section_bound μ ev hn (s a - v) hδ.le hb
  nlinarith

variable {ι H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [∀ x, CompleteSpace (B x)]

/-- A representative of the actual original spectral section series has the
same original Hilbert image as the already constructed heat operator. Its
construction and smoothness remain separate geometric obligations. -/
theorem embedding_eq_spectralHeat_of_section_series
    (μ : Measure X) [IsFiniteMeasure μ] (ev : E →ₗ[ℂ] ∀ x, B x)
    (hn : ∀ s, ‖s‖ ^ 2 = ∫ x, ‖ev s x‖ ^ 2 ∂μ)
    (embed : E →ₗᵢ[ℂ] H) (b : HilbertBasis ι ℂ H) (ψ : ι → E)
    (hψb : ∀ j, embed (ψ j) = b j)
    (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (C : ℝ) (m : ℕ)
    (hψ : ∀ j x, ‖ev (ψ j) x‖ ≤ C * (rate j + 1) ^ m)
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun j => Real.exp (-(t / 2) * rate j)))
    (u : H) (v : E)
    (hv : ∀ x, ev v x = ∑' j, Real.exp (-t * rate j) • (b.repr u j • ev (ψ j) x)) :
    embed v = b.spectralHeat rate hrate t.toNNReal u := by
  classical
  let s (a : Finset ι) : E :=
    ∑ j ∈ a, (Real.exp (-t * rate j) : ℂ) • (b.repr u j • ψ j)
  let f (j : ι) (x : X) : B x :=
    Real.exp (-t * rate j) • (b.repr u j • ev (ψ j) x)
  let major (j : ι) : ℝ := (‖u‖ * C) * ((rate j + 1) ^ m * Real.exp (-t * rate j))
  have hmajor : Summable major :=
    (Real.summable_one_add_pow_heat_of_halfTime rate hrate ht hs m).mul_left _
  have hcoef (j : ι) : ‖b.repr u j‖ ≤ ‖u‖ := by
    rw [b.repr_apply_apply]
    simpa only [b.orthonormal.norm_eq_one, one_mul] using norm_inner_le_norm (b j) u
  have hbound (j : ι) (x : X) : ‖f j x‖ ≤ major j := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_smul]
    calc
      _ ≤ Real.exp (-t * rate j) * (‖u‖ * (C * (rate j + 1) ^ m)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hcoef j) (hψ j x) (norm_nonneg _) (norm_nonneg _))
          (Real.exp_pos _).le
      _ = major j := by dsimp [major]; ring
  have heval (a : Finset ι) (x : X) : ev (s a) x = ∑ j ∈ a, f j x := by
    simp only [s, f, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have hconv : Tendsto s atTop (𝓝 v) := by
    apply tendsto_of_uniform_section_norm μ ev hn s v
    intro ε hε
    filter_upwards [uniform_tails_dependentSeries f hmajor hbound hε] with a ha x
    rw [norm_sub_rev, hv, heval]
    exact ha x
  have hemb : Tendsto (fun a => embed (s a)) atTop (𝓝 (embed v)) :=
    embed.continuous.continuousAt.tendsto.comp hconv
  have hheat := b.spectralHeat_hasSum rate hrate t.toNNReal u
  have heq : (fun a : Finset ι => embed (s a)) =
      (fun a => ∑ j ∈ a, ((Real.exp (-rate j * (t.toNNReal : ℝ)) : ℂ) * b.repr u j) • b j) := by
    funext a
    simp only [s, map_sum, map_smul, hψb, smul_smul, Real.coe_toNNReal t ht.le]
    apply Finset.sum_congr rfl
    intro j _
    rw [show -rate j * t = -t * rate j by ring]
  rw [heq] at hemb
  exact tendsto_nhds_unique hemb hheat

end IndexTheory.SpinCIndex
