/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCutStokes

/-! # Compact Green from a local holomorphic equation -/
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

/-- A single local holomorphic equation for the deleted set on
the closure of the smooth piece in the compact ambient patch. -/
def nativeDiscLogGreen {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    [MeasurableSpace N] (S K : Set N) (x : N) : Prop :=
  ∃ (μ : Measure N) (j : ℕ) (c : ℝ) (v : N → Fin j → N),
    IsFiniteMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ S) ∧ 0 < j ∧ 0 < c ∧
    (∀ i, Measurable (fun z => v z i)) ∧ (∀ᵐ z ∂μ, Orthonormal ℂ (v z)) ∧
    (∀ᶠ y in 𝓝[S] x, ∀ᶠ t in 𝓝[>] (0 : ℝ), c * t ^ (2 * j) ≤ μ.real (Metric.ball y t)) ∧
    nativeDiscCompactGreen μ v S K ∧
    ∃ F : N → ℂ, (∀ z ∈ K, ContDiffAt ℂ ∞ F z) ∧
      (∀ z ∈ S, F z ≠ 0) ∧ (∀ z ∈ closure S, F z ≠ 0 → z ∈ S)

/-- Obtain a subharmonic exhaustion and hence the ambient Green
identity using the logarithm in a local holomorphic frame. -/
def nativeDiscLogStokesContract : Prop :=
  ∀ {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N] [FiniteDimensional ℂ N]
    [MeasurableSpace N] [BorelSpace N] (S K : Set N) (x : N),
    S ⊆ K → IsCompact K → nativeDiscLogGreen S K x → nativeDiscCutGreen S K x

open DifferentialGeometry.Analysis.ConvexLogCutoff

section Scalar

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]

private lemma scalar_direction (F : ℝ → ℝ) (q : N → ℝ) (z v : N)
    (hf : ContDiff ℝ ∞ F) (hq : ContDiffAt ℝ ∞ q z) :
    fderiv ℝ (fderiv ℝ (F ∘ q)) z v v =
      deriv (deriv F) (q z) * (fderiv ℝ q z v) ^ 2 +
        deriv F (q z) * fderiv ℝ (fderiv ℝ q) z v v := by
  have hs := hf.contDiffAt.comp z hq
  have he : (fun b => fderiv ℝ (F ∘ q) b v) =ᶠ[𝓝 z]
      fun b => deriv F (q b) * fderiv ℝ q b v := by
    filter_upwards [(hq.of_le (m := 1) (by simp)).eventually (by simp)] with b hb
    rw [(((hf.differentiable (by simp)) (q b)).hasDerivAt.comp_hasFDerivAt b
      hb.differentiableAt_one.hasFDerivAt).fderiv]
    rfl
  have hv := hasFDerivAt_const (𝕜 := ℝ) v z
  have h₁ := (hs.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have h₂ : ContDiffAt ℝ 1 (deriv F) (q z) := hf.contDiffAt.derivWithin (by simp)
  have ha := h₂.differentiableAt_one.hasDerivAt.comp_hasFDerivAt z
    (hq.differentiableAt (by simp)).hasFDerivAt
  have hb := (hq.fderiv_right (m := 1) (by simp)).differentiableAt_one.hasFDerivAt.clm_apply hv
  have hx := congrArg (fun l => l v)
    ((h₁.hasFDerivAt.clm_apply hv).fderiv.symm.trans (he.fderiv_eq.trans (ha.mul hb).fderiv))
  simp [Function.comp_def] at hx
  refine hx.trans ?_
  ring

private lemma cut_levi (m : ℕ) (q : N → ℝ) (z v : N)
    (hq : ContDiffAt ℝ ∞ q z) (hp : 0 ≤ nativeDiscLevi q z v) :
    0 ≤ nativeDiscLevi (cutoff m ∘ q) z v := by
  obtain ⟨hf, -, -, -, hd, hdd⟩ := cutoff_spec m
  have he : nativeDiscLevi (cutoff m ∘ q) z v =
      deriv (cutoff m) (q z) * nativeDiscLevi q z v +
        deriv (deriv (cutoff m)) (q z) *
        ((fderiv ℝ q z v) ^ 2 + (fderiv ℝ q z (Complex.I • v)) ^ 2) / 2 := by
    unfold nativeDiscLevi
    dsimp only
    rw [scalar_direction _ _ _ v hf hq, scalar_direction _ _ _ (Complex.I • v) hf hq]
    ring
  rw [he]
  exact add_nonneg (mul_nonneg (hd _).1 hp)
    (div_nonneg (mul_nonneg (hdd _) (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num))

private lemma cut_first (q : N → ℝ) (z : N) (hq : ContDiffAt ℝ ∞ q z) :
    Tendsto (fun m => fderiv ℝ (cutoff m ∘ q) z) atTop (𝓝 0) := by
  have h : Tendsto (fun m => deriv (cutoff m) (q z)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun m => ((cutoff_spec m).2.2.2.2.1 _).1)
      (fun m => ((cutoff_spec m).2.2.2.2.1 _).2)
  have hl := h.smul (tendsto_const_nhds (x := fderiv ℝ q z))
  rw [zero_smul] at hl
  apply hl.congr'
  filter_upwards with m
  exact ((((cutoff_spec m).1.differentiable (by simp) (q z)).hasDerivAt.comp_hasFDerivAt z
    (hq.differentiableAt (by simp)).hasFDerivAt).fderiv).symm

end Scalar

private lemma piece_height {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    {S K : Set N} (hsk : S ⊆ K) (hk : IsCompact K) (F : N → ℂ)
    (hf : ∀ z ∈ K, ContDiffAt ℂ ∞ F z)
    (hn : ∀ z ∈ S, F z ≠ 0) (he : ∀ z ∈ closure S, F z ≠ 0 → z ∈ S) :
    ∃ q : N → ℝ, (∀ z ∈ S, ContDiffAt ℝ ∞ q z ∧ q z ≤ 0 ∧
      ∀ v, 0 ≤ nativeDiscLevi q z v) ∧
      ∀ a : ℝ, ∃ D : Set N, IsCompact D ∧ D ⊆ S ∧ ∀ z ∈ S, a ≤ q z → z ∈ D := by
  let s := fun z => ‖F z‖ ^ 2
  have hs (z) (hz : z ∈ K) : ContDiffAt ℝ ∞ s z :=
    ((hf z hz).restrict_scalars ℝ).norm_sq ℂ
  have hcont : ContinuousOn s K := fun z hz => (hs z hz).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn hcont
  let u := Real.log ∘ s
  let q := fun z => u z - Real.log B
  have hp (z) (hz : z ∈ S) : 0 < s z := pow_pos (norm_pos_iff.mpr (hn z hz)) _
  refine ⟨q, ?_, ?_⟩
  · intro z hz
    have hz' := hsk hz
    have hu : ContDiffAt ℝ ∞ u z := (hs z hz').log (hp z hz).ne'
    have hle := (le_abs_self (s z)).trans (hB z hz')
    refine ⟨hu.sub contDiffAt_const, sub_nonpos.mpr (Real.log_le_log (hp z hz) hle), ?_⟩
    have hd : ContDiffAt ℝ 2 u z := hu.of_le (by simp)
    have hl : ∀ v, 0 ≤ nativeDiscLevi u z v := by
      simpa only [Fintype.sum_unique, u, Function.comp_def, s] using
        (native_disc_log_sum (fun _ : Unit => F) z (fun _ => (hf z hz').of_le (by simp))
          ⟨(), hn z hz⟩).2
    intro v
    have hq := (native_disc_affine_levi u u z 0 (-Real.log B) hd hd).2 v
    simp only [zero_mul, add_zero, ← sub_eq_add_neg] at hq
    exact (hl v).trans_eq hq.symm
  intro a
  let r := Real.exp (a + Real.log B)
  have hclosed := hcont.preimage_isClosed_of_isClosed hk.isClosed (isClosed_Ici (a := r))
  refine ⟨closure S ∩ (K ∩ s ⁻¹' Ici r), ?_, ?_, ?_⟩
  · exact (hk.inter_left isClosed_closure).of_isClosed_subset
      (isClosed_closure.inter hclosed) (fun _ h => ⟨h.1, h.2.1⟩)
  · intro z hz
    refine he z hz.1 fun h => ?_
    have hpos : 0 < s z := (Real.exp_pos _).trans_le (show r ≤ s z from hz.2.2)
    simp [s, h] at hpos
  intro z hz h
  exact ⟨subset_closure hz, hsk hz, (Real.le_log_iff_exp_le (hp z hz)).mp
    (le_sub_iff_add_le.mp h)⟩

/-- Take the logarithm in one local frame. Its compact superlevels
exhaust the same smooth piece even at a multiple zero. -/
theorem native_disc_log_stokes : nativeDiscLogStokesContract := by
  intro N _ _ _ _ _ S K x hsk hk h
  obtain ⟨μ, j, c, v, hμ, ha, hj, hc, hm, hv, hd, hg, F, hf, hn, he⟩ := h
  obtain ⟨q, hq, hD⟩ := piece_height hsk hk F hf hn he
  refine ⟨μ, j, c, v, hμ, ha, hj, hc, hm, hv, hd, hg, fun m => cutoff m ∘ q, ?_, ?_⟩
  · intro m
    obtain ⟨hs, hz, hb, -⟩ := cutoff_spec m
    obtain ⟨D, h₁, h₂, h₃⟩ := hD (-((m : ℝ) + 1))
    refine ⟨⟨D, h₁, h₂, fun z h hne => h₃ z h (le_of_not_gt
      (fun hlt => hne (hz _ hlt.le)))⟩, ?_, ?_⟩
    · exact fun z h => ⟨hs.contDiffAt.comp z (hq z h).1, hb _ (hq z h).2.1⟩
    filter_upwards [ha] with z h
    exact Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num)
      (cut_levi m q z (v z i) (hq z h).1 ((hq z h).2.2 _))
  exact fun z h => ⟨tendsto_cutoff _, cut_first q z (hq z h).1⟩

end DifferentialGeometry.PDE.RicciFlow
end
