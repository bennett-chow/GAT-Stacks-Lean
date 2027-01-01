/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.IntrinsicDerivation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatUntil

/-! # Rational truncation of the scalar curvature -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open Tensor0SBundle DifferentialGeometry.Geometry.Connection

/-- Truncate the actual shifted scalar, retaining the full Ricci forcing. -/
def nativeRicciTruncationContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ s b d B N : ℝ, s < b → b < d → 0 < N → Ico s d ⊆ D.regular →
    (∀ t ∈ Ico s d, ∀ x, -B ≤ S.scalar t x) →
    let F := fun t x => S.scalar t x + B
    let β := fun t x => N / (N + F t x)
    ∃ U : ℝ → C^∞⟮I, M; ℝ⟯, nativeBoundedTrial s b d U ∧
      (∀ t ∈ Ico s d, ∀ x, U t x = β t x * F t x ∧ U t x ∈ Icc (0 : ℝ) N) ∧
      ∀ t ∈ Ioo s d, ∀ x,
        2 * (β t x) ^ 2 * normSq0S (S.family.metric t) x 2 (S.ricci t x) ≤
          deriv (fun r => U r x) t - ΔG (S.family.metric t) (U t) x

private def prof (B N z : ℝ) : ℝ := N / (N + (z + B)) * (z + B)

private lemma prof_d {B N z : ℝ} (h : 0 < N + (z + B)) :
    HasDerivAt (prof B N) ((N / (N + (z + B))) ^ 2) z := by
  have hf := (hasDerivAt_id' z).add_const B
  apply (((hasDerivAt_const z N).div (hf.const_add N) h.ne').mul hf).congr_deriv
  simp only [Pi.div_apply]
  field_simp
  ring

private lemma prof_dd {B N z : ℝ} (h : 0 < N + (z + B)) :
    HasDerivAt (deriv (prof B N)) (-2 * N ^ 2 / (N + (z + B)) ^ 3) z := by
  have hf := ((hasDerivAt_id' z).add_const B).const_add N
  have hd := ((hasDerivAt_const z N).div hf h.ne').pow 2
  have he : deriv (prof B N) =ᶠ[𝓝 z] fun r => (N / (N + (r + B))) ^ 2 := by
    filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds h)] with r hr
    exact (prof_d (B := B) (N := N) (z := r) hr).deriv
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  norm_num [Pi.div_apply]
  field_simp

private lemma prof_range {B N z : ℝ} (hN : 0 < N) (hz : -B ≤ z) :
    prof B N z ∈ Icc (0 : ℝ) N := by
  have hf : 0 ≤ z + B := by linarith
  unfold prof
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < N + (z + B))]
  nlinarith [sq_nonneg N]

variable {D : RealTimeInterval}

omit [SigmaCompactSpace M] in
private lemma scalar_rate (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {t : ℝ} (ht : t ∈ D.regular) (x : M) :
    HasDerivAt (fun r => S.scalar r x)
      (laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (S.scalar t) x +
        2 * normSq0S (S.family.metric t) x 2 (S.ricci t x)) t := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd := scalarEvolution_of_isSolution S hS (flowG S) (fun _ => rfl) (fun _ => rfl)
    ⟨t, ht⟩ x
  rw [LeviCivita_eq_leviCivitaConnectionOfMetric]
  exact hd.hasDerivAt (D.regular_mem_nhds ht)

omit [SigmaCompactSpace M] in
private lemma prof_rate (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {s d B N : ℝ} (hr : Ico s d ⊆ D.regular)
    (U : ℝ → C^∞⟮I, M; ℝ⟯)
    (hU : ∀ t ∈ Ico s d, ∀ x, U t x = prof B N (S.scalar t x))
    {t : ℝ} (ht : t ∈ Ioo s d) (x : M) (hp : 0 < N + (S.scalar t x + B)) :
    2 * (N / (N + (S.scalar t x + B))) ^ 2 * normSq0S (S.family.metric t) x 2 (S.ricci t x) ≤
      deriv (fun r => U r x) t - ΔG (S.family.metric t) (U t) x := by
  let g := S.family.metric t
  have ht' : t ∈ Ico s d := ⟨ht.1.le, ht.2⟩
  have hd := (prof_d hp).comp t (scalar_rate S hS (hr ht') x)
  have he : (fun r => U r x) =ᶠ[𝓝 t] prof B N ∘ (fun r => S.scalar r x) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr'
    exact hU r ⟨hr'.1.le, hr'.2⟩ x
  have hm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (S.scalar t) := by
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    exact scalarSmoothOfSolution S t
  have hφ : ∀ᶠ z in 𝓝 (S.scalar t x), DifferentiableAt ℝ (prof B N) z := by
    have hc : Continuous (fun z : ℝ => N + (z + B)) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds hp)] with z hz
    exact (prof_d (B := B) (N := N) (z := z) hz).differentiableAt
  have hl := laplacian_comp_of_eventually_differentiable (LeviCivita g) g
    (f := S.scalar t) (x := x) hφ (prof_dd hp).differentiableAt
    (Eventually.of_forall (hm.mdifferentiable (by simp)))
    ((gradientFun_smooth g hm).mdifferentiable (by simp) x)
  have hf : (fun y => prof B N (S.scalar t y)) = (U t : M → ℝ) := (funext (hU t ht')).symm
  rw [hf, laplacian_levi_eq g (U t).contMDiff, (prof_d hp).deriv, (prof_dd hp).deriv] at hl
  change ΔG (S.family.metric t) (U t) x = _ at hl
  rw [(hd.congr_of_eventuallyEq he).deriv, hl]
  have hn : 0 ≤ 2 * N ^ 2 / (N + (S.scalar t x + B)) ^ 3 := by positivity
  have hnn := mul_nonneg hn (normGradSqFun_nonneg g (S.scalar t) x)
  change 0 ≤ _ * g.inner x (gradientFun g (S.scalar t) x) (gradientFun g (S.scalar t) x) at hnn
  dsimp [g] at hnn ⊢
  linear_combination hnn

omit [SigmaCompactSpace M] in
/-- The scalar evolution and the negative second derivative of the
rational profile give a bounded trial without any upper curvature bound. -/
theorem native_ricci_truncation (S : SolutionOn (I := I) (M := M) D) :
    nativeRicciTruncationContract S := by
  classical
  intro hS s b d B N _ hbd hN hr hl F β
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hp (t) (ht : t ∈ Ico s d) (x) : 0 < N + (S.scalar t x + B) :=
    add_pos_of_pos_of_nonneg hN (by linarith [hl t ht x])
  have hs (t) (ht : t ∈ Ico s d) : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x => prof B N (S.scalar t x)) := by
    have hf := (scalarSmoothOfSolution S t).add (contMDiff_const (c := B))
    exact ((contMDiff_const (c := N)).div₀ (contMDiff_const.add hf)
      (fun x => (hp t ht x).ne')).mul hf
  let U : ℝ → C^∞⟮I, M; ℝ⟯ := fun t =>
    if ht : t ∈ Ico s d then ⟨_, hs t ht⟩ else 0
  have hU (t) (ht : t ∈ Ico s d) (x) : U t x = prof B N (S.scalar t x) := by
    rw [show U t = ⟨_, hs t ht⟩ from dite_eq_left ht]
    rfl
  have hval (t) (ht : t ∈ Ico s d) (x) : U t x ∈ Icc (0 : ℝ) N :=
    (hU t ht x).symm ▸ prof_range hN (hl t ht x)
  have hj : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => U p.1 p.2) (Ico s d ×ˢ univ) := by
    have hf := ((scalar_joint S hS).mono (prod_mono hr (Subset.refl _))).add
      (contMDiffOn_const (c := B))
    have hq := ((contMDiffOn_const (c := N)).div₀
      ((contMDiffOn_const (c := N)).add hf) (fun p ht => (hp p.1 ht.1 p.2).ne')).mul hf
    exact hq.congr (fun p ht => hU p.1 ht.1 p.2)
  refine ⟨U, ⟨hj.continuousOn.mono (prod_mono (Icc_subset_Ico_right hbd) (Subset.refl _)),
    hj.mono (prod_mono Ioo_subset_Ico_self (Subset.refl _)), N, ?_⟩,
    fun t ht x => ⟨hU t ht x, hval t ht x⟩,
    fun t ht x => prof_rate S hS hr U hU ht x (hp _ ⟨ht.1.le, ht.2⟩ _)⟩
  intro t ht x
  obtain ⟨hle, hge⟩ := hval t ⟨ht.1, ht.2.trans_lt hbd⟩ x
  exact (abs_of_nonneg hle).le.trans hge

end DifferentialGeometry.PDE.RicciFlow
end
