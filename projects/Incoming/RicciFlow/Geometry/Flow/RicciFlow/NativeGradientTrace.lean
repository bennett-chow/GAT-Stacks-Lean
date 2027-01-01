/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarAction

/-! # Good clocks for testing the original differential trace -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection


/-- A first-order value trace yields finite-energy gradient slices converging to the data. -/
def nativeGradientTraceContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ s b K V N : ℝ, s < b → 0 ≤ K → 0 ≤ V → 0 ≤ N → Ioc s b ⊆ D.regular →
    (∀ t ∈ Ioc s b, ∀ x, -K ≤ metricScalarAt (S.family.metric t) x) →
    (∀ d : ℝ, 0 < d → s + 2 * d ≤ b →
      slabVolumeBound S (s + d) d V ∧
      ∃ L : C^∞⟮I, M; ℝ⟯, exceptionalSlabBounds S (s + d) d L) →
    ∀ (h : C^∞⟮I, M; ℝ⟯) (u : ℝ → C^∞⟮I, M; ℝ⟯),
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
    (∀ t ∈ Ioc s b, ∀ x, HasDerivAt (fun τ => u τ x)
      (ΔG (S.family.metric t) (u t) x) t) →
    (∀ t ∈ Ioc s b, ∀ x, |ΔG (S.family.metric t) h x| ≤ N) →
    (∀ t ∈ Ioc s b, ∀ x, |u t x - h x| ≤ N * (t - s)) →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → s + 2 * d ≤ b →
      ∃ t ∈ Icc (s + d) (s + 2 * d),
        let E := normGradSqFun (g t) ⇑(u t + (-1 : ℝ) • h : C^∞⟮I, M; ℝ⟯)
        Integrable E (μ t) ∧ (∫ x, E x ∂μ t) ≤ C * d

open DifferentialGeometry.Analysis
open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier

private lemma good_lag {d C : ℝ} (hd : 0 < d) {f : ℝ → ℝ} {P : ℝ → Prop}
    (hp : ∀ᵐ r ∂timeMeasure d, P r) (hi : Integrable f (timeMeasure d))
    (hb : (∫ r, f r ∂timeMeasure d) ≤ d ^ 2 * C) :
    ∃ r ∈ Icc 0 d, P r ∧ f r ≤ (C + 1) * d := by
  by_contra! h
  have hle : ∀ᵐ r ∂timeMeasure d, (C + 1) * d ≤ f r := by
    filter_upwards [hp, ae_restrict_mem (μ := volume)
      (measurableSet_Icc (a := 0) (b := d))] with r h₁ h₂
    exact (h r h₂ h₁).le
  have he := integral_mono_ae (integrable_const _) hi hle
  rw [integral_const, timeMeasure_real_univ hd.le, smul_eq_mul] at he
  linarith only [he, hb, sq_pos_of_pos hd]

private lemma trace_budget {s b d K V N : ℝ} (hd : 0 < d) (hb : s + 2 * d ≤ b)
    (hk : 0 ≤ K) (hv : 0 ≤ V) :
    V * (2 * N * d) ^ 2 + d * (V * (K * (2 * N * d) ^ 2 + 2 * (2 * N * d) * N)) ≤
      d ^ 2 * (4 * V * N ^ 2 * (2 + K * (b - s))) := by
  have h := mul_nonneg (show 0 ≤ 4 * V * N ^ 2 * K * d ^ 2 by positivity)
    (show 0 ≤ b - s - d by linarith only [hd, hb])
  linarith only [h]

omit [SigmaCompactSpace M] [T2Space M] in
private lemma heat_residual (g : SmoothRiemannianMetric I M)
    (h : C^∞⟮I, M; ℝ⟯) (u : ℝ → C^∞⟮I, M; ℝ⟯) (t : ℝ) (x : M)
    (hd : HasDerivAt (fun τ => u τ x) (ΔG g (u t) x) t) :
    let v := fun τ => u τ + (-1 : ℝ) • h
    deriv (fun τ => v τ x) t - ΔG g (v t) x = ΔG g h x := by
  intro v
  have hx : deriv (fun τ => v τ x) t = ΔG g (u t) x :=
    (hd.add_const (-1 * h x)).deriv
  rw [hx, show v t = u t + (-1 : ℝ) • h from rfl, Δ_g_add, laplace_scale]
  ring

/-- The value trace is used before testing and is never differentiated. -/
theorem native_gradient_trace {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeGradientTraceContract S := by
  intro hS s b K V N hsb hk hv hn hreg hl hvol h u hu hd hN hf g μ
  let C := 4 * V * N ^ 2 * (2 + K * (b - s))
  have hc : 0 ≤ C := by
    have hb := sub_pos.mpr hsb
    dsimp only [C]
    positivity
  refine ⟨C + 1, by positivity, ?_⟩
  intro d hd' hb
  let a := s + d
  let v := fun t => u t + (-1 : ℝ) • h
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => v p.1 p.2) (D.regular ×ˢ (univ : Set M)) :=
    hu.add ((contMDiffOn_const (c := (-1 : ℝ))).mul
      (h.contMDiff.comp contMDiff_snd).contMDiffOn)
  have ht (r : ℝ) (hr : r ∈ Icc 0 d) : a + r ∈ Ioc s b := by
    dsimp only [a]
    exact ⟨by linarith only [hr.1, hd'], by linarith only [hr.2, hb]⟩
  obtain ⟨hm, L, hL⟩ := hvol d hd' hb
  have hB (r : ℝ) (hr : r ∈ Icc 0 d) (x : M) : |v (a + r) x| ≤ 2 * N * d := by
    change |u (a + r) x + -1 * h x| ≤ _
    rw [neg_one_mul, ← sub_eq_add_neg]
    apply (hf _ (ht _ hr) x).trans
    have hle : a + r - s ≤ 2 * d := by dsimp only [a]; linarith only [hr.2]
    linarith only [mul_le_mul_of_nonneg_left hle hn]
  have hp (r : ℝ) (hr : r ∈ Icc 0 d) (x : M) :
      |deriv (fun τ => v τ x) (a + r) - ΔG (g (a + r)) (v (a + r)) x| ≤ N := by
    rw [heat_residual (g (a + r)) h u (a + r) x (hd _ (ht _ hr) x)]
    exact hN _ (ht _ hr) x
  have hh := native_scalar_action S hS a d K V (2 * N * d) N hd' hk (by positivity) hn
    (fun r hr => hreg (ht _ hr)) (fun r hr => hl _ (ht _ hr)) hm L hL v hs hB hp
  obtain ⟨r, hr, hi, he⟩ := good_lag hd' hh.1.1 hh.1.2
    (hh.2.trans (trace_budget hd' hb hk hv))
  refine ⟨a + r, ⟨le_add_of_nonneg_right hr.1, ?_⟩, hi, he⟩
  dsimp only [a]
  linarith only [hr.2]

end DifferentialGeometry.PDE.RicciFlow
end
