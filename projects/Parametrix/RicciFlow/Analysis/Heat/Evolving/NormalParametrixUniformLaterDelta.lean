/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalGaussianUniformDelta
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixUniformBound
import RicciFlow.Analysis.Normed.Group.ActionContinuity

/-! # Uniform later-volume delta limits for all finite parametrix orders -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem transformed_amplitude_uniform_on_tube
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) {α : M}
    (T : NormalChartTube b g J α) {C : Set (ℝ × M)}
    (hC : IsCompact C) (hCT : C ⊆ T.base) (hR : 2 * d.radius < T.radius)
    (f : ℝ → ℝ) (hf : Continuous f) (hf0 : f 0 = 0) (φ : M → ℝ) (hφ : Continuous φ) :
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ p ∈ C,
      |(∫ x, gaussianPhase (Module.finrank ℝ E) τ
        ((riemannianEDistOf (g p.1) x p.2).toReal ^ 2) *
          (f (normalParametrixAmplitude g d.coefficients d.domain d.radius N
            (p.1 - τ) (p.1, p.2, x)) * φ x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (g p.1)) - f 1 * φ p.2| < ε := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let a (h : Icc (0 : ℝ) 1) (p : C) (x : M) :=
    f (normalParametrixAmplitude g d.coefficients d.domain d.radius N
      (p.val.1 - h.val) (p.val.1, p.val.2, x)) * φ x
  have hp : Continuous (fun z : (Icc (0 : ℝ) 1 × C) × M => z.1.2.val) :=
    continuous_subtype_val.comp continuous_fst.snd
  have ha : Continuous (fun z : (Icc (0 : ℝ) 1 × C) × M => a z.1.1 z.1.2 z.2) := by
    have hc := (d.continuousOn_terminal_family_amplitude b g N).comp_continuous
      (f := fun z : (Icc (0 : ℝ) 1 × C) × M =>
        (z.1.2.val.1, z.1.1.val, z.1.2.val.2, z.2))
      (hp.fst.prodMk ((continuous_subtype_val.comp continuous_fst.fst).prodMk
        (hp.snd.prodMk continuous_snd)))
      (fun z => ⟨(T.time_subset (hCT z.1.2.property)).1, mem_univ _⟩)
    exact (hf.comp hc).mul (hφ.comp continuous_snd)
  have hz (h : Icc (0 : ℝ) 1) (p : C) (x : M)
      (hx : x ∉ riemannianClosedBallOf (g p.val.1) p.val.2 (2 * d.radius)) : a h p x = 0 := by
    have hχ := normalCutoff_eq_zero_of_ofReal_lt g d.finite_distance d.radius_pos
      (q := (p.val.1, p.val.2, x)) (lt_of_not_ge hx)
    simp only [a, normalParametrixAmplitude, hχ, zero_mul, hf0]
  have h := (normalGaussian_slice_tendstoUniformly b g T Subtype.val
    continuous_subtype_val (fun p => hCT p.property)
    (by linarith [d.radius_pos] : 0 < 2 * d.radius)
    hR
    zero_lt_one a ha hz).2
  have hdiag (p : C) : a ⟨0, ⟨le_rfl, zero_le_one⟩⟩ p p.val.2 = f 1 * φ p.val.2 := by
    dsimp only [a]
    rw [sub_zero, normalParametrixAmplitude_diagonal g d.coefficients d.radius_pos N
      p.val.1 p.val.2 (d.diagonal _ (T.time_subset (hCT p.property)).1 _).1
        (d.diagonal _ (T.time_subset (hCT p.property)).1 _).2]
  intro ε hε
  let G (τ : ℝ) (p : C) : Prop :=
    |(∫ x, gaussianPhase (Module.finrank ℝ E) τ
      ((riemannianEDistOf (g p.val.1) x p.val.2).toReal ^ 2) *
        (f (normalParametrixAmplitude g d.coefficients d.domain d.radius N
          (p.val.1 - τ) (p.val.1, p.val.2, x)) * φ x)
      ∂riemannianVolumeMeasure (I := I) (M := M) (g p.val.1)) - f 1 * φ p.val.2| < ε
  have hl : ∀ᶠ h : Icc (0 : ℝ) 1 in
      𝓝[{h : Icc (0 : ℝ) 1 | 0 < h.val}] ⟨0, ⟨le_rfl, zero_le_one⟩⟩, ∀ p, G h.val p := by
    filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with h hh p
    have hp := hh p
    rw [hdiag p] at hp
    rw [Real.dist_eq, abs_sub_comm] at hp
    exact hp
  obtain ⟨δ, hδ, hd⟩ := RicciFlow.Analysis.exists_delta_of_eventually_pos_Icc zero_lt_one G hl
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds]
    with τ hτ hδτ p hpC
  exact hd τ hτ hδτ ⟨p, hpC⟩

private theorem transformed_amplitude_uniform_compact
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ)
    {S : Set ℝ} (hS : IsCompact S) (hSJ : S ⊆ J)
    (f : ℝ → ℝ) (hf : Continuous f) (hf0 : f 0 = 0) (φ : M → ℝ) (hφ : Continuous φ) :
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ T ∈ S, ∀ y : M,
      |(∫ x, gaussianPhase (Module.finrank ℝ E) τ
        ((riemannianEDistOf (g T) x y).toReal ^ 2) *
          (f (normalParametrixAmplitude g d.coefficients d.domain d.radius N
            (T - τ) (T, y, x)) * φ x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (g T)) - f 1 * φ y| < ε := by
  classical
  let C (i : {i // i ∈ d.indices}) :=
    S ×ˢ ((extChartAt I (d.cores i).center).symm '' (d.cores i).carrier)
  have hC (i : {i // i ∈ d.indices}) : IsCompact (C i) :=
    hS.prod ((d.cores i).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt_symm (d.cores i).center).mono (d.cores i).subset_target))
  have hCT (i : {i // i ∈ d.indices}) : C i ⊆ (d.tubes i).base := by
    rintro ⟨t, p⟩ ⟨ht, x, hx, rfl⟩
    exact d.tube_base i t (hSJ ht) x (d.core_subset i hx)
  intro ε hε
  have hall := Filter.eventually_all.mpr (fun i : {i // i ∈ d.indices} =>
    transformed_amplitude_uniform_on_tube b g d N (d.tubes i) (hC i) (hCT i)
      (by linarith [d.tube_radius i, d.radius_pos]) f hf hf0 φ hφ ε hε)
  filter_upwards [hall] with τ hτ T hT y
  obtain ⟨i, hy⟩ := d.cover y
  exact hτ i (T, y) ⟨hT, hy⟩

/-- For every finite order and continuous signed test, the actual later-volume
parametrix integral tends to the test uniformly in all poles and compact terminal
times. The retained atlas and coefficient sequence are independent of the order. -/
theorem NormalParametrixAtlas.later_delta_uniform_compact_terminal
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ)
    {S : Set ℝ} (hS : IsCompact S) (hSJ : S ⊆ J) (φ : M → ℝ) (hφ : Continuous φ) :
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ T ∈ S, ∀ y : M,
      |(∫ x, normalParametrix g d.coefficients d.domain d.radius N (T - τ) (T, y, x) * φ x
        ∂riemannianVolumeMeasure (I := I) (M := M) (g T)) - φ y| < ε := by
  have h := transformed_amplitude_uniform_compact b g d N hS hSJ id continuous_id rfl φ hφ
  intro ε hε
  filter_upwards [h ε hε] with τ hτ T hT y
  have ht := hτ T hT y
  simpa only [normalParametrix_eq_gaussian_mul_amplitude, sub_sub_cancel,
    riemannianEDistOf_comm (g T) y, id_eq, one_mul, mul_assoc] using ht

/-- The absolute later mass of every signed finite parametrix tends to one,
uniformly in all poles and compact terminal times. No positivity of the finite
truncation and no lower bound on its order is assumed. -/
theorem NormalParametrixAtlas.later_absolute_mass_uniform_compact_terminal
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ)
    {S : Set ℝ} (hS : IsCompact S) (hSJ : S ⊆ J) :
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ T ∈ S, ∀ y : M,
      |(∫ x, |normalParametrix g d.coefficients d.domain d.radius N (T - τ) (T, y, x)|
        ∂riemannianVolumeMeasure (I := I) (M := M) (g T)) - 1| < ε := by
  have h := transformed_amplitude_uniform_compact b g d N hS hSJ abs continuous_abs
    abs_zero (fun _ => 1) continuous_const
  intro ε hε
  filter_upwards [h ε hε, self_mem_nhdsWithin] with τ hτ hpos T hT y
  have hτ0 : 0 < τ := hpos
  have he : (fun x => |normalParametrix g d.coefficients d.domain d.radius N
      (T - τ) (T, y, x)|) = fun x => gaussianPhase (Module.finrank ℝ E) τ
      ((riemannianEDistOf (g T) x y).toReal ^ 2) *
        |normalParametrixAmplitude g d.coefficients d.domain d.radius N (T - τ) (T, y, x)| := by
    funext x
    rw [normalParametrix_eq_gaussian_mul_amplitude, sub_sub_cancel, abs_mul,
      riemannianEDistOf_comm (g T) y x]
    have hg : 0 ≤ gaussianPhase (Module.finrank ℝ E) τ
        ((riemannianEDistOf (g T) x y).toReal ^ 2) := by
      unfold gaussianPhase
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
    rw [abs_of_nonneg hg]
  rw [he]
  simpa only [abs_one, mul_one] using hτ T hT y

end HeatParametrix
