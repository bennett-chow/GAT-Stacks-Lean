/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalGaussianDelta
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixAtlas
import RicciFlow.Analysis.Heat.Evolving.NormalPolynomialAmplitudes

/-!
# The later-volume delta law of every actual finite parametrix

The retained normal charts prove both the signed weak limit and convergence
of the absolute mass to one. The same atlas and coefficient family are used
for every finite order; the potential is arbitrary and the parametrix may
change sign.
-/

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
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem transformed_amplitude_later_limit
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) {s : ℝ} (hs : s ∈ J) (y : M)
    (f : ℝ → ℝ) (hf : Continuous f) (hf0 : f 0 = 0) (φ : M → ℝ) (hφ : Continuous φ) :
    (∀ t ∈ J, s < t → Integrable (fun x => gaussianPhase (Module.finrank ℝ E) (t - s)
      ((riemannianEDistOf (g t) x y).toReal ^ 2) *
        (f (normalParametrixAmplitude g d.coefficients d.domain d.radius N s (t, y, x)) * φ x))
      (riemannianVolumeMeasure (I := I) (M := M) (g t))) ∧
    Tendsto (fun t => ∫ x, gaussianPhase (Module.finrank ℝ E) (t - s)
      ((riemannianEDistOf (g t) x y).toReal ^ 2) *
        (f (normalParametrixAmplitude g d.coefficients d.domain d.radius N s (t, y, x)) * φ x)
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) (𝓝[>] s) (𝓝 (f 1 * φ y)) := by
  obtain ⟨i, w, hw, hwy⟩ := d.cover y
  have hbase (t : ℝ) (ht : t ∈ J) : (t, y) ∈ (d.tubes i).base := by
    rw [← hwy]
    exact d.tube_base i t ht w (d.core_subset i hw)
  let a (t : ℝ) (x : M) :=
    f (normalParametrixAmplitude g d.coefficients d.domain d.radius N s (t, y, x)) * φ x
  have hamp := contMDiffOn_normalParametrixAmplitude g d.coefficients d.isOpen_domain
    d.base d.radius N d.smooth_phase (fun j _ => d.smooth_coefficients j) d.cutoff_zero
  have ha : ContinuousOn (Function.uncurry a) ({t | (t, y) ∈ (d.tubes i).base} ×ˢ univ) :=
    (hf.comp_continuousOn (hamp.continuousOn.comp
      (f := fun q : ℝ × M => (s, q.1, y, q.2))
      (continuous_const.prodMk (continuous_fst.prodMk
        (continuous_const.prodMk continuous_snd))).continuousOn
      (fun q hq => d.full_base q.1 ((d.tubes i).time_subset (a := (q.1, y)) hq.1).1 y))).mul
        (hφ.comp continuous_snd).continuousOn
  have hz (t : ℝ) (_ : (t, y) ∈ (d.tubes i).base) (x : M)
      (hx : x ∉ riemannianClosedBallOf (g t) y (2 * d.radius)) : a t x = 0 := by
    have hχ := normalCutoff_eq_zero_of_ofReal_lt g d.finite_distance d.radius_pos
      (q := (t, y, x)) (lt_of_not_ge hx)
    simp only [a, normalParametrixAmplitude, hχ, zero_mul, hf0]
  have h := normalGaussian_slice_tendsto b g (d.tubes i) (hbase s hs)
    (by linarith [d.radius_pos] : 0 < 2 * d.radius)
    (by linarith [d.tube_radius i, d.radius_pos] : 2 * d.radius < (d.tubes i).radius) a ha hz
  have hdiag : a s y = f 1 * φ y := by
    dsimp only [a]
    rw [normalParametrixAmplitude_diagonal g d.coefficients d.radius_pos N s y
      (d.diagonal s hs y).1 (d.diagonal s hs y).2]
  exact ⟨fun t ht hst => h.1 t (hbase t ht) hst, hdiag ▸ h.2⟩

/-- Every actual finite truncation is integrable against continuous later tests
and has the original later-volume delta limit. -/
theorem NormalParametrixAtlas.later_integrable_and_tendsto
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) {s : ℝ} (hs : s ∈ J) (y : M)
    (φ : M → ℝ) (hφ : Continuous φ) :
    (∀ t ∈ J, s < t → Integrable
      (fun x => normalParametrix g d.coefficients d.domain d.radius N s (t, y, x) * φ x)
      (riemannianVolumeMeasure (I := I) (M := M) (g t))) ∧
    Tendsto (fun t => ∫ x, normalParametrix g d.coefficients d.domain d.radius N s (t, y, x) * φ x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) (𝓝[>] s) (𝓝 (φ y)) := by
  have h := transformed_amplitude_later_limit b g d N hs y id continuous_id rfl φ hφ
  have he (t : ℝ) :
      (fun x => normalParametrix g d.coefficients d.domain d.radius N s (t, y, x) * φ x) =
      fun x => gaussianPhase (Module.finrank ℝ E) (t - s)
        ((riemannianEDistOf (g t) x y).toReal ^ 2) *
        (id (normalParametrixAmplitude g d.coefficients d.domain d.radius N s (t, y, x)) *
          φ x) := by
    funext x
    rw [normalParametrix_eq_gaussian_mul_amplitude, riemannianEDistOf_comm (g t) y x]
    exact mul_assoc _ _ _
  simp_rw [he]
  simpa only [id_eq, one_mul] using h

/-- The actual absolute later mass tends to one, even when the finite
parametrix is signed. This supplies the needed absolute-mass control. -/
theorem NormalParametrixAtlas.later_absolute_mass_tendsto
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) {s : ℝ} (hs : s ∈ J) (y : M) :
    Tendsto (fun t => ∫ x, |normalParametrix g d.coefficients d.domain d.radius N s (t, y, x)|
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) (𝓝[>] s) (𝓝 (1 : ℝ)) := by
  have h := (transformed_amplitude_later_limit b g d N hs y abs continuous_abs
    abs_zero (fun _ => 1) continuous_const).2
  simp only [abs_one, mul_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hts : 0 < t - s := sub_pos.mpr ht
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    dsimp only
    rw [normalParametrix_eq_gaussian_mul_amplitude, abs_mul,
      riemannianEDistOf_comm (g t) y x]
    have hg : 0 ≤ gaussianPhase (Module.finrank ℝ E) (t - s)
        ((riemannianEDistOf (g t) x y).toReal ^ 2) := by
      unfold gaussianPhase
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
    rw [abs_of_nonneg hg])

end HeatParametrix
