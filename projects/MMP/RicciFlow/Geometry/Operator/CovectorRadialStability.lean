/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovectorConnectionIdealTest

/-! # Strong physical stability of native aligned radial tests -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
namespace DifferentialGeometry.Geometry.Riemannian.Forms.ScalarComparison

private theorem radial_point_unique {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v w z : V) (a : ℝ)
    (ha : a ≤ ‖v‖) (hw : ‖w‖ = a) (hz : ‖z‖ = a)
    (hvw : ⟪v, w⟫_ℝ = ‖v‖ * a) (hvz : ⟪v, z⟫_ℝ = ‖v‖ * a) : w = z := by
  by_cases hv : v = 0
  · have hw0 : ‖w‖ = 0 := le_antisymm (hw.trans_le (by simpa [hv] using ha)) (norm_nonneg _)
    have hz0 : ‖z‖ = 0 := le_antisymm (hz.trans_le (by simpa [hv] using ha)) (norm_nonneg _)
    rw [norm_eq_zero.mp hw0, norm_eq_zero.mp hz0]
  · have hw' := inner_eq_norm_mul_iff_real.mp (hvw.trans (congrArg (fun b => ‖v‖ * b) hw.symm))
    have hz' := inner_eq_norm_mul_iff_real.mp (hvz.trans (congrArg (fun b => ‖v‖ * b) hz.symm))
    rw [hw] at hw'
    rw [hz] at hz'
    exact (smul_right_injective V (norm_ne_zero_iff.mpr hv)) (hw'.symm.trans hz')

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem aligned_coordinates (g : SmoothRiemannianMetric I M)
    (c : ℕ → M) (hc : ∀ x : M, ∃ n, x ∈ smoothOrthoOpen (I := I) (c n))
    (u w : CovectorL2 g) (b : ScalarL2 g)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ b x ∧ b x ≤ physicalNorm g u x)
    (hw : Aligned g (physicalNorm g) u w b) :
    covectorCoordinates g c hc w = radialLp (covectorCoordinates g c hc u) b 0 := by
  let μ := riemannianVolumeMeasure I M g
  let A := covectorCoordinates g c hc
  have hwb : ∀ᵐ x ∂μ, ‖A w x‖ = b x := by
    have h := covectorCoordinates_physicalNorm g c hc w
    rw [hw.1] at h
    exact h
  have hub : ∀ᵐ x ∂μ, 0 ≤ b x ∧ b x ≤ ‖A u x‖ := by
    filter_upwards [hb, covectorCoordinates_physicalNorm g c hc u] with x hx hn
    simpa only [← hn] using hx
  let f := fun x => physicalNorm g u x * b x - ⟪A u x, A w x⟫_ℝ
  have hip : Integrable (fun x => physicalNorm g u x * b x) μ := by
    simpa only [Real.inner_apply, mul_comm] using
      L2.integrable_inner (𝕜 := ℝ) (physicalNorm g u) b
  have hif : Integrable f μ := hip.sub (L2.integrable_inner (𝕜 := ℝ) (A u) (A w))
  have hf : 0 ≤ᵐ[μ] f := by
    filter_upwards [hwb, covectorCoordinates_physicalNorm g c hc u] with x hwx hux
    have hle := real_inner_le_norm (A u x) (A w x)
    change 0 ≤ physicalNorm g u x * b x - ⟪A u x, A w x⟫_ℝ
    rw [hux, hwx] at hle
    linarith
  have hz : (∫ x, f x ∂μ) = 0 := by
    rw [show (∫ x, f x ∂μ) = (∫ x, physicalNorm g u x * b x ∂μ) -
      ∫ x, ⟪A u x, A w x⟫_ℝ ∂μ from
      integral_sub hip (L2.integrable_inner (𝕜 := ℝ) (A u) (A w))]
    have he : (∫ x, physicalNorm g u x * b x ∂μ) = ⟪physicalNorm g u, b⟫_ℝ := by
      rw [L2.inner_def]
      simp only [Real.inner_apply, mul_comm, μ]
    rw [he, ← L2.inner_def, covectorCoordinates_inner g c hc, hw.2, sub_self]
  have he := (integral_eq_zero_iff_of_nonneg_ae hf hif).mp hz
  have hr := radialLp_norm_inner (A u) b hub
  apply Lp.ext
  filter_upwards [he, hwb, hub, hr, covectorCoordinates_physicalNorm g c hc u]
    with x hx hwx hbx hrx hux
  apply radial_point_unique (A u x) (A w x) (radialLp (A u) b 0 x) (b x)
    hbx.2 hwx hrx.1 _ hrx.2
  change physicalNorm g u x * b x - ⟪A u x, A w x⟫_ℝ = 0 at hx
  rw [← hux] at hx
  linarith

/-- Strong physical input convergence forces strong convergence of native aligned tests. -/
theorem aligned_strong_tendsto (g : SmoothRiemannianMetric I M)
    {u w : ℕ → CovectorL2 g} {u₀ w₀ : CovectorL2 g}
    {b : ℕ → ScalarL2 g} {b₀ : ScalarL2 g}
    (hu : Tendsto u atTop (𝓝 u₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (had : ∀ j, ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ b j x ∧ b j x ≤ physicalNorm g (u j) x)
    (had₀ : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ b₀ x ∧ b₀ x ≤ physicalNorm g u₀ x)
    (hw : ∀ j, Aligned g (physicalNorm g) (u j) (w j) (b j))
    (hw₀ : Aligned g (physicalNorm g) u₀ w₀ b₀) :
    Tendsto w atTop (𝓝 w₀) := by
  classical
  cases isEmpty_or_nonempty M with
  | inl he =>
      let := he
      have hv (v : CovectorL2 g) : v = 0 := by
        apply norm_eq_zero.mp
        rw [← physicalNorm_norm g v]
        have hz : physicalNorm g v = 0 := Lp.ext (Eventually.of_forall fun x => isEmptyElim x)
        rw [hz, norm_zero]
      have hwz : w = fun _ => 0 := funext fun j => hv (w j)
      rw [hwz, hv w₀]
      exact tendsto_const_nhds
  | inr he =>
      let := he
      obtain ⟨c, hc⟩ := exists_frame_centers (I := I) (M := M)
      let A := covectorCoordinates g c hc
      have hAu := (A.continuous.tendsto u₀).comp hu
      have hz : ∀ᵐ x ∂riemannianVolumeMeasure I M g, A u₀ x = 0 → b₀ x = 0 := by
        filter_upwards [had₀, covectorCoordinates_physicalNorm g c hc u₀] with x hx hn
        intro hzero
        change ‖A u₀ x‖ = physicalNorm g u₀ x at hn
        have hb0 : b₀ x ≤ 0 := by simpa only [← hn, hzero, norm_zero] using hx.2
        exact le_antisymm hb0 hx.1
      have hr := radialLp_joint_tendsto hAu hb hz
      have heq j := aligned_coordinates g c hc (u j) (w j) (b j) (had j) (hw j)
      have heq₀ := aligned_coordinates g c hc u₀ w₀ b₀ had₀ hw₀
      rw [← heq₀] at hr
      have hAw : Tendsto (fun j => A (w j)) atTop (𝓝 (A w₀)) :=
        hr.congr' (Eventually.of_forall fun j => (heq j).symm)
      exact (covectorCoordinates_isometry g c hc).tendsto_nhds_iff.mpr hAw

end DifferentialGeometry.Geometry.Riemannian.Forms.ScalarComparison
