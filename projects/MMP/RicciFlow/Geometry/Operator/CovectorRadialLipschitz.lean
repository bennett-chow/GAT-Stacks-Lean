/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovectorL2Radial

/-! # Quantitative stability of native aligned radial tests -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
namespace DifferentialGeometry.Geometry.Riemannian.Forms.ScalarComparison

private lemma radial_point_fixed_dist {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u v : V) (b : ℝ) (hb0 : 0 ≤ b) (hb : b ≤ ‖u‖) :
    ‖(b / ‖u‖) • u - (b / ‖v‖) • v‖ ≤ 2 * ‖u - v‖ := by
  by_cases hu : u = 0
  · have hbz : b = 0 := le_antisymm (by simpa only [hu, norm_zero] using hb) hb0
    simp only [hbz, zero_div, zero_smul, sub_zero, norm_zero]
    positivity
  by_cases hv : v = 0
  · rw [hv, smul_zero, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hb0 (norm_nonneg _)), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]
    linarith [norm_nonneg u]
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have he : u - (‖u‖ / ‖v‖) • v = (u - v) + (1 - ‖u‖ / ‖v‖) • v := by
    rw [sub_smul, one_smul]
    abel
  have hn : ‖(1 - ‖u‖ / ‖v‖) • v‖ = |‖v‖ - ‖u‖| := by
    rw [norm_smul, Real.norm_eq_abs, ← abs_of_pos hvn, ← abs_mul]
    congr 1
    rw [abs_of_pos hvn]
    field_simp
  have hsub : ‖u - (‖u‖ / ‖v‖) • v‖ ≤ 2 * ‖u - v‖ := by
    rw [he]
    calc
      _ ≤ ‖u - v‖ + ‖(1 - ‖u‖ / ‖v‖) • v‖ := norm_add_le _ _
      _ = ‖u - v‖ + |‖v‖ - ‖u‖| := by rw [hn]
      _ ≤ ‖u - v‖ + ‖v - u‖ := add_le_add le_rfl (abs_norm_sub_norm_le v u)
      _ = _ := by rw [norm_sub_rev v u]; ring
  have hr : (b / ‖u‖) • u - (b / ‖v‖) • v =
      (b / ‖u‖) • (u - (‖u‖ / ‖v‖) • v) := by
    rw [smul_sub, smul_smul]
    congr 2
    field_simp
  rw [hr, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hb0 hun.le)]
  calc
    _ ≤ 1 * ‖u - (‖u‖ / ‖v‖) • v‖ :=
      mul_le_mul_of_nonneg_right ((div_le_one hun).mpr hb) (norm_nonneg _)
    _ ≤ 2 * ‖u - v‖ := by simpa only [one_mul] using hsub

private lemma radial_ae {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (u : Lp V 2 μ) (b : Lp ℝ 2 μ) :
    radialLp u b 0 =ᵐ[μ] (fun x => (b x / ‖u x‖) • u x) := by
  have h : radialLp u b 0 =ᵐ[μ]
      (fun x => (b x / Real.sqrt (‖u x‖ ^ 2 + (0 : ℝ) ^ 2)) • u x) := MemLp.coeFn_toLp _
  simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs, abs_norm] using h

private lemma radial_fixed_dist {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (u v : Lp V 2 μ) (b : Lp ℝ 2 μ)
    (hb : ∀ᵐ x ∂μ, 0 ≤ b x ∧ b x ≤ ‖u x‖) :
    ‖radialLp u b 0 - radialLp v b 0‖ ≤ 2 * ‖u - v‖ := by
  have hn : ‖(2 : ℝ) • (u - v)‖ = 2 * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [← hn]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (radialLp u b 0) (radialLp v b 0),
    radial_ae u b, radial_ae v b, Lp.coeFn_smul (2 : ℝ) (u - v), Lp.coeFn_sub u v, hb]
    with x hs hu hv ht hd hbx
  rw [hs, ht]
  simp only [Pi.sub_apply, Pi.smul_apply]
  rw [hd, hu, hv, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact radial_point_fixed_dist (u x) (v x) (b x) hbx.1 hbx.2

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

/-- Native radial tests obey a uniform quantitative physical L2 estimate. -/
theorem aligned_dist_le (g : SmoothRiemannianMetric I M)
    {u v w z : CovectorL2 g} {b c : ScalarL2 g}
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ b x ∧ b x ≤ physicalNorm g u x)
    (hc : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ c x ∧ c x ≤ physicalNorm g v x)
    (hw : Aligned g (physicalNorm g) u w b)
    (hz : Aligned g (physicalNorm g) v z c) :
    dist w z ≤ 2 * dist u v + dist b c := by
  classical
  cases isEmpty_or_nonempty M with
  | inl he =>
      let := he
      have hzero (a : CovectorL2 g) : a = 0 := by
        apply norm_eq_zero.mp
        rw [← physicalNorm_norm g a]
        have hn : physicalNorm g a = 0 := Lp.ext (Eventually.of_forall fun x => isEmptyElim x)
        rw [hn, norm_zero]
      rw [hzero w, hzero z, dist_self]
      positivity
  | inr he =>
      let := he
      obtain ⟨p, hp⟩ := exists_frame_centers (I := I) (M := M)
      let A := covectorCoordinates g p hp
      have hA := covectorCoordinates_isometry g p hp
      have hbu : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ b x ∧ b x ≤ ‖A u x‖ := by
        filter_upwards [hb, covectorCoordinates_physicalNorm g p hp u] with x hx hn
        simpa only [← hn] using hx
      rw [← hA.dist_eq w z, ← hA.dist_eq u v]
      change dist (A w) (A z) ≤ 2 * dist (A u) (A v) + dist b c
      rw [aligned_coordinates g p hp u w b hb hw, aligned_coordinates g p hp v z c hc hz]
      calc
        _ ≤ dist (radialLp (A u) b 0) (radialLp (A v) b 0) +
            dist (radialLp (A v) b 0) (radialLp (A v) c 0) := dist_triangle _ _ _
        _ ≤ 2 * dist (A u) (A v) + dist b c := by
          simp only [dist_eq_norm]
          exact add_le_add (radial_fixed_dist (A u) (A v) b hbu)
            (radialLp_scalar_dist_le (A v) b c 0)

end DifferentialGeometry.Geometry.Riemannian.Forms.ScalarComparison
