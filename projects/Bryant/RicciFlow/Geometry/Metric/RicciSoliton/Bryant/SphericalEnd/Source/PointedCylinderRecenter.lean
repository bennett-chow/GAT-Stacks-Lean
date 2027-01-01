/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.IntrinsicWindowMotion
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PointedCylinderWindows

/-! # Exactly pointed intrinsic windows at bounded moving preimages -/
noncomputable section
open Set Function Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private abbrev Ic := (𝓡 3).prod 𝓘(ℝ)
private abbrev I₄ := 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]

/-- A single translated and rotated chart array serves all fixed windows and
all derivative orders, also when the observer specifies the scalar scale. -/
theorem pointedCylinderWindowLimit_of_bounded_lifts (g : SmoothRiemannianMetric I₄ M)
    (z p : ℕ → M) (c r : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hr : ∀ n, 0 < r n)
    (α q : RoundLink) (D : ∀ n, MarkedBandStage g (z n) (c n) (hc n) ⟨-1, by norm_num⟩ q n)
    {b : ℝ} (hlifts : ∀ᶠ n in atTop, p n ∈ (D n).chart '' (univ ×ˢ Icc (-b) b))
    (hratio : Tendsto (fun n => (Real.sqrt (r n))⁻¹ ^ 2 / (c n) ^ 2) atTop (𝓝 1)) :
    ∃ J : ℕ, Nonempty (PointedCylinderWindowLimit g (fun n => p (n+J)) (fun n => r (n+J)) α) := by
  classical
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hlifts
  let i (n : ℕ) := n + J
  choose w hw hmark using fun n : ℕ => hJ (i n) (Nat.le_add_left ..)
  choose e _ he using fun n => exists_sphereDiffeo_det_one (n := 3) (by decide) α (w n).1
  let Φ n := movedCylinderChart (e n) (w n).2 (D (i n)).chart
  have hpoint (n : ℕ) : Φ n (α,0) = p (i n) := by
    change (D (i n)).chart (roundCylinderDiffeomorph (n := 3) (e n) (w n).2 (α,0)) = _
    simpa only [roundCylinderDiffeomorph_apply,he,add_zero,Prod.eta] using hmark n
  let s n := (Real.sqrt (r n))⁻¹
  let ratio n := (s n)^2/(c n) ^ 2
  have hs n : 0 < s n := inv_pos.mpr (Real.sqrt_pos.mpr (hr n))
  have hratioPos n : 0 < ratio n := div_pos (sq_pos_of_pos (hs n)) (sq_pos_of_pos (hc n))
  let dim := Real.sqrt (Module.finrank ℝ (Euc 3 × ℝ) : ℝ)
  let err (n : ℕ) := ratio n * (1 / ((n : ℝ) + 1)) + |ratio n - 1| * dim
  have hzero : Tendsto err atTop (𝓝 0) := by
    have hratio : Tendsto ratio atTop (𝓝 1) := hratio
    simpa only [err,one_mul,sub_self,abs_zero,zero_mul,add_zero] using
      (hratio.mul tendsto_one_div_add_atTop_nhds_zero_nat).add
        ((hratio.sub_const 1).abs.mul_const dim)
  refine ⟨J,⟨⟨fun n => hr (i n),Φ,hpoint,?_⟩⟩⟩
  intro k
  let W := (k : ℝ)+1
  let A := b+W
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually_gt_atTop A)
  let v (n : ℕ) := i (n+N)
  have hv (n : ℕ) : N ≤ v n := by dsimp [v,i]; omega
  have hA (n : ℕ) : A ≤ (v n : ℝ)+1 := by linarith [hN (v n) (hv n)]
  have hsrc (n : ℕ) : (cylinderWindow A : Set RoundCylinder) ⊆ (D (v n)).chart.source := by
    rw [(D (v n)).source]
    intro z hz
    exact ⟨mem_univ _,by linarith [hz.2.1,hA n],by linarith [hz.2.2,hA n]⟩
  have hfit (n : ℕ) : |(w (n+N)).2|+W ≤ A := by
    have hb : |(w (n+N)).2| ≤ b := abs_le.mpr (hw (n+N)).2
    dsimp [A]
    linarith
  let hΦ n := cylinderWindow_subset_movedChart (e (n+N)) (w (n+N)).2 (hfit n)
    (D (v n)).chart (hsrc n)
  refine ⟨N,hΦ,?_⟩
  intro _ L K hK order ε hε
  have hsmall := hzero.eventually_lt_const hε
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hsmall
  refine ⟨max N₀ order,fun n hn => ?_⟩
  have hnv : n ≤ v n := by dsimp [v,i]; omega
  have hx := hN₀ (v n) (by omega)
  apply (metricDerivNormSupOn_le_of_forall _ _ _ _ _ (err (v n)) ?_ ?_).trans_lt hx
  · dsimp [err,dim]
    positivity [hratioPos (v n)]
  · intro j hj z _
    have hraw := (D (v n)).jets A (hA n) (hsrc n) j (by omega)
      (cylinderWindowMotion (e (n+N)) (w (n+N)).2 (hfit n) z)
    let G := markedWindowMetric g (c (v n)) (hc _) (Φ (n+N)) W (hΦ n)
    have h₀ : metricDerivNorm j G L L z ≤ 1/((v n : ℝ)+1) :=
      (metricDerivNorm_movedCylinderChart (e (n+N)) (w (n+N)).2 (hfit n) g (c (v n))
        (hc _) (D (v n)).chart (hsrc n) ⟨-1, by norm_num⟩ j z).le.trans hraw
    have hscaled := markedWindowMetric_scale_ratio g (c (v n)) (s (v n)) (hc _) (hs _)
      (Φ (n+N)) W (hΦ n)
    change metricDerivNorm j (markedWindowMetric g (s (v n)) (hs _) (Φ (n+N)) W (hΦ n)) L L z ≤ _
    rw [hscaled]
    exact (metricDerivNorm_scaleMetric_left_le (ratio (v n)) (hratioPos _) G L j z).trans
      (add_le_add (mul_le_mul_of_nonneg_left h₀ (hratioPos _).le) le_rfl)

end BryantBlueprint.SphericalEnd
