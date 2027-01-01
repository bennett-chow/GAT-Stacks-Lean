/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellScaling.Metric

/-! Reusing marked shell charts after changing to the unit of the next larger scale. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]

private theorem abs_rescaled_sub {s t y ε : ℝ} (hs : 0 < s) (h : |t - y| < ε) :
    |s⁻¹*t - s⁻¹*y| < s⁻¹*ε := by
  rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hs)]
  exact mul_lt_mul_of_pos_left h (inv_pos.mpr hs)

/-- A marked map in the smaller unit is a marked map in the larger unit after radial
reparameterization. Its Cartesian derivative error acquires precisely the length factor. -/
theorem IsMarkedC1RoundShellApproximation.rescaled {Q : RoundSphereQuotient V 3}
    {g : SmoothRiemannianMetric (𝓡 4) M} {p : M} {a b ε : ℝ}
    {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}
    (h : IsMarkedC1RoundShellApproximation Q g p a b ε e) (ha : 0 < a)
    (hε : 0 < ε) {s : ℝ} (hs : 1 ≤ s) :
    let G := scaleMetric (s⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (zero_lt_one.trans_le hs))) g
    IsMarkedC1RoundShellApproximation Q G p (a/s) (b/s) (s*ε)
      (rescaledRoundShellMap Q e (zero_lt_one.trans_le hs)) := by
  intro G
  have hs₀ := zero_lt_one.trans_le hs
  let A := roundShellDilation Q s hs₀
  have he : ε ≤ s*ε := le_mul_of_one_le_left hε.le hs
  have hei : s⁻¹*ε ≤ s*ε :=
    mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ hs).trans hs) hε.le
  let d (x : M) := (riemannianEDistOf g x p).toReal
  have hscale (x : M) : (riemannianEDistOf G x p).toReal = s⁻¹*d x := by
    dsimp only [G,d]
    rw [edistOf_scale,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_sq (inv_pos.mpr hs₀).le]
  have hband (z : positiveRadius × Q.Q) (hz : z ∈ roundShell Q (a/s) (b/s)) :
      A z ∈ roundShell Q a b := by
    change a ≤ s*z.1.val ∧ s*z.1.val ≤ b
    simpa only [mul_comm s] using ⟨(div_le_iff₀ hs₀).mp hz.1,(le_div_iff₀ hs₀).mp hz.2⟩
  constructor
  · refine ⟨fun z hz => ⟨trivial,h.source (hband z hz)⟩,?_,?_,?_⟩
    · intro z hz u v
      apply (h.metric.rescaled hs₀ z hz u v).trans
      gcongr
    · intro z hz
      change |(riemannianEDistOf G (e (A z)) p).toReal - z.1.val| < _
      rw [hscale]
      have hh : |d (e (A z)) - s*z.1.val| < ε := h.forward _ (hband z hz)
      have h' := abs_rescaled_sub hs₀ hh
      rw [inv_mul_cancel_left₀ hs₀.ne'] at h'
      exact h'.trans_le hei
    · intro x hx hx'
      rw [hscale] at hx hx'
      have hh : a/s ≤ d x/s := by simpa only [div_eq_inv_mul] using hx
      have hh' : d x/s ≤ b/s := by simpa only [div_eq_inv_mul] using hx'
      obtain ⟨hx₀,hmark⟩ := h.capture x ((div_le_div_iff_of_pos_right hs₀).mp hh)
        ((div_le_div_iff_of_pos_right hs₀).mp hh')
      refine ⟨⟨hx₀,trivial⟩,?_⟩
      rw [hscale]
      exact (abs_rescaled_sub hs₀ hmark).trans_le hei
  · intro x hx hx'
    have h₁ : a ≤ ‖s • x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs₀,mul_comm]; exact (div_le_iff₀ hs₀).mp hx
    have h₂ : ‖s • x‖ ≤ b := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs₀,mul_comm]; exact (le_div_iff₀ hs₀).mp hx'
    have h₃ := h.cartesian _ h₁ h₂
    have hy : s • x ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le h₁).ne'
    have hsource : roundShellCover Q (s • x) ∈ e.source := by
      apply h.source
      change a ≤ (roundShellCover Q (s • x)).1.val ∧ (roundShellCover Q (s • x)).1.val ≤ b
      rw [roundShellCover_radius Q _ hy]; exact ⟨h₁,h₂⟩
    have hq := rescaledRoundShellMap_cartesian Q g e hs₀
      (norm_ne_zero_iff.mp ((div_pos ha hs₀).trans_le hx).ne') hsource
    refine ⟨hq.1 ▸ h₃.1.trans_le he,hq.2.trans_lt ?_⟩
    rw [mul_comm s]
    exact mul_lt_mul_of_pos_right h₃.2 hs₀

end DifferentialGeometry.FourManifold
