/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.RescaledJetBounds
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingChartDomain

/-! # Interior bounds for normalized stationary tensors at the blow-down scale -/

noncomputable section
open Filter Set Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

/-- Uniform on narrower annuli after simultaneous parabolic and amplitude rescaling.
The amplitude, stationary tensor and annular supremum can all depend on the scale. -/
theorem eventually_rescaled_stable (C : NormalEndChart g f) (hs : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates) {a b δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (j : ℕ) :
    ∃ H ≥ 0, ∀ᶠ R : ℝ in atTop, ∀ hR : 0 < R, ∀ A : Two, SteadyStabilityEquation g (-f) A →
      ∀ B ≥ 0, (∀ z, a * R ≤ f z → f z ≤ b * R → covariantJetSize g A 0 z ≤ B) →
      ∀ x, (a + δ) * R ≤ f x → f x ≤ (b - δ) * R → ∀ m : ℝ,
        covariantJetSize (scaleMetric R⁻¹ (inv_pos.mpr hR) g) (m • A) j x ≤ H * (R * |m| * B) := by
  obtain ⟨H,hH,h⟩ := eventually_stable_annular_jets C hs hc j ha hδ (b := b)
  refine ⟨H,hH,h.mono fun R hi hR A hA B hB hb x hx hx' m => ?_⟩
  have hv := hi A hA B hB hb x hx hx' j le_rfl
  rw [tensorJet_rescale g hR]
  calc (√R) ^ (2 + j) * (|m| * covariantJetSize g A j x) ≤
      (√R) ^ (2 + j) * (|m| * ((H * B) * (√R)⁻¹ ^ j)) := by
        gcongr
        simpa only [zero_add] using hv
       _ = H * (R * |m| * B) := by
        rw [pow_add,Real.sq_sqrt hR.le,inv_pow]
        field_simp [(Real.sqrt_pos.mpr hR).ne']


/-- At each converging spacetime point with interior time, a bound on every
relative potential strip gives uniformly bounded intrinsic tensor jets at the moving points. -/
theorem bounded_scaled_stable_at_moving_points (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f) (hc : C.ScaledCurvatureEstimates)
    {ι : Type*} {L : Filter ι} {R t m : ι → ℝ} {y : ι → Cart} {A : ι → Two} {T : ℝ} {Y : Cart}
    (hR : Tendsto R L atTop) (ht : Tendsto t L (𝓝 T)) (hy : Tendsto y L (𝓝 Y))
    (hT : T ∈ Ioo (0 : ℝ) 1) (hY : Y ≠ 0) (hpos : ∀ i, 0 < R i)
    (hA : ∀ i, SteadyStabilityEquation g (-f) (A i))
    (hstrip : ∀ a b : ℝ, 0 < a → a < b → b < 1 → ∃ B : ℝ, ∀ᶠ i in L,
      ∃ K ≥ 0, R i * |m i| * K ≤ B ∧
        ∀ z, a * R i ≤ f z → f z ≤ b * R i → covariantJetSize g (A i) 0 z ≤ K) (j : ℕ) :
    ∃ H : ℝ, ∀ᶠ i in L, covariantJetSize (scaleMetric (R i)⁻¹ (inv_pos.mpr (hpos i)) g)
      (m i • A i) j (normalMovingMap C (R i) (t i) (y i)) ≤ H := by
  let a := (1 - T) / 2
  let b := 1 - T / 2
  let δ := min (1-T) T / 8
  have ha : 0 < a := half_pos (sub_pos.mpr hT.2)
  have hd : 0 < δ := div_pos (lt_min (sub_pos.mpr hT.2) hT.1) (by norm_num)
  have h₁ : a + δ < 1 - T := by dsimp [a,δ]; linarith [min_le_left (1-T) T,hT.2]
  have h₂ : 1 - T < b - δ := by dsimp [b,δ]; linarith [min_le_right (1-T) T,hT.1]
  obtain ⟨B,hstrip⟩ := hstrip a b ha (by linarith) (by dsimp [b]; linarith [hT.1])
  obtain ⟨H,hH,h⟩ := eventually_rescaled_stable C hs hc (a := a) (b := b) ha hd j
  refine ⟨H * B,?_⟩
  filter_upwards [hR.eventually h,hstrip,eventually_moving_levels C hR ht hy hT.2 hY h₁ h₂]
    with i hi hi' hx
  obtain ⟨K,hK,hKB,hbound⟩ := hi'
  exact (hi (hpos i) (A i) (hA i) K hK hbound _ hx.2.2.2.1 hx.2.2.2.2 (m i)).trans
    (mul_le_mul_of_nonneg_left hKB hH)

end BryantLaw
