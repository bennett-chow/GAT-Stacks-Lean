/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import PointwiseVolume

/-! # A single marked lower comparison on the entire regular open -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

local notation "n" => Module.finrank ℝ E

omit [FiniteDimensional ℂ F] [T2Space G] [CompactSpace G] [T2Space B] in
private theorem transfer_direction (g : ℕ → SmoothRiemannianMetric I G)
    (h : SmoothRiemannianMetric J B) (f : G → B) (hf : ContMDiff I J ∞ f)
    (Ω : TopologicalSpace.Opens G) (q : SmoothRiemannianMetric I Ω)
    (x : Ω) (conv : ∀ v w : E, Tendsto (fun j => (g j).inner x.val v w) atTop
      (𝓝 (q.inner x v w))) (R : ℝ) (good : ∃ᶠ j in atTop, energy (g j) h f x.val < R) :
    markedTrace q h (f ∘ (Subtype.val : Ω → G)) x ≤ (n : ℝ) * (2 * R) := by
  rw [← marked_diagonal]
  have eq : (n : ℝ) * (2 * R) = ∑ _ : Fin n, 2 * R := by simp
  rw [eq]
  refine Finset.sum_le_sum fun i _ => ?_
  let v := frame q x i
  have hu : q.inner x v v = 1 := by simp [v, frame_orthonormal]
  have lim := (conv v v).const_mul (2 * R)
  rw [hu, mul_one] at lim
  rw [mfderiv_comp x (hf.mdifferentiableAt (by simp))
    (contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)),
    ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply]
  apply ge_of_tendsto_of_frequently lim
  apply good.mono
  intro j hj
  exact (SchwarzPotential.pullbackValue_le_energy (g j) h f x.val v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj.le two_pos.le)
      (metric_inner_self_nonneg (g j) x.val v))

/-- Use one reference density and Fatou before taking a limit at
regular points. The full marked trace is continuous on the open. -/
theorem pointwise_recovery (h : SmoothRiemannianMetric J B) (f : G → B) :
    PointwiseRecovery (E := E) h f := by
  intro kh hol κ a b c D M hk curv ha hb hc hD hM
  obtain ⟨R, hR, bound⟩ := smoothing_trace (E := E) h f kh hol κ a b c D M hk curv ha hb hc hD hM
  let K := (n : ℝ) * (2 * R)
  have kp : 0 < K + 1 := by unfold K; positivity
  refine ⟨(K + 1)⁻¹, inv_pos.mpr kp, ?_⟩
  intro g u e steps err Ω q conv F₀
  obtain ⟨_, _, _, _, hf, _⟩ := CanonicalKahler.holomorphic_map_family E F G B (g 0) h
    (steps 0).1.1 kh.1 (steps 0).1.2 kh.2 f hol
  let U := fun j => {x | R ≤ energy (g j) h f x}
  have meas (j) : MeasurableSet (U j) :=
    (isClosed_le continuous_const (energy_contMDiff (g j) h f hf.1).continuous).measurableSet
  have small : Tendsto (fun j => (vol (g j)).real (U j)) atTop (𝓝 0) := by
    have hlim := err.const_mul 2
    rw [mul_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => measureReal_nonneg) (fun j => bound _ _ _ (steps j) _ (meas j) (fun _ hx => hx))
  have smooth : ContMDiff I J ∞ F₀ := hf.1.comp contMDiff_subtype_val
  have cont : Continuous (markedTrace q h F₀) :=
    continuous_const.mul (energy_contMDiff q h F₀ smooth).continuous
  have upper (x : Ω) : markedTrace q h F₀ x ≤ K := by
    by_contra! hx
    have op := isOpen_lt (continuous_const (y := K)) cont
    obtain ⟨y, hy, good⟩ := frequent_regular g U meas small Ω q conv _ op ⟨x, hx⟩
    exact (not_lt_of_ge (transfer_direction g h f hf.1 Ω q y (conv y) R
      (good.mono fun j hj => lt_of_not_ge hj))) hy
  intro x v
  rw [inv_mul_le_iff₀ kp]
  exact (SchwarzPotential.pullbackValue_le_energy q h F₀ x v).trans
    (mul_le_mul_of_nonneg_right ((upper x).trans (le_add_of_nonneg_right zero_le_one))
      (metric_inner_self_nonneg q x v))

end MMPCheck.Projective
end
