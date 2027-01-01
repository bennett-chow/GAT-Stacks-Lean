/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialContact

/-! # From a regular contact to metric lower bounds -/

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
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℝ, ℂ)

variable [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
open ComplexManifold.PotentialCurrent
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow

open scoped Matrix ComplexOrder

local notation "n" => Module.finrank ℂ E
local notation "κ" => Fin n

variable {S : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩


local notation "Sc" => C^∞⟮I, G; ℝ⟯





private theorem regular_maximum {X : Type*} [TopologicalSpace X] (ℓ F : X → ℝ) (x : X)
    (cℓ : Continuous ℓ) (cf : Continuous F) (hc : ∀ z, IsCompact {y | z ≤ ℓ y})
    (up : BddAbove (range F)) (K : ℝ) (hk : 0 < K) :
    ∃ y, ∀ z, F z + K * ℓ z ≤ F y + K * ℓ y := by
  obtain ⟨r, hr⟩ := up
  let b := (F x + K * ℓ x - r) / K
  have bx : b ≤ ℓ x := by
    rw [div_le_iff₀ hk, mul_comm]
    linarith only [show F x ≤ r from hr (mem_range_self x)]
  obtain ⟨y, -, high⟩ := (hc b).exists_isMaxOn ⟨x, bx⟩
    (cf.add (continuous_const.mul cℓ)).continuousOn
  refine ⟨y, fun z => ?_⟩
  by_cases hz : b ≤ ℓ z
  · exact high hz
  refine le_trans ?_ (high bx)
  have lo : ℓ z * K < F x + K * ℓ x - r := (lt_div_iff₀ hk).mp (lt_of_not_ge hz)
  change _ ≤ F x + K * ℓ x
  linarith only [lo, show F z ≤ r from hr (mem_range_self z)]

/-- The pole gives a genuine maximum for each index. Its value and
the correction admit lower bounds on one regular neighborhood, hence
the same positive comparison constant works at all indices there. -/
theorem spatial_metric_floor (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (h : SmoothRiemannianMetric I G) (A : Form E G 2) (δ : ℕ → ℝ)
    (g : ℕ → SmoothRiemannianMetric I G) (u p : ℕ → Sc) (l B M N : ℝ) :
    SpatialMetricFloor Ω h A δ g u p l B M N := by
  rintro kh ⟨ℓ, c, hc, neg, compact, pole⟩ hl hb hd kg form cap upper lower ric x
  obtain ⟨k, target⟩ := exists_targetCurvatureBound h
  let b := 4 * (B + k)
  have hbp : 0 ≤ b := mul_nonneg (by norm_num) (add_nonneg hb target.1)
  let K := (b + 1) / (2 * c)
  have hk : 0 < K := div_pos (by positivity) (by positivity)
  have key : 2 * K * c = b + 1 := by
    unfold K
    field_simp
  let S := fun j => energy (g j) h id
  let F := fun j z => Real.log (1 + S j z) + 2 * p j z
  let R := 2 * l + K * (Module.finrank ℝ E : ℝ)
  let U := Real.log (1 + R) + 2 * M + K * N
  have high (j : ℕ) (z : Ω) : F j z.val + K * (ℓ z - u j z.val) ≤ U := by
    obtain ⟨sm, step⟩ := spatial_schwarz h (g j) (p j) l B k kh (kg j)
      target.1 target hl (ric j)
    let P := fun w => F j w - K * u j w
    have cp : Continuous P := sm.continuous.sub (continuous_const.mul (u j).contMDiff.continuous)
    have up : BddAbove (range (fun y : Ω => P y.val)) :=
      (isCompact_range cp).bddAbove.mono (range_comp_subset_range (Subtype.val : Ω → G) P)
    obtain ⟨y, max⟩ := regular_maximum ℓ (fun y : Ω => P y.val) x ℓ.contMDiff.continuous
      (cp.comp continuous_subtype_val) compact up K hk
    have cmp (w : Ω) : F j w.val + K * (ℓ w - u j w.val) ≤
        F j y.val + K * (ℓ y - u j y.val) := by
      have hmax := max w
      unfold P at hmax
      linarith only [hmax]
    have bound : S j y.val ≤ R := spatial_contact Ω h (g j) A (u j) ℓ (F j)
      (δ j) K c b (2 * l) kh (kg j) (form j) (hd j) hk.le key sm y (pole y) (step y.val)
        (Eventually.of_forall cmp)
    have hp : 0 < 1 + S j y.val := add_pos_of_pos_of_nonneg one_pos (energy_nonneg _ _ _ _)
    have log := Real.log_le_log hp (add_le_add_right bound 1)
    refine (cmp z).trans ?_
    unfold F U
    linarith only [log, upper j y.val, mul_nonpos_of_nonneg_of_nonpos hk.le (neg y),
      mul_le_mul_of_nonneg_left (abs_le.mp (cap j y.val)).1 hk.le]
  obtain ⟨Z, hz, m, loc⟩ := lower x
  let a := ℓ x - 1
  have near : ∀ᶠ y in 𝓝 x, a < ℓ y :=
    ℓ.contMDiff.continuous.continuousAt.eventually (lt_mem_nhds (sub_lt_self _ one_pos))
  let W := U - 2 * m - K * (a - N)
  have pos : 0 < 2 * Real.exp W := by positivity
  refine ⟨Z ∩ {y | a < ℓ y}, inter_mem hz near, (2 * Real.exp W)⁻¹, inv_pos.mpr pos, ?_⟩
  intro j y hy v
  have log : Real.log (1 + S j y.val) ≤ W := by
    have bd := high j y
    unfold F at bd
    unfold W
    linarith only [bd, loc j y hy.1, mul_le_mul_of_nonneg_left
      (show a ≤ ℓ y from (show a < ℓ y from hy.2).le) hk.le,
      mul_le_mul_of_nonneg_left (abs_le.mp (cap j y.val)).2 hk.le]
  have hp : 0 < 1 + S j y.val := add_pos_of_pos_of_nonneg one_pos (energy_nonneg _ _ _ _)
  have less : S j y.val ≤ Real.exp W :=
    (le_add_of_nonneg_left zero_le_one).trans ((Real.log_le_iff_le_exp hp).mp log)
  have pull := SchwarzPotential.pullbackValue_le_energy (g j) h id y.val v
  simp only [SchwarzPotential.pullbackValue, mfderiv_id, id_eq] at pull
  rw [inv_mul_le_iff₀ pos]
  exact pull.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left less zero_le_two) (metric_inner_self_nonneg _ _ _))

end MMPCheck.Projective
end
