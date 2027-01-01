import RicciFlow.CheegerNaber2015.FourManifold.FlatAnnulus.EuclideanBalls
import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanVolume.Area

/-! Euclidean measure pushed down to a finite free orthogonal quotient. -/
noncomputable section
open Set Metric MeasureTheory Function
open scoped ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian.VolumeComparison
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (Γ : Subgroup (Euc n ≃ₗᵢ[ℝ] Euc n)) [Fintype Γ]
local instance : MeasurableSpace (euclideanOrbitSpace Γ) := borel _
local instance : BorelSpace (euclideanOrbitSpace Γ) := ⟨rfl⟩

theorem measurable_orbitProjection : Measurable (orbitProjection Γ) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa only [NNReal.coe_one,one_mul] using dist_orbitProjection_le Γ x y).continuous.measurable

theorem volume_euclidean_ball [NeZero (Module.finrank ℝ (Euc n))] (x : Euc n) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n) := by
  have hn : 0 < n := by simpa using Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ (Euc n)))
  rw [Measure.addHaar_ball_of_pos volume x hr,euclidean_volume_unit_ball_eq_ofReal_model n hn,
    finrank_euclideanSpace_fin,← ENNReal.ofReal_mul (pow_nonneg hr.le _),mul_comm]

theorem orbit_preimage_ball_origin (r : ℝ) :
    orbitProjection Γ ⁻¹' ball (orbitProjection Γ 0) r = ball 0 r := by
  ext x
  simp only [mem_preimage,mem_ball,dist_to_orbit_origin,dist_zero_right]

theorem orbit_preimage_ball (x : Euc n) (s : ℝ) :
    orbitProjection Γ ⁻¹' ball (orbitProjection Γ x) s = ⋃ A : Γ, ball (A.val x) s := by
  ext y
  change dist (orbitProjection Γ y) (orbitProjection Γ x) < s ↔ _
  constructor
  · intro h
    obtain ⟨A,hA⟩ := exists_dist_orbitProjection_eq Γ y x
    exact mem_iUnion.mpr ⟨A,mem_ball.mpr (hA ▸ h)⟩
  · intro h
    obtain ⟨A,hA⟩ := mem_iUnion.mp h
    rw [← orbitProjection_map Γ A x]
    exact (dist_orbitProjection_le Γ y (A.val x)).trans_lt hA

theorem orbit_preimage_ball_volume [NeZero (Module.finrank ℝ (Euc n))]
    (hf : ∀ A : Γ, A ≠ 1 → ∀ x : Euc n, A.val x = x → x = 0)
    (x : Euc n) {s : ℝ} (hs : 0 < s) (hx : 2 * s * (Fintype.card Γ : ℝ) ≤ ‖x‖) :
    volume (orbitProjection Γ ⁻¹' ball (orbitProjection Γ x) s) =
      (Fintype.card Γ : ℝ≥0∞) * ENNReal.ofReal (euclideanUnitBallVolume n * s ^ n) := by
  classical
  have hsep (A B : Γ) (hAB : A ≠ B) : 2 * s ≤ dist (A.val x) (B.val x) := by
    have hne : A⁻¹ * B ≠ 1 := fun h => hAB (inv_mul_eq_one.mp h)
    have hh := norm_le_group_order_mul_displacement Γ hf (A⁻¹ * B) hne x
    have he : dist x ((A⁻¹ * B).val x) = dist (A.val x) (B.val x) := by
      change dist x (A.val.symm (B.val x)) = _
      rw [← A.val.dist_map x (A.val.symm (B.val x)),A.val.apply_symm_apply]
    rw [he] at hh
    have hN : 0 < (Fintype.card Γ : ℝ) := by exact_mod_cast Fintype.card_pos
    apply (mul_le_mul_iff_left₀ hN).mp
    linarith [hx.trans hh]
  have hd : Pairwise (Disjoint on fun A : Γ => ball (A.val x) s) :=
    fun A B h => ball_disjoint_ball (by linarith [hsep A B h])
  rw [orbit_preimage_ball,measure_iUnion hd (fun _ => measurableSet_ball),tsum_fintype]
  simp only [volume_euclidean_ball _ hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end DifferentialGeometry.FourManifold
