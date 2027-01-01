/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckParameters.Order
import RicciFlow.CheegerNaber2015.FourManifold.NeckParameters.Capture

/-! A single smooth marked neck from independently selected original dyadic charts. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone VolumeScales
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "X" Q => positiveRadius × RoundSphereQuotient.Q Q

private theorem finite_positive_lower {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (ht : ∀ i, 0 < t i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0:ℝ), ε ≤ δ ∧ ∀ i ∈ s, ε ≤ t i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨δ,hδ,le_rfl,by simp⟩
  | insert i S _ ih =>
    obtain ⟨ε,hε,hεδ,hS⟩ := ih
    refine ⟨min ε (t i),lt_min hε (ht i),(min_le_left ..).trans hεδ,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact min_le_right ..
    · exact (min_le_left ..).trans (hS j hj)

/-- Uniformly in the number of scales and all original choices from a finite model list,
the maps paste to one smooth partial diffeomorphism containing the full original distance
annulus. The actual equivariant Cartesian normalizations are retained in the conclusion. -/
theorem exists_neck_of_original_dyadic_shells (models : Finset (RoundSphereQuotient.{0, 0} V 3))
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 512) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M]
      [IsManifold (𝓡 4) ∞ M] (g : SmoothRiemannianMetric (𝓡 4) M) (p : M) (α N : ℕ)
      (Q : Fin (N + 1) → RoundSphereQuotient.{0, 0} V 3)
      (e : ∀ i, PartialDiffeomorph J (𝓡 4) (X (Q i)) M ∞),
      (∀ i, Q i ∈ models) →
      (∀ i, IsMarkedC1RoundShellApproximation (Q i) (scaleMetric ((dyadicRadius (α + i))⁻¹ ^ 2)
        (sq_pos_of_pos (inv_pos.mpr (dyadicRadius_pos _))) g) p (1/4) 3 ε (e i)) →
      ∃ H : ∀ j : Fin N, DyadicShellGauge (Q j.castSucc) (Q j.succ) (e j.castSucc) (e j.succ) δ,
      ∃ P : PartialDiffeomorph J (𝓡 4) (X (Q 0)) M ∞,
      let r := fun i : ℕ => dyadicRadius (α + i)
      let ρ := fun z : X (Q 0) => z.1.val
      let d := fun y : M => (riemannianEDistOf g y p).toReal
      let D := roundShellDilation (Q 0) (dyadicRadius α)⁻¹ (inv_pos.mpr (dyadicRadius_pos _))
      P.source = ρ ⁻¹' Ioo ((1/2 - 3*δ) * r N) ((2 + 3*δ) * r 0) ∧
      d ⁻¹' Ioo ((1/2) * r N) (2 * r 0) ⊆ P.target ∧
      P.target ⊆ d ⁻¹' Ioo ((1/2 - 6*δ) * r N) ((2 + 6*δ) * r 0) ∧
      ∀ i x, x ∈ dyadicNeckCore ρ α N (3*δ) i →
        P x = correctedDyadicShellMap (fun j => (H j).step) D
          (fun j => (H j).correction) e i x := by
  classical
  choose t ht _ hall using fun q : RoundSphereQuotient.{0,0} V 3 × RoundSphereQuotient.{0,0} V 3 =>
    exists_dyadic_shell_gauge_of_marked_charts q.1 q.2 hδ
  obtain ⟨ε,hε,hεδ,hεt⟩ := finite_positive_lower (models ×ˢ models) t ht hδ
  refine ⟨ε,hε,hεδ,?_⟩
  intro M top ch sm g p α N Q e hQ he
  let r (i : ℕ) := dyadicRadius (α+i)
  have hrs (j : Fin N) : r j.succ.val = r j.castSucc.val/2 := by
    change (1/2:ℝ)^(α+(j.val+1)) = (1/2:ℝ)^(α+j.val)/2
    rw [← Nat.add_assoc,pow_succ]; ring
  have ha (j : Fin N) : Nonempty (DyadicShellGauge (Q j.castSucc) (Q j.succ)
      (e j.castSucc) (e j.succ) δ) := by
    let q := (Q j.castSucc,Q j.succ)
    have hqt : ε ≤ t q := hεt q (Finset.mem_product.mpr ⟨hQ _,hQ _⟩)
    apply hall q M g p (r j.castSucc) (dyadicRadius_pos _) _ _ ((he j.castSucc).mono hqt)
    have hj := (he j.succ).mono hqt
    change IsMarkedC1RoundShellApproximation _ (scaleMetric ((r j.succ)⁻¹ ^ 2) _ g) _ _ _ _ _ at hj
    simpa only [hrs] using hj
  let H (j : Fin N) := Classical.choice (ha j)
  let D := roundShellDilation (Q 0) (dyadicRadius α)⁻¹ (inv_pos.mpr (dyadicRadius_pos _))
  let ρ (i : Fin (N+1)) (z : X (Q i)) := z.1.val
  let d (y : M) := (riemannianEDistOf g y p).toReal
  have hD (z : X (Q 0)) : ρ 0 (D z) = ρ 0 z / dyadicRadius α := by
    change (dyadicRadius α)⁻¹*z.1.val = _
    rw [div_eq_inv_mul]
  have hdist (i : Fin (N+1)) (x : M) :
      (riemannianEDistOf (scaleMetric ((r i)⁻¹^2) (sq_pos_of_pos
        (inv_pos.mpr (dyadicRadius_pos _))) g) x p).toReal = d x / r i := by
    rw [edistOf_scale,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_sq (inv_pos.mpr (dyadicRadius_pos _)).le,div_eq_inv_mul]
  have hfor (i : Fin (N+1)) (z : X (Q i)) (hz : ρ i z ∈ Icc (1/4) 3) :
      z ∈ (e i).source ∧ |d (e i z) / r i - ρ i z| ≤ δ := by
    refine ⟨(he i).source hz,?_⟩
    have hm := (he i).forward z hz
    rw [hdist i] at hm
    exact hm.le.trans hεδ
  have hback (i : Fin (N+1)) (x : M) (hx : d x / r i ∈ Icc (1/4) 3) :
      x ∈ (e i).target ∧ |ρ i ((e i).symm x) - d x / r i| ≤ δ := by
    obtain ⟨hx',hm⟩ := (he i).capture x ((hdist i x).symm ▸ hx.1) ((hdist i x).symm ▸ hx.2)
    rw [hdist i] at hm
    exact ⟨hx',hm.le.trans hεδ⟩
  obtain ⟨P,hs,hb,ht,hg⟩ := exists_marked_neck_of_dyadic_parameters
    («X» := fun i => X (Q i)) (α := α) (fun j => (H j).step) D (fun j => (H j).correction)
    e ρ d (ε := δ) (η := δ) (w := 3*δ) hδ.le hδ.le (by linarith) (by linarith) (by linarith)
    (continuous_subtype_val.comp continuous_fst) hD (fun j z => (H j).step_radius z)
    (fun j z => (H j).radial_displacement z) (fun j z hz => (H j).fixed z hz)
    hfor hback (fun j z hz => (H j).agree z hz)
  refine ⟨H,P,?_,?_,?_,hg⟩
  · simpa [r] using hs
  · simpa [r] using hb
  · convert ht using 1
    ring_nf
    rfl

end DifferentialGeometry.FourManifold
