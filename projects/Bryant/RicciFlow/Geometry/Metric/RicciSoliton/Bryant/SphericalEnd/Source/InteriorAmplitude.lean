/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorNonnegativePotential
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorLineLipschitz
import RicciFlow.Analysis.Euclidean.CoordinateHeatAmplitude

/-! # A globally Lipschitz representative of the true square-root heat density -/
noncomputable section
open Set Filter Function MeasureTheory Topology Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Geometry.Operator RicciFlow.Analysis.Euclidean
open RicciFlow.Analysis.Entropy DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ENNReal NNReal Manifold Topology ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
  (A : E.ZoomAtlas p)
local notation "P" => ofConjugateHeatFlowSupport ν

/-- The integer caps of the excess are precisely the corresponding normalized
capped physical potentials, translated by the Hamilton constant. -/
theorem ZoomAtlas.cap_potentialExcess {s : (P).times} (j : (P).flow.Slice s → Euc 4) (m : ℕ)
    (x : Euc 4) : potentialCap m (A.potentialExcess j x) =
      A.cappedPotential j (E.entropy + m) x - E.entropy := by
  classical
  by_cases hx : x ∈ j '' A.interiorChartDomain s
  · simp only [potentialExcess,cappedPotential,SphericalEnd.regularCappedHeight,ite_eq_left hx,
      potentialCap,← min_sub_sub_right,add_sub_cancel_left]
  · simp [potentialExcess,cappedPotential,SphericalEnd.regularCappedHeight,hx,potentialCap]

/-- The physical probability density's square root admits a genuine nonnegative
globally Lipschitz representative. The value on the open regular part is specified
pointwise; the zero extension on its complement holds almost everywhere for Lebesgue measure. -/
theorem ZoomAtlas.ae_exists_lipschitz_amplitude (hH : (P).flow.IsHConcentrated (bamlerHn 4)) :
    ∀ᵐ s : ℝ, ∀ (hs : s < 0) (j : (P).flow.Slice ⟨s,hs.le⟩ → Euc 4), Isometry j →
    let U := j '' A.interiorChartDomain ⟨s,hs.le⟩
    ∃ (K : ℝ≥0) (h : Euc 4 → ℝ), LipschitzWith K h ∧ (∀ x, 0 ≤ h x) ∧
      EqOn h (fun x => (4*Real.pi*(-s))⁻¹ * Real.exp (-(embeddedPotential j x / 2))) U ∧
      ∀ᵐ x : Euc 4, x ∉ U → h x = 0 := by
  classical
  filter_upwards [A.ae_cappedPotential_orthonormal_lines hH,A.ae_euclidean_law hH] with s hc hu
  intro hs j hj
  let U := j '' A.interiorChartDomain ⟨s,hs.le⟩
  let v := A.potentialExcess j
  let L : ℝ≥0 := ⟨(Real.sqrt (-s))⁻¹, by positivity⟩
  have hline (i : Fin 4) (m : ℕ) (hm : 0 < m) :
      ∀ᵐ p : (Euc 3 × ℝ) × ℝ ∂(volume.prod volume).prod volume,
        dist (potentialCap m (v (atCoordinate i p.1.1 p.1.2)))
          (potentialCap m (v (atCoordinate i p.1.1 p.2))) ≤ m * (L * dist p.1.2 p.2) := by
    have hrow := hc hs j hj (coordinateFrame i) (E.entropy + m)
    filter_upwards [hrow] with p hp
    change |A.cappedPotential j (E.entropy + m) (atCoordinate i p.1.1 p.2) -
      A.cappedPotential j (E.entropy + m) (atCoordinate i p.1.1 p.1.2)| ≤ _ at hp
    rw [add_sub_cancel_left, Real.sqrt_div (Nat.cast_nonneg m)] at hp
    have hm' : Real.sqrt (m : ℝ) ≤ m := Real.sqrt_le_self_iff.mpr (.inr (by exact_mod_cast hm))
    simp only [v,A.cap_potentialExcess,Real.dist_eq,sub_sub_sub_cancel_right]
    rw [abs_sub_comm,abs_sub_comm p.1.2 p.2]
    apply hp.trans
    change Real.sqrt (m : ℝ) / Real.sqrt (-s) * _ ≤ _ * ((Real.sqrt (-s))⁻¹ * _)
    rw [div_eq_mul_inv,← mul_assoc]
    gcongr
  obtain ⟨g,hg,he⟩ := exists_lipschitz_heatAmplitude_of_coordinate_caps v
    (A.potentialExcess_nonneg hs j hj) hline
  let c := (4*Real.pi*(-s))⁻¹ * Real.exp (-(E.entropy/2))
  have ht : 0 < -s := neg_pos.mpr hs
  have hcp : 0 < c := mul_pos (inv_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) ht))
    (Real.exp_pos _)
  let h := fun x => c * g x
  have hh : LipschitzWith _ h := (lipschitzWith_smul c).comp hg
  refine ⟨_,h,hh,?_,?_,?_⟩
  · have hge : ∀ᵐ x, 0 ≤ h x := he.mono fun x hx => by
      dsimp [h]
      rw [hx]
      apply mul_nonneg hcp.le
      change 0 ≤ heatAmplitude (v x)
      cases v x with
      | none => exact le_rfl
      | some t => exact (Real.exp_pos _).le
    have hcl : IsClosed {x : Euc 4 | 0 ≤ h x} := isClosed_le continuous_const hh.continuous
    exact fun x => hcl.closure_subset_iff.mpr Subset.rfl (volume.dense_of_ae hge x)
  · have hU : IsOpen U := (hu hs.le hs j hj).1
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ hU hh.continuous.continuousOn
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.rexp
      have hcont : ContinuousOn (embeddedPotential j) U := fun x hx =>
        (A.embeddedPotential_smoothAt hs j hj x hx).continuousAt.continuousWithinAt
      exact (hcont.div_const 2).neg
    · filter_upwards [ae_restrict_of_ae he,ae_restrict_mem hU.measurableSet] with x hx hxU
      change c * g x = _
      rw [hx]
      have hvx : v x = some (embeddedPotential j x - E.entropy) := ite_eq_left hxU
      simp only [Function.comp_apply,hvx,heatAmplitude,c,mul_assoc,← Real.exp_add]
      congr 2
      ring
  · filter_upwards [he] with x hx hxU
    change c * g x = _
    rw [hx]
    have hvx : v x = none := ite_eq_right hxU
    simp only [Function.comp_apply,hvx,heatAmplitude,mul_zero]

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
