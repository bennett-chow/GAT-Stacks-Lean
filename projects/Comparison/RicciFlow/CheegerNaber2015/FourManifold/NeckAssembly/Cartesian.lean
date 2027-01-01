/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckAssembly.MarkedChain
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.EuclideanCover

/-! Transfer of scale-invariant Cartesian metric control to the entire pasted neck. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone VolumeScales
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]

private theorem metric_germ_of_eq {f h : V → M} (g : SmoothRiemannianMetric (𝓡 4) M)
    {x : V} (he : f =ᶠ[𝓝 x] h) :
    pullbackMetricCoefficients g f =ᶠ[𝓝 x] pullbackMetricCoefficients g h := by
  filter_upwards [eventually_eventually_nhds.mpr he] with z hz
  have he' : @Eq (V →L[ℝ] V) (mfderiv (𝓡 4) (𝓡 4) f z) (mfderiv (𝓡 4) (𝓡 4) h z) :=
    Filter.EventuallyEq.mfderiv_eq hz
  ext a b
  change (g.inner (f z) : V →L[ℝ] V →L[ℝ] ℝ) (mfderiv (𝓡 4) (𝓡 4) f z a)
    (mfderiv (𝓡 4) (𝓡 4) f z b) = _
  rw [he']
  change (g.inner (f z) : V →L[ℝ] V →L[ℝ] ℝ) _ _ = (g.inner (h z) : V →L[ℝ] V →L[ℝ] ℝ) _ _
  rw [Filter.EventuallyEq.eq_of_nhds hz]
  rfl

/-- On the entire open neck the Cartesian C¹ bound is independent of the number of
dyadic scales. The weight is the actual Cartesian radius at the point of evaluation. -/
theorem cartesian_metric_bound_on_glued_neck (Q : RoundSphereQuotient V 3)
    (g : SmoothRiemannianMetric (𝓡 4) M) (α N : ℕ) {w τ : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1 / 4)
    (e : Fin (N + 1) → PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞)
    (P : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞)
    (hP : ∀ i z, z ∈ dyadicNeckCore (fun y : positiveRadius × Q.Q => y.1.val) α N w i →
      P z = e i z)
    (hC : ∀ i x, x ≠ 0 →
      roundShellCover Q x ∈ dyadicNeckCore (fun y : positiveRadius × Q.Q => y.1.val) α N w i →
      let G := pullbackMetricCoefficients g (e i ∘ roundShellCover Q)
      ‖G x - cartesianFlatMetric‖ ≤ τ ∧ dyadicRadius (α + i) * ‖fderiv ℝ G x‖ ≤ τ)
    (x : V) (hl : (1 / 2 - w) * dyadicRadius (α + N) < ‖x‖)
    (hr : ‖x‖ < (2 + w) * dyadicRadius α) :
    let G := pullbackMetricCoefficients g (P ∘ roundShellCover Q)
    ‖G x - cartesianFlatMetric‖ ≤ τ ∧ ‖x‖ * ‖fderiv ℝ G x‖ ≤ (2 + w) * τ := by
  let ρ (y : positiveRadius × Q.Q) := y.1.val
  let π := roundShellCover Q
  have hρ : Continuous ρ := continuous_subtype_val.comp continuous_fst
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (lt_of_le_of_lt
    (mul_nonneg (by linarith) (dyadicRadius_pos _).le) hl).ne'
  have hrad : ρ (π x) = ‖x‖ := roundShellCover_radius Q x hx
  have hmem : π x ∈ ρ ⁻¹' Ioo ((1/2-w)*dyadicRadius (α+N)) ((2+w)*dyadicRadius α) := by
    change _ < ρ (π x) ∧ ρ (π x) < _
    rw [hrad]; exact ⟨hl,hr⟩
  rw [← iUnion_dyadic_neck_cores ρ α N hw hw'] at hmem
  obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
  have hπ := ((roundShellCover_smooth Q).contMDiffAt
    (puncturedFourSpace.isOpen.mem_nhds hx)).continuousAt
  have he : P ∘ π =ᶠ[𝓝 x] e i ∘ π := by
    exact Filter.eventually_of_mem (hπ.preimage_mem_nhds ((isOpen_Ioo.preimage hρ).mem_nhds hi))
      fun z hz => hP i (π z) hz
  obtain ⟨h₁,h₂⟩ := hC i x hx hi
  have hE := metric_germ_of_eq g he
  dsimp only
  rw [hE.eq_of_nhds,hE.fderiv_eq]
  refine ⟨h₁,?_⟩
  have hupper : neckCoreUpper α N w i ≤ (2+w)*dyadicRadius (α+i) :=
    mul_le_mul_of_nonneg_right (by split_ifs <;> linarith) (dyadicRadius_pos _).le
  have hR : ‖x‖ ≤ (2+w)*dyadicRadius (α+i) := hrad ▸ hi.2.le.trans hupper
  calc
    _ ≤ ((2+w)*dyadicRadius (α+i)) * _ := mul_le_mul_of_nonneg_right hR (norm_nonneg _)
    _ = (2+w)*(dyadicRadius (α+i) * _) := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by linarith)

end DifferentialGeometry.FourManifold
