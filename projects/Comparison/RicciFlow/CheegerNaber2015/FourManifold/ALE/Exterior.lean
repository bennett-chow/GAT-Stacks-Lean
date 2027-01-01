/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ALE.EndMetric
import Mathlib.Analysis.Normed.Group.Bounded

/-! A global smooth end with vanishing scale-weighted Cartesian first jet. -/
noncomputable section
open Manifold Metric Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Curvature Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "AVR" => PDE.RicciFlow.Perelman.KappaSolutions.asymptoticVolumeRatio
variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- On the entire complement of a compact subset there is one smooth quotient chart in
which the lifted metric tends to the Euclidean metric and its first derivative is o(1/r).
The group order is fixed by the original asymptotic volume ratio. -/
theorem exists_asymptotically_euclidean_exterior (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) (p : M) (hflat : ∀ x, metricRicciAt g x = 0)
    (hV : 0 < AVR g p) : ∃ Q : RoundSphereQuotient.{0, 0} V 3,
      (AVR g p).toReal = (Nat.card Q.Γ : ℝ)⁻¹ ∧ ∃ R > (0 : ℝ),
      ∃ P : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞,
        P.source = {z | R < z.1.val} ∧ IsCompact P.targetᶜ ∧
        let G := pullbackMetricCoefficients g (P ∘ roundShellCover Q)
        Tendsto (fun x => ‖G x - cartesianFlatMetric‖ + ‖x‖ * ‖fderiv ℝ G x‖)
          (cocompact V) (𝓝 0) := by
  obtain ⟨Q,hQ,⟨A⟩⟩ := exists_vanishing_outward_charts g hg p hflat hV
  obtain ⟨P,hsrc,hcompact,_,hP⟩ := exists_original_exterior_of_outward_gauges g hg p Q
    A.s A.pos A.double A.e A.δ (fun i => (A.small i).2) A.marked A.gauge
  refine ⟨Q,hQ,11/16*A.s 0,mul_pos (by norm_num) (A.pos _),P,hsrc,hcompact,?_⟩
  let G := pullbackMetricCoefficients g (P ∘ roundShellCover Q)
  obtain ⟨C,hC,H⟩ := A.exists_metric_bounds P hP
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : 0 < 3*C := by linarith
  obtain ⟨k,hk⟩ := eventually_atTop.mp (A.vanishing.eventually_lt_const (div_pos hε hc))
  filter_upwards [(tendsto_norm_cocompact_atTop (E := V)).eventually_ge_atTop (A.s k)] with x hx
  obtain ⟨i,h₁,h₂⟩ := exists_outward_buffered_core (s := fun i => A.s (k+i))
    (fun _ => A.pos _) (fun i => by simpa only [← Nat.add_assoc] using A.double (k+i))
    (by simpa only [Nat.add_zero] using hx)
  let j := k+i
  have hr : 0 < A.s j := A.pos _
  have h₃ := (le_div_iff₀ hr).mp h₁
  have h₄ := (div_le_iff₀ hr).mp h₂
  obtain ⟨hv,hd⟩ := H j x ⟨by linarith,by linarith⟩
  have he := (lt_div_iff₀ hc).mp (hk j (Nat.le_add_right ..))
  have hw := mul_le_mul_of_nonneg_right (show ‖x‖ ≤ 2*A.s j by linarith)
    (norm_nonneg (fderiv ℝ G x))
  change ‖G x - cartesianFlatMetric‖ ≤ C*A.δ j at hv
  change A.s j * ‖fderiv ℝ G x‖ ≤ C*A.δ j at hd
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg
    (norm_nonneg _) (norm_nonneg _)))]
  change ‖G x - cartesianFlatMetric‖ + ‖x‖*‖fderiv ℝ G x‖ < ε
  linarith only [hv,hd,hw,he]

end DifferentialGeometry.FourManifold
