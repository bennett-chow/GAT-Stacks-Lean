/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.MeasureDescent
import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.RescaledMoment

/-! Intrinsic area and ambient first curvature moment of an actual quotient boundary. -/
noncomputable section
open Set Manifold MeasureTheory Metric TopologicalSpace
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone HarmonicRadius Integral.Measure
local notation "V₄" => Coordinates 4
local notation "S₃" => sphere (0 : V₄) 1
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ V₄ = 3+1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Measure the actual angular quotient using the metric induced by its inclusion in
the original manifold. Both the hypersurface area and its ambient |Rm| moment enter. -/
def HasMeasuredQuotientSlice (Q : RoundSphereQuotient V₄ 3) (g : SmoothRiemannianMetric (𝓡 4) M)
    (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) (r : positiveRadius)
    (D : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace Q.Q := borel Q.Q
  letI : BorelSpace Q.Q := ⟨rfl⟩
  let j (z : Q.Q) := e (r,z)
  ∃ h : SmoothRiemannianMetric (𝓡 3) Q.Q,
    (∀ z v w, h.inner z v w = g.inner (j z) (mfderiv (𝓡 3) (𝓡 4) j z v)
      (mfderiv (𝓡 3) (𝓡 4) j z w)) ∧
    (∫⁻ z, 1 + ENNReal.ofReal (riemannCurvatureNorm g (j z)) ∂borelMetricVolume h) ≤ D

/-- Descending a controlled lift gives one uniform bound on the original angular
quotient; the fiber order is retained in the exact covering formula. -/
theorem measuredQuotientSlice_of_two_ball_bound [ConnectedSpace M] {Q : RoundSphereQuotient V₄ 3}
    {g : SmoothRiemannianMetric (𝓡 4) M} {p : M} {ε : ℝ}
    {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}
    (H : IsMarkedC1RoundShellApproximation Q g p (1 / 2) 2 ε e) (hε : ε ≤ 1 / 64)
    {r : positiveRadius} (hr : r.val ∈ Ico (23 / 16 : ℝ) (25 / 16)) {C K : ℝ≥0∞}
    (hS : HasControlledBoundarySlice Q g e r C)
    (hB : (∫⁻ y in riemannianBallOf g p 2, ENNReal.ofReal (riemannCurvatureNorm g y)
      ∂riemannianVolumeMeasure (𝓡 4) M g) ≤ K) :
    HasMeasuredQuotientSlice Q g e r (C * (1 + K)) := by
  let : MeasurableSpace Q.Q := borel Q.Q
  let : BorelSpace Q.Q := ⟨rfl⟩
  let := Q.proj_surjective.compactSpace Q.proj_smooth.continuous
  let φ := e ∘ roundShellCover Q
  let U := openCartesianAnnulus (1/2) 2
  let T := coordinateCollar 4 (23/16) (25/16)
  have hTU (z : V₄) (hz : z ∈ T) : z ∈ U := by
    change 23/16 ≤ ‖z‖ ∧ ‖z‖ ≤ 25/16 at hz
    exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hT (z : S₃) : r.val • z.val ∈ T := by
    change 23/16 ≤ ‖r.val • z.val‖ ∧ ‖r.val • z.val‖ ≤ 25/16
    have hρ : 0 < r.val := r.property
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hρ,norm_eq_of_mem_sphere,mul_one]
      using And.intro hr.1 hr.2.le
  have hc (z : Q.Q) : (r,z) ∈ e.source := H.source
    ⟨by linarith [hr.1],by linarith [hr.2]⟩
  obtain ⟨G,V,hV,hG,_,harea⟩ := hS
  have hφ := (H.collar_data (by norm_num)).1
  obtain ⟨h,hh,hpull⟩ := exists_angular_metric_of_cartesian_collar r hc G
    (fun u => hφ.contMDiffAt (U.isOpen.mem_nhds (hTU _ (hT u))))
    (fun u => hG _ (hV (hT u)))
  let F (z : Q.Q) := 1 + ENNReal.ofReal (riemannCurvatureNorm g (e (r,z)))
  have hj := (angular_slice_immersion r hc).1
  have hF : Measurable F := measurable_const.add
    (ENNReal.continuous_ofReal.comp ((continuous_riemannCurvatureNorm g).comp
      hj.continuous)).measurable
  have hcov := lintegral_finite_metric_cover _ h (round_quotient_local_diffeomorph Q) hpull
    (Nat.card Q.Γ) (round_quotient_fiber_encard Q) F hF
  have hsubset : φ '' T ⊆ riemannianBallOf g p 2 := by
    let := Manifold.metrizableSpace (𝓡 4) M
    let := g.toPseudoMetricSpace
    rintro _ ⟨z,hz,rfl⟩
    have ht := hTU z hz
    have hn : z ≠ 0 := norm_pos_iff.mp (by linarith [ht.1] : 0 < ‖z‖)
    have hc' : roundShellCover Q z ∈ roundShell Q (1/2) 2 := by
      change 1/2 ≤ (roundShellCover Q z).1.val ∧ (roundShellCover Q z).1.val ≤ 2
      rw [roundShellCover_radius Q z hn]
      exact ⟨ht.1.le,ht.2.le⟩
    have hd := (abs_lt.mp (H.forward _ hc')).2
    rw [roundShellCover_radius Q z hn] at hd
    rw [riemannianBallOf_eq_toPseudoMetricSpace_ball]
    change dist (φ z) p < 2
    change dist (φ z) p - ‖z‖ < ε at hd
    change 23/16 ≤ ‖z‖ ∧ ‖z‖ ≤ 25/16 at hz
    linarith [hz.2]
  have hhB := (lintegral_mono_set (f := fun y => ENNReal.ofReal (riemannCurvatureNorm g y))
    hsubset).trans hB
  refine ⟨h,hh,?_⟩
  change (∫⁻ z, F z ∂borelMetricVolume h) ≤ _
  calc
    _ ≤ (Nat.card Q.Γ : ℝ≥0∞) * ∫⁻ z, F z ∂borelMetricVolume h := by
      have hc₀ : 0 < Nat.card Q.Γ := Nat.card_pos
      exact le_mul_of_one_le_left' (by exact_mod_cast hc₀)
    _ = _ := hcov.symm
    _ ≤ C*(1+∫⁻ y in φ '' T, ENNReal.ofReal (riemannCurvatureNorm g y)
        ∂riemannianVolumeMeasure (𝓡 4) M g) := by
      simpa only [φ,T,Function.comp_apply,roundShellCover_smul_of_direction,F] using harea
    _ ≤ _ := mul_le_mul' le_rfl (add_le_add le_rfl hhB)

end DifferentialGeometry.FourManifold
