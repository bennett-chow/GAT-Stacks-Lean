/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Entropy.CompleteGeometricCutoffTwoBounds
import RicciFlow.Pseudolocality.Contradiction.SelectedCounterexample

/-! # Initial entropy bounds on the actual selected complete counterexample -/
set_option autoImplicit false
noncomputable section
open Filter Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology
namespace RicciFlow.Pseudolocality.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Entropy RicciFlow.Analysis.Sobolev RicciFlow.Analysis.Parabolic
open RicciFlow.Pseudolocality.Contradiction RicciFlow.Analysis.Cutoff
universe u

/-- Every cutoff and geometric input to the two entropy bounds is produced by
one actual selected complete counterexample at the prescribed original scales.
Only the supplied kernel, its Harnack sign, and its actual negative ball gap
remain analytic inputs. -/
theorem selected_complete_initial_entropy_two_bounds
    {n : ℕ} (hn : 1 ≤ n) {a Γ : ℝ} (ha : 0 < a) (hΓ : 1 ≤ Γ)
    (hD : Analysis.CutoffProfile.derivBound ^ 2 ≤ Γ) (i : ℕ)
    (c : CompleteCounterexample.{u} (n + 1) a (deficit i) (spatialScale (n + 1) Γ i))
    (s : SelectedCounterexample c
      (internalCoefficient (n + 1) a) (selectionRadius (n + 1) Γ i))
    {r β : ℝ} (hr : r ∈ Ioo 0 s.time)
    (hwindow : r ∈ Icc (s.time - internalCoefficient (n + 1) a / (2 * s.Q)) s.time)
    (K : KernelFunction c.M) (hK : IsConservativeAdjointKernel c.g 0 s.time K)
    (hv0 : ∀ t ∈ Ico 0 s.time, ∀ x,
      slicePerelmanV (c.g t) (fun y => K s.point s.time y t) (s.time - t) x ≤ 0)
    (hgap : (∫ x in riemannianBallOf (c.g r) s.point (Real.sqrt (s.time - r)),
      slicePerelmanV (c.g r) (fun y => K s.point s.time y r) (s.time - r) x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
          (M := c.M) (c.g r)) ≤ -β)
    (hbeta : 0 ≤ β) :
    let b := 10 * selectionRadius (n + 1) Γ i * spatialScale (n + 1) Γ i
    let C := 40 / b ^ 2
    let ψ := fun x => Real.sqrt (K s.point s.time x 0) * Real.sqrt
      (quinticProfile ((riemannianEDistOf (c.g 0) c.basepoint x).toReal / b))
    let μ := riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))))
      (M := c.M) (c.g 0)
    (∀ x : c.M, LocallyLipschitzOn (extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) x).target
      (ψ ∘ (extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) x).symm)) ∧
    HasCompactSupport ψ ∧ tsupport ψ ⊆ riemannianBallOf (c.g 0) c.basepoint 1 ∧
    Real.exp (-C * s.time) ≤ (∫ x, ψ x ^ 2 ∂μ) ∧ (∫ x, ψ x ^ 2 ∂μ) ≤ 1 ∧
    Real.log (1 - deficit i) - s.time ≤ localW (c.g 0) ψ s.time ∧
    localW (c.g 0) ψ s.time ≤ 1 + C * s.time - (1 + β) * Real.exp (-(C * s.time)) := by
  have hn2 : 2 ≤ n + 1 := by omega
  obtain ⟨hα, _hαa, hα1, _hαsmall⟩ := internalCoefficient_bounds hn2 ha
  obtain ⟨hδ, hδ1, he, _he1, hA⟩ := schedule_bounds hn2 hΓ i
  have htime : s.time ≤ c.duration ^ 2 :=
    s.time_mem.2.trans (pow_le_pow_left₀ s.duration_pos.le s.duration_le 2)
  have hg := c.flow.mono (Icc_subset_Icc le_rfl htime)
  have hQ : 0 < s.Q := (by positivity : 0 < 1 / spatialScale (n + 1) Γ i ^ 2).trans s.Q_lower
  have hsmall : 2 * (10 * selectionRadius (n + 1) Γ i * spatialScale (n + 1) Γ i) < 1 := by
    obtain ⟨_hw, hww, hmargin⟩ := schedule_cutoff_width hn2 hΓ i
    nlinarith
  have hlocal : ∀ t ∈ Ioo 0 s.time, ∀ x : c.M,
      riemannianEDistOf (c.g t) c.basepoint x ≤ ENNReal.ofReal (spatialScale (n + 1) Γ i) →
      curvatureNorm (c.g t) x ≤ internalCoefficient (n + 1) a / t +
        2 * (spatialScale (n + 1) Γ i ^ 2)⁻¹ := by
    intro t ht x hx
    have hb := s.core_bound t ⟨ht.1, ht.2.le.trans s.time_mem.2⟩ x hx
    have hnum : 3 / (2 * spatialScale (n + 1) Γ i ^ 2) ≤
        2 * (spatialScale (n + 1) Γ i ^ 2)⁻¹ := by
      rw [div_eq_mul_inv, mul_inv_rev]
      have hi : 0 ≤ (spatialScale (n + 1) Γ i ^ 2)⁻¹ := by positivity
      norm_num
      linarith
    exact hb.trans (add_le_add le_rfl hnum)
  obtain ⟨B, hB, hRm⟩ := c.curvature_bound
  have hcomplete := fun t (ht : t ∈ Icc 0 s.time) => c.complete t ⟨ht.1, ht.2.trans htime⟩
  have hh := complete_geometric_cutoff_initial_entropy_two_bounds hg hcomplete hB
    (fun t ht x => hRm t ⟨ht.1, ht.2.trans htime⟩ x) s.time_mem.1 hr hwindow
    hQ hα hα1 s.large hΓ hD (by simpa only [finrank_euclideanSpace_fin] using hA)
    he s.time_le_scale_sq hsmall c.basepoint s.point s.distance_bound.le s.radial_control
    hlocal K hK hv0 hgap hn hδ.le hδ1 c.initial hbeta
  simpa only [Real.sqrt_zero, mul_zero, add_zero] using hh

end RicciFlow.Pseudolocality.Entropy
