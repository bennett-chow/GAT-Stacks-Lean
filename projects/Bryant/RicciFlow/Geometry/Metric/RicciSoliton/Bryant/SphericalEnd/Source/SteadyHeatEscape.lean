/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.HeightHeatBarrier
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.HeightHeatEvolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.SteadyDistanceSupport

/-! # Exponential potential estimate for the actual steady-source heat rows

For the outward convention the drift generator sends the potential to the
Hamilton energy. Compact test minorants of `exp(-f/2)` consequently obey
a bound with rate one quarter of that energy. The potential need not have
compact sublevels or a priori belong to the heat semigroup domain.
-/
noncomputable section
open Set Metric Filter MeasureTheory Manifold Bundle Bamler
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M]
  (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)

omit [SigmaCompactSpace M] in
/-- The positive drift of the outward potential is the Hamilton energy,
with the original unnormalized steady metric. -/
theorem weightedLaplacian_outward_eq_energy (hsol : gradientRicciSoliton g (-f) 0) (x : M) :
    weightedLaplacian g (-f) f x = hamiltonEnergy g f x := by
  have htrace := gradientRicciSoliton_trace hsol x
  have hneg := laplacian_const_smul (I := I₄) (LeviCivita g) g (-1)
    (fun y => f.contMDiff.mdifferentiable (by simp) y) ((gradG g f).mdifferentiable x)
  have he : (-1 : ℝ) • (f : M → ℝ) = ⇑(-f) := by funext y; simp
  rw [he, laplacian_levi_eq g (-f).contMDiff x] at hneg
  change ΔG g (-f) x = -1 * laplacian (LeviCivita g) g f x at hneg
  simp only [mul_zero,zero_div] at htrace
  rw [← steadyHeatOperator_eq_weighted]
  change _ + _ = metricScalarAt g x + g.inner x (gradFun g f x) (gradFun g f x)
  congr 1
  linarith

variable {J : Set ℝ} {F : MetricFlow J} {e : SliceCoordinates M F} {d : J → M → M → ℝ≥0∞}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A proper continuous exhaustion with spatial upper supports whose
positive drift Laplacians grow at most linearly in the exhaustion itself. -/
theorem exists_steady_heat_exhaustion [ConnectedSpace M]
    (hg : RiemannianMetricComplete g) (hsol : gradientRicciSoliton g (-f) 0)
    {B : ℝ} (hB : 0 ≤ B) (hE : ∀ x, hamiltonEnergy g f x = B ^ 2)
    (hR : ∀ x, 0 ≤ metricScalarAt g x) :
    ∃ χ : M → ℝ, Continuous χ ∧ (∀ y, 1 ≤ χ y) ∧
      (∀ k : ℝ, IsCompact {y | χ y ≤ k}) ∧ ∀ x, ∃ β : C^∞⟮I₄, M; ℝ⟯,
      β x = χ x ∧ (∀ᶠ y in 𝓝 x, χ y ≤ β y) ∧
        weightedLaplacian g (-f) β x ≤ (8+B) * χ x := by
  let _ : IsManifold I₄ 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let _ : RiemannianBundle (fun x : M => TangentSpace I₄ x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (Euc 4) (fun x : M => TangentSpace I₄ x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I₄ M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := hg.complete
  let _ : MetricSpace M := HopfRinow.riemMetricSpace (I := I₄) (M := M)
  let _ : ProperSpace M := HopfRinow.properSpace_riemMetric_of_complete_metric g hg
  have hnorm : IsMetricNorm g := fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  let o : M := Classical.choice (inferInstance : Nonempty M)
  let r := fun y => (riemannianEDist I₄ o y).toReal
  have hr (y : M) : r y = dist o y := (HopfRinow.riemMetric_dist_eq o y).symm
  have hrc : Continuous r := (funext hr) ▸ (continuous_const.dist continuous_id)
  let χ := fun y => 1 + (max (r y-1) 0)^2
  refine ⟨χ,by dsimp only [χ]; fun_prop,fun y => le_add_of_nonneg_right (sq_nonneg _),?_,?_⟩
  · intro k
    simpa only [χ,hr] using isCompact_flat_distance_sublevel o 1 k
  intro x
  exact exists_flat_distance_support g f hrc (R := 1) le_rfl hB x (by
    intro h
    have hox : o ≠ x := by
      intro hox
      have hz : r x = 0 := by rw [hr,hox,dist_self]
      linarith
    have hfin := riemannianEDistOf_ne_top g o x
    rw [riemannianEDistOf_eq_riemannianEDist g hnorm] at hfin
    obtain ⟨ρ,hρ,hx,hup,hgr,_,hL⟩ :=
      exists_steady_distance_upper_support g hnorm f hsol hB hE hR hox hfin
    exact ⟨⟨ρ,hρ⟩,hx,hup,hgr,(steadyHeatOperator_eq_weighted g f ⟨ρ,hρ⟩ x) ▸ hL⟩)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The geometric kernel itself, on any closed physical time slab including
its initial and terminal slices. The energy and scalar hypotheses do not
involve a curvature sign on Ricci or sectional curvature. -/
theorem steady_kernelEvolution_le_exp_neg_half [ConnectedSpace M]
    (hg : RiemannianMetricComplete g) (hsol : gradientRicciSoliton g (-f) 0)
    {B : ℝ} (hB : 0 ≤ B) (hE : ∀ x, hamiltonEnergy g f x = B ^ 2)
    (hR : ∀ x, 0 ≤ metricScalarAt g x)
    (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
    (a b : J) (hab : a < b) (hJ : Icc (a : ℝ) b ⊆ J)
    {φ : M → ℝ} (hφ : ContMDiff I₄ 𝓘(ℝ) ∞ φ) (hs : HasCompactSupport φ)
    (hn : ∀ x, 0 ≤ φ x) (hφH : ∀ x, φ x ≤ Real.exp (-(1 / 2 : ℝ) * f x)) :
    ∀ t ∈ Icc (a : ℝ) b, ∀ x, kernelEvolutionIn e a φ t x ≤
      Real.exp (-(B ^ 2 / 4) * (t - a)) * Real.exp (-(1 / 2 : ℝ) * f x) := by
  obtain ⟨χ,hχ,hχpos,hpr,habove⟩ :=
    exists_steady_heat_exhaustion g f hg hsol hB hE hR
  let H : C^∞⟮I₄, M; ℝ⟯ := ⟨fun y => Real.exp (-(1 / 2 : ℝ) * f y),
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul f.contMDiff)⟩
  apply kernelEvolutionIn_le_exponential_of_contact he a b hab hJ H χ H.contMDiff.continuous
    (fun _ => (Real.exp_pos _).le) hχ hχpos hpr
    (B ^ 2 / 4) (8+B) (by linarith) _ hφ hφ.continuous hs hn hφH
  intro u hu x k c hk hc hm
  obtain ⟨β,heq,hup,hβ⟩ := habove x
  have hgrad : normGradSqFun g f x ≤ B ^ 2 := by
    have h := hE x
    change metricScalarAt g x + normGradSqFun g f x = B ^ 2 at h
    linarith [hR x]
  have hφL := weightedLaplacian_exp_neg_half g f
    ((weightedLaplacian_outward_eq_energy g f hsol x).trans (hE x)) hgrad
  have htest := weighted_contact_sub g f (u := ⟨u,hu⟩) (v := k • H) hc.le heq hup hm
  rw [weightedLaplacian_const_smul] at htest
  have hLu := steadyHeatOperator_eq_weighted g f ⟨u,hu⟩ x
  change laplacian (LeviCivita g) g u x + g.inner x (gradFun g f x) (gradientFun g u x) = _ at hLu
  rw [hLu]
  change weightedLaplacian g (-f) H x ≤ -(B ^ 2 / 4) * H x at hφL
  have h1 := mul_le_mul_of_nonneg_left hφL hk.le
  have h2 := mul_le_mul_of_nonneg_left hβ hc.le
  change _ ≤ c * (8+B) * χ x
  change c * _ ≤ c * ((8+B) * χ x) at h2
  linarith only [h1,h2,htest]

end BryantBlueprint.SphericalEnd
