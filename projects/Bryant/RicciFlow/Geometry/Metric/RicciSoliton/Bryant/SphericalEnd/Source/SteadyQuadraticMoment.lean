/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScalarDichotomy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.HeatHeightMean

/-! # The physical second moment of the smooth steady potential -/
noncomputable section
open Set Filter MeasureTheory Function Manifold Bamler Topology
open scoped ENNReal Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open BryantBlueprint BryantBlueprint.SphericalEnd
namespace BryantBlueprint
universe u v
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Euc 4) X] [IsManifold I₄ ∞ X]
  [T3Space X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {g : SmoothRiemannianMetric I₄ X} {f : C^∞⟮I₄, X; ℝ⟯}
  {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates X G} {d : Iio (0 : ℝ) → X → X → ℝ≥0∞}

/-- Every original steady heat row has a finite squared potential moment.
The arbitrary real center F retains the exact Hamilton drift. -/
theorem SmoothCylindricalModel.integrable_sq_potential_and_integral_le
    (H : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
    {E : ℝ} (hE : ∀ x, hamiltonEnergy g f x = E)
    (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (q : X) (F : ℝ) :
    let τ := (t : ℝ) - s
    let μ := (backwardProbabilityIn e t q s : Measure X)
    Integrable (fun y => (f y-F)^2) μ ∧
      (∫ y, (f y-F)^2 ∂μ) ≤ (f q-F+E*τ)^2 + 2*E*τ := by
  let : ConnectedSpace X := H.connected
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Euc 4) X
  let b : Iio (0 : ℝ) := ⟨s,(mem_Iio.mp s.property).trans (mem_Iio.mp t.property)⟩
  have hE0 : 0 ≤ E := by
    rw [← hE q]
    exact add_nonneg (H.scalar_nonneg q) (metric_inner_self_nonneg g q _)
  let V (r : ℝ) := squareHeightBarrier f F E (r-b)
  let dV := fun (r : ℝ) y => 2*(f y-F+E*(r-b))*E + 2*E
  have hpos (r : ℝ) (hr : (b:ℝ) ≤ r) (y : X) : 0 ≤ V r y :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr hr))
  apply integrable_le_of_compact_covering_tests (backwardProbabilityIn e t q s)
    (fun y => (f y-F)^2) ((f.contMDiff.continuous.sub continuous_const).pow 2)
    (fun _ => sq_nonneg _)
    (hpos t s.property.le q)
  intro n
  obtain ⟨L,hL,hKL,_⟩ := exists_compact_between (isCompact_compactCovering X n) isOpen_univ
    (subset_univ _)
  obtain ⟨ψ,hψ0,hψ1,hψ01⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) I₄
    isOpen_interior.isClosed_compl (isCompact_compactCovering X n).isClosed
    (disjoint_left.mpr fun _ hx hxK => hx (hKL hxK))
  have hψ : HasCompactSupport (ψ : X → ℝ) := HasCompactSupport.intro' hL hL.isClosed
    (fun _ hx => hψ0 (fun h => hx (interior_subset h)))
  let u : C^∞⟮I₄,X; ℝ⟯ := ⟨fun y => ψ y*(f y-F)^2,
    ψ.contMDiff.mul ((f.contMDiff.sub contMDiff_const).pow 2)⟩
  have hs : HasCompactSupport (u : X → ℝ) := hψ.mul_right
  have hp (y : X) : 0 ≤ u y := mul_nonneg (hψ01 y).1 (sq_nonneg _)
  refine ⟨u,u.contMDiff.continuous,hs,hp,fun y hy => ?_,?_⟩
  · change ψ y * (f y-F)^2 = _
    rw [hψ1 hy]
    exact one_mul _
  rw [integral_backwardProbabilityIn e t q s u.contMDiff.continuous]
  apply steady_kernelEvolution_le_supersolution g f H.complete H.steady (Real.sqrt_nonneg E)
    (fun x => (hE x).trans (Real.sq_sqrt hE0).symm) H.scalar_nonneg he b t s.property
    (fun _ h => h.2.trans_lt t.property) V dV _ ⟨0,fun r hr => hpos r hr.1⟩ _ _ u.contMDiff hs hp _
    t ⟨s.property.le,le_rfl⟩ q
  · change ContinuousOn (fun z : ℝ × X => (f z.2-F+E*(z.1-b))^2+2*E*(z.1-b)) _
    have hf := f.contMDiff.continuous
    fun_prop
  · intro r _ x
    exact (hasDerivAt_squareHeightBarrier_time (f x) F E b r).hasDerivWithinAt
  · exact fun r _ x => weighted_squareHeightBarrier_le g f hE H.steady H.scalar_nonneg F (r-b) x
  · intro y
    change ψ y*(f y-F)^2 ≤ (f y-F+E*((b:ℝ)-b))^2 + 2*E*((b:ℝ)-b)
    simpa only [sub_self,mul_zero,add_zero] using mul_le_of_le_one_left (sq_nonneg _) (hψ01 y).2

/-- Exact caloric drift and uniform central second moment for the true
stationary probability at every choice of pole and earlier time. -/
theorem SmoothCylindricalModel.potential_mean_and_variance
    (H : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
    {E : ℝ} (hE : ∀ x, hamiltonEnergy g f x = E)
    (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (q : X) :
    let τ := (t : ℝ) - s
    let μ := (backwardProbabilityIn e t q s : Measure X)
    let m := f q + E*τ
    Integrable (f : X → ℝ) μ ∧ (∫ y, f y ∂μ) = m ∧
      Integrable (fun y => (f y-m)^2) μ ∧ (∫ y, (f y-m)^2 ∂μ) ≤ 2*E*τ :=
  mean_variance_of_drifting_square_bound _ f f.contMDiff.continuous.aestronglyMeasurable _ _ _
    (H.integrable_sq_potential_and_integral_le he hE t s q)

end BryantBlueprint
