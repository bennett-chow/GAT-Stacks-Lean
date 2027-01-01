/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedCompactSlope
import RicciFlow.VolumeDichotomy.SignedEigenTraceWeight
import RicciFlow.VolumeDichotomy.SignedExteriorReactionDecay

/-! # The true joined operator away from the differentiated test support -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Every flat part of a smooth convex joining profile has value zero when its
slope is zero. Strict convexity in the transition is unnecessary. -/
theorem SignedJoiningProfile.eq_zero_of_deriv_eq_zero {ρ : ℝ} {J : ℝ → ℝ}
    (hJ : SignedJoiningProfile ρ J) (hρ : 0 < ρ) {s : ℝ} (hs : deriv J s = 0) :
    J s = 0 := by
  let t := min (s-1) (-(ρ/4))
  have hts : t < s := (min_le_left _ _).trans_lt (by linarith)
  have htJ : J t = 0 := hJ.left_zero t (min_le_right _ _)
  have hsl := hJ.convex.slope_le_deriv (mem_univ t) (mem_univ s) hts
    (hJ.smooth.differentiable (by simp) s)
  rw [hs,slope_def_field,htJ,sub_zero] at hsl
  have hle : J s ≤ 0 := (div_le_iff₀ (sub_pos.mpr hts)).mp hsl |>.trans_eq (zero_mul _)
  exact le_antisymm hle (hJ.size hρ s).1

/-- The value-level converse of the compact-slope implication, valid for any
spectrum, including rank ties and zero denominators. -/
theorem signedJoinedExcess_eq_zero_of_slope (μ : Fin 3 → ℝ)
    (a P A α ρ δ ε : ℝ) {J : ℝ → ℝ} (hJ : SignedJoiningProfile ρ J) (hρ : 0 < ρ)
    (hz : signedJoinedSlope μ a P A α ρ δ ε J = 0) :
    signedJoinedExcess μ a P A α ρ δ ε J = 0 := by
  by_cases hr : (μ 1+μ 2)/μ 0 < 4*δ
  · simp only [signedJoinedSlope,hr,ite_true] at hz
    simp only [signedJoinedExcess,hr,ite_true]
    rw [hJ.eq_zero_of_deriv_eq_zero hρ hz,mul_zero]
  · simp only [signedJoinedExcess,hr,ite_false]

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
/-- No regularity of the eigenvalue branches is required for this germ: the
vanishing differentiated test and the nonzero scalar factor kill the excess. -/
theorem signed_joined_excess_germ_zero_off_slope_support
    (μ : M → Fin 3 → ℝ) (a : M → ℝ) (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (P A α ρ δ ε : ℝ) {J : ℝ → ℝ} (hJ : SignedJoiningProfile ρ J) (hρ : 0 < ρ)
    {x : M} (hu : u x ≠ 0)
    (hx : x ∉ tsupport (fun y => u y * signedJoinedSlope (μ y) (a y) P A α ρ δ ε J)) :
    (fun y => signedJoinedExcess (μ y) (a y) P A α ρ δ ε J) =ᶠ[𝓝 x] fun _ => 0 := by
  have hum : ∀ᶠ y in 𝓝 x, u y ≠ 0 := u.contMDiff.continuous.continuousAt.eventually_ne hu
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx,hum] with y hy huy
  apply signedJoinedExcess_eq_zero_of_slope (μ y) (a y) P A α ρ δ ε hJ hρ
  exact (mul_eq_zero.mp hy).resolve_left huy

/-- The true pointwise joined operator is the scalar operator off the closed
slope-test support wherever the undifferentiated test is nonzero. -/
theorem signed_joined_operator_eq_scalar_off_slope_support
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f a u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (μ : M → Fin 3 → ℝ) (P A α ρ δ ε : ℝ) {J : ℝ → ℝ}
    (hJ : SignedJoiningProfile ρ J) (hρ : 0 < ρ) {x : M} (hu : u x ≠ 0)
    (hx : x ∉ tsupport (fun y => u y * signedJoinedSlope (μ y) (a y) P A α ρ δ ε J)) :
    let U := fun y => (1-ρ)*a y+signedJoinedExcess (μ y) (a y) P A α ρ δ ε J
    (U =ᶠ[𝓝 x] fun y => (1-ρ)*a y) ∧
      (1-metricScalarAt g x)*U x-signedScalarDriftAt g f U x =
        (1-ρ)*calibrationOperator g f a x := by
  intro U
  have hz := signed_joined_excess_germ_zero_off_slope_support μ a u P A α ρ δ ε hJ hρ hu hx
  have hg : U =ᶠ[𝓝 x] fun y => (1-ρ)*a y := hz.mono fun y hy => by
    change signedJoinedExcess (μ y) (a y) P A α ρ δ ε J = 0 at hy
    dsimp only [U]
    rw [hy,add_zero]
  let L : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := (1-ρ) • a
  have he : (L : M → ℝ) =ᶠ[𝓝 x] U := hg.symm
  have hQ := calibrationOperator_eq_of_smooth_germ g f L
    (L.contMDiff.contMDiffAt.congr_of_eventuallyEq he.symm) he
  refine ⟨hg,hQ.symm.trans ?_⟩
  simp only [L,calibrationOperator,weightedLaplacian_const_smul]
  change _*((1-ρ)*a x)-_ = _
  ring

end RicciFlow.VolumeDichotomy
