/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.RiemannianDistanceComparison

/-! Distance supports with an arbitrarily small shift of the pole, including cut points. -/

noncomputable section

open Bundle Manifold Filter Set
open scoped Topology ENNReal Manifold ContDiff

namespace DifferentialGeometry

open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.Exponential
  Geometry.Riemannian.HopfRinow Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Moving the pole a fraction s along a minimizing geodesic gives a smooth unit-gradient
upper support at its endpoint with Laplacian at most (n−1)/((1−s)r) + (n−1)q. -/
theorem exists_calabi_distance_support_at_fraction (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {o x : M} (hx : o ≠ x) {q s : ℝ} (hq : 0 ≤ q)
    (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hRic : RicciBoundedBelow g (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2))) :
    let r := (riemannianEDistOf g o x).toReal
    ∃ ρ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ρ x ∧ ρ x = r ∧
      (∀ᶠ y in 𝓝 x, (riemannianEDistOf g o y).toReal ≤ ρ y) ∧
      normGradSqFun g ρ x = 1 ∧ laplacian (LeviCivita g) g ρ x ≤
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / ((1 - s) * r) +
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q := by
  intro r
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm g :=
    fun y v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
  have hfin := riemannianEDistOf_ne_top g o x
  have hr : 0 < r := ENNReal.toReal_pos (fun h => hx (riemannianEDist_eq_zero_imp_eq o x h)) hfin
  obtain ⟨v, hv, hlen⟩ := minExp_of_ne_top g hEnorm o x hfin
  obtain ⟨T, _, hT⟩ := exists_calabiTail_of_split g hEnorm v hv hlen hr rfl s ⟨hs, by linarith⟩ hs'
  have hu : 0 < g.inner T.splitPoint T.endpointVector T.endpointVector := by
    apply Real.sqrt_pos.mp
    rw [T.endpointVector_norm]
    exact T.terminalLength_pos
  obtain ⟨w, hw, hperp, hmean⟩ := exists_intrMean_on g hEnorm T.splitPoint T.endpointVector q
    T.conjugateScale hq T.one_lt_conjugateScale hu T.no_conjugate (fun _ _ _ => hRic _ _)
  obtain ⟨hsm, heq, hup, _, _, hunit, hlap⟩ :=
    calabi_support_of_tail_of_frame g hEnorm T w hw hperp
  refine ⟨_, hsm, heq, hup, hunit, ?_⟩
  dsimp only at hmean hlap
  change T.terminalLength = (1 - s) * r at hT
  rw [T.endpointVector_norm] at hmean
  rw [hlap, ← hT]
  exact hmean

end DifferentialGeometry
