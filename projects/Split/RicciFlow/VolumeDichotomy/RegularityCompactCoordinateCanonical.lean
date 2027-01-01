/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityCompactCoordinateSmooth

/-! # The manuscript canonical coordinate satisfies the full compact contract -/
noncomputable section
open Set Function MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {ε r : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual manuscript coordinate has joint smoothness from the complete
soliton flow, so its tested versions satisfy every compact-approximation clause. -/
theorem SingleHeatCoordinateTest.exists_compact_scalarCanonicalCoordinate_approximation
    (hdim : Module.finrank ℝ E = 4) (κ : Kernel ℝ M) [IsMarkovKernel κ] (x : M)
    (hY : SingleHeatCoordinateTest hn (fun t => κ t) ε r (scalarCanonicalCoordinate hn x))
    {a b : ℝ} (hab : a < b) (hband : Icc a b ⊆ Ioo (-ε⁻¹) (-ε)) :
    let q := (r ^ 2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    ∃ (w : ℝ → M → ℝ) (U : Set ℝ) (C : Set M),
      IsOpen U ∧ Icc a b ⊆ U ∧ IsCompact C ∧
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry w) (U ×ˢ univ) ∧
      (∀ t ∈ U, ∀ y ∉ C, w t y = 0) ∧
      (∫⁻ t in Icc a b, ENNReal.ofReal
        (∫ y, unitCoordinateError G (Icc a b) w t y ∂κ (t/q))) ≤ ENNReal.ofReal (2*ε) := by
  intro q G
  have hq : 0 < q := inv_pos.mpr (sq_pos_of_pos hY.radius_pos)
  have hJV : Icc a b ⊆ Iio q := by
    intro t ht
    have hh := (hband ht).2
    have he := hY.epsilon_pos
    change t < q
    linarith
  have hj : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun p : ℝ × M => r⁻¹*scalarCanonicalCoordinate hn x (p.1/q) p.2)
      (Iio q ×ˢ univ) := by
    intro p hp
    have ht := (div_lt_one hq).mpr (show p.1 < q from hp.1)
    have hc : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
        (uncurry (scalarCanonicalCoordinate hn x)) (p.1/q,p.2) :=
      (scalarCanonicalCoordinate_joint_smooth hn x).contMDiffAt
      ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨ht,mem_univ p.2⟩)
    exact (contMDiffAt_const.mul (hc.comp p
      ((contMDiffAt_fst.div_const q).prodMk contMDiffAt_snd))).contMDiffWithinAt
  exact hY.exists_compact_unit_approximation_of_joint_smooth hdim κ hab hband
    (Iio q) isOpen_Iio hJV hj

end RicciFlow.VolumeDichotomy
