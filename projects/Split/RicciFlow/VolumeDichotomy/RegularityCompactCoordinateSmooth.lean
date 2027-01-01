/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityCompactCoordinateKernel

/-! # The exact compact-coordinate contract under genuine joint smoothness -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {ε r : ℝ} {Y : ℝ → M → ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Joint smoothness is used only to promote the already proved compact data
to the exact peer contract. All error and support clauses are unchanged. -/
theorem SingleHeatCoordinateTest.exists_compact_unit_approximation_of_joint_smooth
    (hdim : Module.finrank ℝ E = 4) (κ : Kernel ℝ M) [IsMarkovKernel κ]
    (hY : SingleHeatCoordinateTest hn (fun t => κ t) ε r Y)
    {a b : ℝ} (hab : a < b) (hband : Icc a b ⊆ Ioo (-ε⁻¹) (-ε))
    (V : Set ℝ) (hV : IsOpen V) (hJV : Icc a b ⊆ V)
    (hjoint : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun p : ℝ × M => r⁻¹*Y (p.1/((r ^ 2)⁻¹)) p.2) (V ×ˢ univ)) :
    let q := (r ^ 2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    ∃ (w : ℝ → M → ℝ) (U : Set ℝ) (C : Set M),
      IsOpen U ∧ Icc a b ⊆ U ∧ IsCompact C ∧
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry w) (U ×ˢ univ) ∧
      (∀ t ∈ U, ∀ x ∉ C, w t x = 0) ∧
      (∫⁻ t in Icc a b, ENNReal.ofReal
        (∫ x, unitCoordinateError G (Icc a b) w t x ∂κ (t/q))) ≤ ENNReal.ofReal (2*ε) := by
  intro q G
  have hq : 0 < q := inv_pos.mpr (sq_pos_of_pos hY.radius_pos)
  have hb : b < q := by
    have hh := (hband ⟨hab.le,le_rfl⟩).2
    linarith [hY.epsilon_pos]
  obtain ⟨m,hm,χ,hχ,R,hR,U,C,hU,hJU,hC,hzero,_,hbudget⟩ :=
    hY.exists_compact_unit_error_data hdim κ hab hband (half_pos hY.epsilon_pos)
  let U' := U ∩ V ∩ Iio q
  let w := fun t x => regularityValueTruncation m (r⁻¹*Y (t/q) x)*
    regularitySpatialCutoff hn q χ R t x
  have hJU' : Icc a b ⊆ U' := fun t ht => ⟨⟨hJU ht,hJV ht⟩,ht.2.trans_lt hb⟩
  have hnorm : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun p : ℝ × M => r⁻¹*Y (p.1/q) p.2) (U' ×ˢ univ) :=
    hjoint.mono (fun p hp => ⟨hp.1.1.2,hp.2⟩)
  have hcut := (regularitySpatialCutoff_joint_smooth hn hq hχ R).mono
    (fun p (hp : p ∈ U' ×ˢ (univ : Set M)) => ⟨hp.1.2,hp.2⟩)
  refine ⟨w,U',C,(hU.inter hV).inter isOpen_Iio,hJU',hC,?_,?_,?_⟩
  · exact ((regularityValueTruncation_contDiff m).contMDiff.comp_contMDiffOn hnorm).mul hcut
  · intro t ht x hx
    exact hzero t ht.1.1 x hx
  · simpa only [show ε+2*(ε/2) = 2*ε by ring] using hbudget

/-- A conditional replacement interface. Its joint-smoothness antecedent is
explicit and is not asserted for arbitrary separately smooth heat coordinates. -/
theorem hasCompactHeatCoordinateApproximation_of_joint_smooth
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (κ : M → Kernel ℝ M) [∀ p, IsMarkovKernel (κ p)]
    (hjoint : ∀ (p : M) (ε r : ℝ) (Y : ℝ → M → ℝ)
      (_hY : SingleHeatCoordinateTest hn (fun t => κ p t) ε r Y)
      (a b : ℝ), a < b → Icc a b ⊆ Ioo (-ε⁻¹) (-ε) →
      ∃ V : Set ℝ, IsOpen V ∧ Icc a b ⊆ V ∧
        ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
          (fun z : ℝ × M => r⁻¹*Y (z.1/((r ^ 2)⁻¹)) z.2) (V ×ˢ univ)) :
    HasCompactHeatCoordinateApproximation hn (fun p t => κ p t) := by
  intro p ε r Y hY a b hab hband
  obtain ⟨V,hV,hJV,hj⟩ := hjoint p ε r Y hY a b hab hband
  exact hY.exists_compact_unit_approximation_of_joint_smooth hdim (κ p) hab hband V hV hJV hj

end RicciFlow.VolumeDichotomy
