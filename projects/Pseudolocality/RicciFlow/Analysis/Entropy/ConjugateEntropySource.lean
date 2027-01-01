/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.PerelmanEvolution
import RicciFlow.Analysis.Entropy.PotentialRegularity

/-! # Entropy source for arbitrary positive conjugate solutions -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- Joint smoothness and the actual reversed conjugate equation produce the
full heat-potential interface on the exact open interval. -/
theorem isHeatPotOn_of_conjugate_equation
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) {a T τ₀ : ℝ}
    (hτ₀ : τ₀ ∈ Ioo 0 (T - a)) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioo 0 (T - a) ×ˢ univ))
    (heq : ∀ τ ∈ Ioo 0 (T - a), ∀ x, HasDerivAt (fun r => u r x)
      (laplacian (LeviCivita (S.base.metric (T - τ))) (S.base.metric (T - τ)) (u τ) x -
        metricScalarAt (S.base.metric (T - τ)) x * u τ x) τ) :
    DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
      (RealTimeInterval.openInterval 0 (T - a) τ₀ hτ₀)
      (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u := by
  refine ⟨hu, hu.continuousOn, ?_, ?_⟩
  · intro τ hτ
    exact hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨hτ, mem_univ x⟩)
  · intro τ hτ x
    simpa only [laplacianAt, reverseFamily, flowG, SolutionFamily.connection,
      SolutionOn.scalar, SolutionFamily.scalar, LeviCivita_eq_leviCivitaConnectionOfMetric,
      sub_eq_add_neg, neg_mul] using heq τ hτ x

omit [I.Boundaryless] [T2Space M] in
/-- The canonical entropy density of any positive conjugate solution has the
exact energy, scalar-curvature and dimension source. No mass or pole law is used. -/
theorem perelman_entropy_source
    {D Dr : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (T : ℝ) (u : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u)
    {τ : ℝ} (hτ : τ ∈ Dr.regular) (hτpos : 0 < τ) (hpos : ∀ x, 0 < u τ x) (x : M) :
    let g := S.base.metric (T - τ)
    let f := perelmanPotential (Module.finrank ℝ E) τ (u τ)
    deriv (fun r => perelmanPotential (Module.finrank ℝ E) r (u r) x * u r x) τ -
      laplacian (LeviCivita g) g (fun y => f y * u τ y) x + metricScalarAt g x * (f x * u τ x) =
        g.inner x (gradientFun g f x) (gradientFun g f x) * u τ x +
          (metricScalarAt g x - (Module.finrank ℝ E : ℝ) / (2 * τ)) * u τ x := by
  let f := fun r => perelmanPotential (Module.finrank ℝ E) r (u r)
  have hf := perelmanPotential_backward_evolution S T u hu hτ hτpos hpos x
  have hfs := potential_slice Dr (reverseFamily (flowG S) T)
    (fun r x => -S.scalar (T - r) x) u (Module.finrank ℝ E) hu hτ hτpos hpos
  have he := conjugate_heat_mul_eq_potential_drift (reverseFamily (flowG S) T)
    (fun r x => S.scalar (T - r) x) f u (Module.finrank ℝ E) hτpos x
    hf.differentiableAt (by
      simpa only [sub_eq_add_neg, neg_mul] using hu.equation τ hτ x)
    (hfs.contMDiffAt.of_le (by simp))
    ((hu.sliceSmooth τ (Dr.regular_subset hτ)).contMDiffAt.of_le (by simp)) (hpos x)
  rw [hf.deriv] at he
  dsimp only [f, laplacianAt, gradientAt, reverseFamily, flowG, SolutionFamily.connection,
    SolutionOn.scalar, SolutionFamily.scalar] at he ⊢
  simp only [LeviCivita_eq_leviCivitaConnectionOfMetric] at he ⊢
  convert he using 1
  ring

end RicciFlow.Analysis.Entropy
