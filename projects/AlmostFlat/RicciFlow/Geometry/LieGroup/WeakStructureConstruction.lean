/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Lie.BilinearBracket
import RicciFlow.Analysis.Distribution.StructureApproximation
import RicciFlow.Geometry.LieGroup.WeakCoefficientLimit

/-! # The actual limiting Lie algebra and its weak structure equation

Approximate smooth structure equations construct the skew and Jacobi witnesses,
then the genuine Lie algebra on the original real coefficient space. The same
limiting coframe satisfies the weak Maurer--Cartan equation for that constructed
bracket. Its original inner product core, addition and scalar action are retained.
Nilpotence, global nondegeneracy and completeness remain separate inputs.
-/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Topology ContDiff
namespace ContinuousLinearMap
variable {L : Type*} [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
  [c : InnerProductSpace.Core ℝ L]
private local instance : NormedAddCommGroup L := c.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  {μ : Measure P} [IsAddHaarMeasure μ]

/-- The actual limiting tensor constructs a Lie algebra and the same limiting
coframe solves its weak Maurer--Cartan equation. The Lie identities are outputs,
not hypotheses; the original coefficient core and real vector space are used. -/
theorem exists_lie_structure_of_locally_uniform_approximation
    {U : Set P} (hU : IsOpen U)
    {omega : ℕ → P → P →L[ℝ] L} {omegaLim : P → P →L[ℝ] L}
    {B : ℕ → P → L →L[ℝ] L →L[ℝ] L} {BLim : L →L[ℝ] L →L[ℝ] L}
    {r : ℕ → P → P → P → L}
    (homega : ∀ n, ContDiffOn ℝ 2 (omega n) U)
    (hB : ∀ n, ContinuousOn (B n) U)
    (hr : ∀ n u v, ContinuousOn (fun x => r n x u v) U)
    (homegaLim : TendstoLocallyUniformlyOn omega omegaLim atTop U)
    (hBLim : TendstoLocallyUniformlyOn B (fun _ => BLim) atTop U)
    (hrLim : ∀ u v, TendstoLocallyUniformlyOn (fun n x => r n x u v)
      (fun _ => 0) atTop U)
    (hstructure : ∀ n, ∀ x ∈ U, ∀ u v,
      fderiv ℝ (omega n) x u v - fderiv ℝ (omega n) x v u =
        -(B n x (omega n x u) (omega n x v) + r n x u v))
    {x : P} (hx : x ∈ U) (honto : Function.Surjective (omegaLim x)) :
    ∃ h : (∀ a b, BLim a b = -BLim b a) ∧
        (∀ a b d, BLim (BLim a b) d + BLim (BLim b d) a + BLim (BLim d a) b = 0),
      letI := BLim.lieRingOfSkewJacobi h.1 h.2
      letI := BLim.lieAlgebraOfSkewJacobi h.1 h.2
      LieAlgebra.HasWeakMaurerCartanEquationOn omegaLim U μ := by
  have h := skew_and_cyclic_jacobi_of_locally_uniform_approximation
    hU homega homegaLim hBLim hrLim hstructure hx honto
  refine ⟨h, ?_⟩
  let := BLim.lieRingOfSkewJacobi h.1 h.2
  let := BLim.lieAlgebraOfSkewJacobi h.1 h.2
  have he : (LieAlgebra.continuousAdjoint : L →L[ℝ] L →L[ℝ] L) = BLim := by
    ext a b
    rfl
  exact LieAlgebra.hasWeakMaurerCartanEquationOn_of_locally_uniform_approximation
    hU (fun n => (homega n).of_le (by norm_num)) hB hr homegaLim
    (by simpa only [he] using hBLim) hrLim hstructure

end ContinuousLinearMap
