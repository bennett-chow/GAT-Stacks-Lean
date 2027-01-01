import Continuation.DiracNormalDensity.JointDensity
import Continuation.DiracNormalDensity.ParametricPositivity
import Continuation.DiracNormalGeometry.ProductSlice

/-! The same smooth product inverse yields positive jointly smooth densities on its slices. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
  (g : SmoothRiemannianMetric I M)
  (e : OpenPartialHomeomorph (P × E) (P × M))
  (hbase : ∀ p ∈ e.source, (e p).1 = p.1)
  (he : ContMDiffOn (IP.prod 𝓘(ℝ, E)) (IP.prod I) ∞ e e.source)
  (hinv : ContMDiffOn (IP.prod I) (IP.prod 𝓘(ℝ, E)) ∞ e.symm e.target)

include hbase he hinv in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold IP 1 P] in
private theorem slice_localDiffeomorph {p : P × E} (hp : p ∈ e.source) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (fun v => (e (p.1, v)).2) p.2 := by
  let ψ := e.slice hbase p.1
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞ := {
    ψ with
    contMDiffOn_toFun := e.contMDiffOn_slice hbase he p.1
    contMDiffOn_invFun := e.contMDiffOn_slice_symm hbase hinv p.1 }
  exact Φ.isLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ hp

include hbase he hinv

omit [IsManifold IP 1 P] in
/-- Every actual slice has strictly positive metric density on the original joint source. -/
theorem paramDensity_slice_pos {p : P × E} (hp : p ∈ e.source) :
    0 < paramDensity g (fun v => (e (p.1, v)).2) p.2 :=
  paramDensity_pos_of_isLocalDiffeomorphAt g (slice_localDiffeomorph e hbase he hinv hp)

/-- The metric density is jointly smooth on the same source, before normalization. -/
theorem contMDiffOn_paramDensity_slice :
    ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : P × E => paramDensity g (fun v => (e (p.1, v)).2) p.2) e.source := by
  have hF : ContMDiffOn (IP.prod 𝓘(ℝ, E)) I ∞
      (fun p : P × E => (e p).2) e.source := contMDiff_snd.comp_contMDiffOn he
  intro p hp
  have hd := slice_localDiffeomorph e hbase he hinv hp
  have hdet := paramGramMatrix_det_pos_of_injective g (fun v => (e (p.1, v)).2)
    (hd.mfderivToContinuousLinearEquiv (by simp)).injective
  exact (contMDiffAt_paramDensity_joint g (IP := IP) (n := ⊤)
    (Φ := fun x v => (e (x, v)).2) (p₀ := p)
    (by
      have heq : Function.uncurry (fun x v => (e (x, v)).2) =
          (fun p : P × E => (e p).2) := by
        funext q
        cases q
        rfl
      rw [heq]
      simpa using hF.contMDiffAt (e.open_source.mem_nhds hp)) hdet.ne').contMDiffWithinAt

end DifferentialGeometry.Integral.Measure
