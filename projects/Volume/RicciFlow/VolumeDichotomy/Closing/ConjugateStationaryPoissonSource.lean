/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.External.DeGiorgi.WeakFormulation.ExistenceTheory
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Poincare

/-! # The scalar forcing functional for a local weak Poisson lift -/

noncomputable section
open Set Filter MeasureTheory DeGiorgi
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ENNReal Topology RealInnerProductSpace
namespace RicciFlow.VolumeDichotomy.Closing
variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- Scalar `L²` forcing gives a genuine weak zero-Dirichlet solution. The
functional bound is derived from the native Poincare inequality, rather than
assumed as an additional input to the local Poisson construction. The sign is
`−div(A grad u)=f`. -/
theorem exists_weak_dirichlet_scalar_source {Ω : Set V} (hd : 2 ≤ d)
    (op : IsOpen Ω) (bounded : Bornology.IsBounded Ω) (A : EllipticCoeff d Ω)
    {f : V → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) :
    ∃ u : V → ℝ,
      IsWeakSolution (d := d) ⟨Ω,op,bounded,A,fun v => ∫ x in Ω, f x * v x⟩ u := by
  let μ := (volume : Measure V).restrict Ω
  obtain ⟨C,hC,poincare⟩ := exists_poincare_constant hd op bounded
  let F := hf.toLp f
  refine weakProblem_exists hd op bounded A (fun v => ∫ x in Ω, f x * v x) ?_ ?_ ?_
  · intro u v hu hv
    let wu := MemW1p.someWitness (MemW01p.memW1p hu)
    let wv := MemW1p.someWitness (MemW01p.memW1p hv)
    simp_rw [mul_add]
    exact integral_add (hf.integrable_mul wu.memLp) (hf.integrable_mul wv.memLp)
  · intro c u _
    calc
      (∫ x in Ω, f x * (c * u x)) = ∫ x in Ω, c * (f x * u x) := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = c * ∫ x in Ω, f x * u x := integral_const_mul _ _
  · refine ⟨‖F‖ * C,mul_nonneg (norm_nonneg _) hC,?_⟩
    intro v hv wv
    have pairing : (∫ x in Ω, f x * v x) = inner ℝ F (wv.memLp.toLp v) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp,wv.memLp.coeFn_toLp] with x hx hy
      simp [F,RCLike.inner_apply,hx,hy,mul_comm]
    calc
      |∫ x in Ω, f x * v x| = |inner ℝ F (wv.memLp.toLp v)| := congrArg abs pairing
      _ ≤ ‖F‖ * ‖wv.memLp.toLp v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖F‖ * (C * ‖gradLpOfWitness wv‖) :=
        mul_le_mul_of_nonneg_left (poincare hv wv) (norm_nonneg _)
      _ = (‖F‖ * C) *
          (∫ x, ‖wv.weakGrad x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
        rw [norm_gradLpOfWitness_eq wv]
        ring

end RicciFlow.VolumeDichotomy.Closing
