import IndexTheory.Integration.HodgeStarWedgeIntegral
import IndexTheory.Integration.ExteriorWedgeStokes
import IndexTheory.Analysis.FormCodifferentialAdjoint

/-! # The negative-trace codifferential has the classical Hodge-star sign

The agreement is proved from the actual geometric adjointness, Stokes, and the
normalized wedge-star pairing. No second codifferential is introduced.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

private theorem codifferential_star_sign (k l : ℕ) :
    (-1:ℝ)^((k+(l+1))*(k+2)+1) * (-1:ℝ)^((l+1)*k) = (-1:ℝ)^(k+1) := by
  rw [← pow_add]
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (k+1)]
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  have hl : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases hk with hk | hk <;> rcases hl with hl | hl <;>
    norm_num [Nat.add_mod, Nat.mul_mod, hk, hl]

/-- On degree `k+1`, the existing negative-covariant-trace codifferential is
`(-1)^(n*(k+2)+1) * d *`. Both complementary degrees and their transports are
explicit, and the assertion imposes no positive-dimension instance on callers. -/
theorem metricCodifferential_eq_hodgeStar_exteriorDerivative_hodgeStar
    {n k l : ℕ} (hkl : (k+1)+l=n) (hlk : (l+1)+k=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α : DifferentialForm I M (k+1)) :
    metricCodifferential g k α = (-1:ℝ)^(n*(k+2)+1) •
      metricHodgeStar hlk g o (DifferentialForm.exteriorDerivative
        (metricHodgeStar hkl g o α)) := by
  have hn : n=k+(l+1) := by omega
  revert hkl hlk o
  rw [hn]
  intro hkl hlk o
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by
    rw [o.dimension_eq]
    omega)
  let σ := metricHodgeStar hkl g o α
  let γ := (-1:ℝ)^((k+(l+1))*(k+2)+1) •
    metricHodgeStar hlk g o (DifferentialForm.exteriorDerivative σ)
  have hp (β : DifferentialForm I M k) :
      metricFormL2Inner g β γ = metricFormL2Inner g β (metricCodifferential g k α) := by
    have hs := integralTopForm_exteriorDerivative_wedge g o β σ
    change integralTopForm g o (DifferentialForm.reindex (finCongr hkl)
      (DifferentialForm.wedge (DifferentialForm.exteriorDerivative β)
        (metricHodgeStar hkl g o α))) = _ at hs
    rw [integralTopForm_wedge_metricHodgeStar] at hs
    rw [← metricFormL2Inner_exteriorDerivative]
    change metricFormL2Inner g β
      ((-1:ℝ)^((k+(l+1))*(k+2)+1) •
        metricHodgeStar hlk g o (DifferentialForm.exteriorDerivative σ)) = _
    rw [metricFormL2Inner_smul_right,
      ← integralTopForm_wedge_metricHodgeStar (k:=k) (l:=l+1) rfl g o,
      metricHodgeStar_sq hlk rfl, DifferentialForm.wedge_smul,
      finCongr_refl, DifferentialForm.reindex_refl, integralTopForm_smul,
      ← mul_assoc, codifferential_star_sign]
    exact hs.symm
  apply sub_eq_zero.mp
  apply (metricFormL2Inner_self_eq_zero g _).mp
  have he := hp (metricCodifferential g k α - γ)
  have ha : metricFormL2Inner g (metricCodifferential g k α - γ)
        (metricCodifferential g k α - γ) +
      metricFormL2Inner g (metricCodifferential g k α - γ) γ =
      metricFormL2Inner g (metricCodifferential g k α - γ) (metricCodifferential g k α) := by
    rw [← metricFormL2Inner_add_right, sub_add_cancel]
  change metricFormL2Inner g (metricCodifferential g k α - γ)
    (metricCodifferential g k α - γ) = 0
  linarith

end IndexTheory
