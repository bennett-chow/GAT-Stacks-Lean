/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import AffineBranchRank

/-! # Tangential rank from the inverse row -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.MixedTrace
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "I" => 𝓘(ℝ, E)
local notation "vol" => riemannianVolumeMeasure I G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm differentialWedge pullback)
open DifferentialGeometry.PDE.RicciFlow
open Manifold
open FCapacityReferenceVolumeRicciProof
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog

omit [CompactSpace G] [T2Space G] [FiniteDimensional ℂ E] in
/-- The axis in the rank test has been swapped to coordinate zero.
Use the same swap to test membership in the original chart. -/
theorem factors_of_affine {ι : Type*} [Finite ι] {d : ℕ} {A : Form E G 2}
    (t : ι → Sc) (sem : IsSemipositive11 A) (p : G)
    (chart : nativeDiscAffineChart (fun x i => t i x) A d p) :
    nativeDiscFactorData (fun x i => t i x) A d p := by
  let := Fintype.ofFinite ι
  obtain ⟨c, a, ha, hp, ho, sub, sm, inv, s, j, u, inj, hu, pos, yes, no, branch⟩ :=
    native_disc_axis_units A (fun x i => t i x) (fun i => (t i).contMDiff) d p chart
  refine ⟨c, a, ha, hp, ho, sub, sm, inv, s, j, u, inj, hu, pos, yes, no, ?_⟩
  intro i hi x hx hx0
  let y : Model (d + 1) := WithLp.toLp 2 (fun k => x k.succ)
  have eq : tangentInclusion d y = x := by
    ext k
    cases k using Fin.cases with
    | zero => exact (tangentInclusion_apply_zero d y).trans hx0.symm
    | succ k => exact tangentInclusion_apply_succ d y k
  have hxy : nativeDiscBranchAxis (j i) y ∈ Metric.ball 0 (2 * a) := by
    change swapCoord d (j i) (tangentInclusion d y) ∈ Metric.ball 0 (2 * a)
    simpa only [eq, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hx
  rw [← eq]
  exact affine_branch_rank sem c.symm (j i) y
    (inv.contMDiffAt (c.open_target.mem_nhds (sub hxy))) (branch i hi y (eq.symm ▸ hx))

/-- All vanishing and rank tests are derived from the exceptional
locus of the given morphism, with its same inverse row on all primes. -/
theorem projected_factors {N X : Scheme.{0}} [IsIntegral X] (p : N ⟶ X)
    (Ω : TopologicalSpace.Opens G) {ι : Type*} [Fintype ι]
    (d : ℕ) (h : SmoothRiemannianMetric I G) (A : Form E G 2) (t : ι → Sc) :
    ProjectedFactors p Ω d h A t := by
  rintro dim kh sem ⟨l, x, hx, row⟩ support localData
  apply factor_charts d h A t dim kh sem
  intro z
  apply factors_of_affine t sem
  refine native_disc_proj_branch A p x hx ?_ Ω (fun q i => t i q) support d z (localData z)
  intro U hU _ _ _ _ e missing a ha j b hb
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  let q := RingHom.ker e
  have prime : q.IsPrime := RingHom.ker_isPrime e
  have test := (native_disc_proj_eval p U hU x hx (row U hU)).2 ⟨q, prime⟩
  obtain ⟨_, _, _, _, _, entry, inv⟩ := native_disc_local_ratios Γ(X, U) x hx
  have all : nativeDiscEntryIdeal Γ(X, U) x ≤ q := by
    apply (entry q).mpr
    intro k i
    by_contra hn
    exact missing (test.mp ((inv q prime).mpr ⟨k, i, hn⟩))
  exact all (Ideal.subset_span ⟨a, ha, j, hb⟩)

end MMPCheck.Projective
end
