/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPoissonSource
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPoissonRegularity

/-! # Genuine smooth local lifts for compact scalar forcing -/

noncomputable section
open Set Filter MeasureTheory DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open scoped ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy.Closing
variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- A smooth compact scalar source has a genuine smooth interior Poisson
lift. The weak solution, its functional bound, and its Sobolev regularity are
constructed, rather than retained as premises. -/
theorem exists_smooth_poisson_lift_of_compact_source
    {Ω U : Set V} (hd : 2 ≤ d) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω)
    (A : EllipticCoeff d Ω) (B : SmoothEllipticBilinearForm d univ)
    (hcoeff : EqOn A.a B.a Ω)
    {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Ω) :
    ∃ v : V → ℝ, ContDiffOn ℝ ∞ v U ∧
      HasWeakDiv (fun x => -f x)
        (fun x => matMulE (A.a x) (smoothGradField v x)) U := by
  have hftower (k : ℕ) : MemWkp (d := d) k 2 f Ω :=
    MemWkp_of_smooth_compactSupport hΩ hf hfc hfs (by norm_num) k
  obtain ⟨u, hu⟩ := exists_weak_dirichlet_scalar_source hd hΩ hΩb A
    (hftower 0).memLp
  let hw := MemW1p.someWitness (MemW01p.memW1p hu.1)
  obtain ⟨v, hv, _, hdiv⟩ := exists_smooth_scalar_source_hasWeakDiv
    hΩ hU hUc hUΩ hw hftower (hu.2 hw) B hcoeff
  exact ⟨v, hv, hdiv⟩

end RicciFlow.VolumeDichotomy.Closing
