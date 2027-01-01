/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Volume.PackingCount
import RicciFlow.MeasureTheory.Integral.FiniteIntervalOverlap

/-!
# Cardinality of actual transport packings

Integrating the geometrically produced active count over its fixed time
window gives the parabolic exponent `n + 2`. The final coefficient depends
only on dimension and the dimensionless neighborhood parameters.

This is the actual-Ricci finite packing estimate needed for Bamler I,
arXiv:2008.07093v3, `Thm_covering`. The printed super-Ricci scope is a
separate source discrepancy; this module does not assert that stronger scope.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Transport
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Volume

/-- The common covering coefficient is strictly greater than one on the
natural domain and independent of the flow, physical radius and small scale. -/
def transportCoveringConstant (n : ℕ) (A Tminus Tplus Λ : ℝ) : ℝ :=
  1 + spatialPackingCountConstant n A Tminus Tplus Λ * (3 : ℝ) ^ (n + 2) *
    (Tminus + Tplus + Λ ^ 2 / 2) / centerPackingTimeScale n

theorem one_lt_transportCoveringConstant (n : ℕ) (A Tminus Tplus : ℝ)
    {Λ : ℝ} (hΛ : 0 < Λ) (hsum : 0 ≤ Tminus + Tplus) :
    1 < transportCoveringConstant n A Tminus Tplus Λ := by
  have hC := spatialPackingCountConstant_pos n A Tminus Tplus hΛ
  have hβ := centerPackingTimeScale_pos n
  have hW : 0 < Tminus + Tplus + Λ ^ 2 / 2 :=
    add_pos_of_nonneg_of_pos hsum (half_pos (sq_pos_of_pos hΛ))
  have hp : 0 < spatialPackingCountConstant n A Tminus Tplus Λ * (3 : ℝ) ^ (n + 2) *
      (Tminus + Tplus + Λ ^ 2 / 2) / centerPackingTimeScale n := by positivity
  change 1 < 1 + spatialPackingCountConstant n A Tminus Tplus Λ * (3 : ℝ) ^ (n + 2) *
    (Tminus + Tplus + Λ ^ 2 / 2) / centerPackingTimeScale n
  linarith only [hp]

/-- Joint continuity includes zero total duration. The positive maximum
scale supplies a positive enclosing time window even at that endpoint. -/
theorem continuousOn_transportCoveringConstant (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ =>
      transportCoveringConstant n p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | 0 < p.2.2.2 ∧ 0 ≤ p.2.1 + p.2.2.1} := by
  have hW : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      p.2.1 + p.2.2.1 + p.2.2.2 ^ 2 / 2) := by fun_prop
  exact continuousOn_const.add
    ((((continuousOn_spatialPackingCountConstant n).mul continuousOn_const).mul
      hW.continuousOn).div_const (centerPackingTimeScale n))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every finite disjoint transport packing inside the actual neighborhood
has the parabolic cardinality bound. The active count, interval containment
and integrability are all produced. The endpoint `lam = Λ` and empty packings
are included. -/
theorem card_transportPacking_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (p₀ : SlabPoint M a b) {r A Tminus Tplus Λ lam : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hTm : 0 ≤ Tminus) (hTp : 0 ≤ Tplus)
    (hΛ : 0 < Λ) (hpast : a ≤ p₀.2.1 - (Tminus + Λ ^ 2) * r ^ 2)
    (hlam : 0 < lam) (hlammax : lam ≤ Λ)
    (hn : 0 < Module.finrank ℝ E) (F : Finset (SlabPoint M a b))
    (hF : (F : Set (SlabPoint M a b)) ⊆ transportNeighborhood S.family.metric K hK p₀
      (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2))
    (hdis : Set.PairwiseDisjoint (F : Set (SlabPoint M a b))
      (fun p => transportBall S.family.metric K hK p (lam * r / 3))) :
    (F.card : ℝ) ≤ transportCoveringConstant (Module.finrank ℝ E) A Tminus Tplus Λ /
      lam ^ (Module.finrank ℝ E + 2) := by
  classical
  let n := Module.finrank ℝ E
  let ℓ := lam * r / 3
  let β := centerPackingTimeScale n
  let σ := p₀.2.1 - Tminus * r ^ 2 - Λ ^ 2 * r ^ 2 / 2
  let U := p₀.2.1 + Tplus * r ^ 2
  let W := Tminus + Tplus + Λ ^ 2 / 2
  let C := spatialPackingCountConstant n A Tminus Tplus Λ
  have hℓ : 0 < ℓ := by dsimp only [ℓ]; positivity
  have hℓmax : ℓ ≤ Λ * r / 3 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlammax hr.le) (by norm_num)
  have hβ : 0 < β := centerPackingTimeScale_pos n
  have hβquarter : β ≤ 1 / 4 := centerPackingTimeScale_le_quarter n
  have hW : 0 < W := by
    dsimp only [W]
    exact add_pos_of_nonneg_of_pos (add_nonneg hTm hTp) (half_pos (sq_pos_of_pos hΛ))
  have hℓsq : ℓ ^ 2 ≤ (Λ * r / 3) ^ 2 := by gcongr
  have hsmall : 2 * β * ℓ ^ 2 ≤ Λ ^ 2 * r ^ 2 / 2 := by
    have h := mul_le_mul_of_nonneg_right hβquarter (sq_nonneg ℓ)
    nlinarith only [h, hℓsq, sq_nonneg (Λ * r)]
  have hsub (p : SlabPoint M a b) (hp : p ∈ F) :
      Icc (p.2.1 - 2 * β * ℓ ^ 2) (p.2.1 - β * ℓ ^ 2) ⊆ Icc σ U := by
    intro u hu
    obtain ⟨_, _, hb₀p, hptop, _⟩ := hF hp
    constructor
    · dsimp only [σ]
      linarith only [hu.1, hb₀p, hsmall]
    · dsimp only [U]
      linarith only [hu.2, hptop, mul_nonneg hβ.le (sq_nonneg ℓ)]
  have hcount (u : ℝ) :
      ((F.filter (fun p => u ∈ Icc
        (p.2.1 - 2 * β * ℓ ^ 2) (p.2.1 - β * ℓ ^ 2))).card : ℝ) ≤
        C * (r / ℓ) ^ n :=
    card_active_transportPacking_le S hS hK hg hflow hcarrier p₀ hr hA hTm hTp
      hΛ hpast hℓ hℓmax hn F hF hdis u
  have htotal := card_mul_le_of_interval_overlap_le F
    (fun p => p.2.1 - 2 * β * ℓ ^ 2) (fun p => p.2.1 - β * ℓ ^ 2)
    (L := σ) (U := U) (C := C * (r / ℓ) ^ n) (δ := β * ℓ ^ 2)
    (fun _ _ => by linarith) hsub (fun u _ => hcount u)
  have hwidth : U - σ = W * r ^ 2 := by dsimp only [U, σ, W]; ring
  rw [hwidth, max_eq_left (mul_nonneg hW.le (sq_nonneg r))] at htotal
  have hden : 0 < β * ℓ ^ 2 := mul_pos hβ (sq_pos_of_pos hℓ)
  have hraw := (le_div_iff₀ hden).mpr htotal
  have hscale :
      (C * (r / ℓ) ^ n * (W * r ^ 2)) / (β * ℓ ^ 2) =
        (C * (3 : ℝ) ^ (n + 2) * W / β) / lam ^ (n + 2) := by
    dsimp only [ℓ]
    simp only [div_pow, mul_pow, pow_add, pow_two]
    field_simp [hr.ne', hlam.ne', hβ.ne']
  calc
    (F.card : ℝ) ≤ (C * (3 : ℝ) ^ (n + 2) * W / β) / lam ^ (n + 2) :=
      hraw.trans_eq hscale
    _ ≤ transportCoveringConstant n A Tminus Tplus Λ / lam ^ (n + 2) := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hlam.le _)
      change C * (3 : ℝ) ^ (n + 2) * W / β ≤
        1 + C * (3 : ℝ) ^ (n + 2) * W / β
      linarith

end RicciFlow.Bamler.Volume
