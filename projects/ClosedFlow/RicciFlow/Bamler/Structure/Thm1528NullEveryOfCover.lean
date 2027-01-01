/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528DimensionBound
import RicciFlow.Bamler.Structure.BadRowLimitParabolicMass

/-! # Theorem 15.28(b) at every time from (a) (`Thm1528NullEveryOfCoverStatement`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.28(b) (l.4996) from (a)
(l.4991–4995) and `Lem_nu_Pstar_bound` (l.4668–4673), proof at l.5017.

* `LimitRow.shift_entropy_ge_scale_of_start`: the translated limit row has Nash entropy at least
  `-(Y + (n/2) log max(1, w²))` at the scale `-w` (the bad-row argument
  `CodimTwoBadRowGen.shift_entropy_ge_scale`, which uses only the limit-row fields).
* `limitRowPoleParabolicMass`: `Lem_nu_Pstar_bound` for the pole measure of a limit-row slab
  limit, from the proved factory
  `exists_unitParabolicNeighborhood_mass_bound_at_every_limit_point` (as in
  `badRowLimitParabolicMassGen`).
* `thm1528NullEveryOfCover`: for `t ∈ (a, 0)` take `-T = (a + t) / 2`, a pole `x_∞` at time
  `0`, the pieces `P*(x_∞; A, -T)`, `A ∈ ℕ` (they exhaust `𝒳_t`: finite `W₁` distances), and
  the radius `ρ = 0` on `𝒮*`, `∞` elsewhere, so that `{ρ ≤ r} = 𝒮*`. Theorem 15.28(a) with
  `ε = (Δ - 2) / 2` and the mass bound feed `radius_zero_local_nullity_of_sublevel_covers`
  (its every-time branch, `ε < Δ - 2`), so `ν_{x_∞;t}(𝒮*_t) = 0`; a null set of a conjugate
  heat flow has measure zero in the sense of Definition 3.19
  (`measure_eq_zero_iff_isMeasureZeroSubset`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open MeasureTheory.ProbabilityMeasure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology

universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace LimitRow

variable {Y : ℝ}

private local instance (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- The translated limit row has a Nash entropy lower bound at every scale `-w` reached by its
slab with one unit to spare. -/
theorem shift_entropy_ge_scale_of_start [NeZero (Module.finrank ℝ E)] (Z : LimitRow.{u} E Y)
    {w : ℝ} (hw : w < 0) (hstart : Z.shiftStart ≤ w - 1) :
    -(Y + (Module.finrank ℝ E : ℝ) / 2 * Real.log (max 1 (w ^ 2))) ≤
      pointedNashEntropy Z.shiftMetric Z.shiftKernel w 0 Z.p := by
  let : Nonempty Z.M := ⟨Z.p⟩
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hd : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
  have hT : splittingStart Z.T Z.tolerance 1 ≤ Z.T + w - 1 := by
    have := Z.shiftStart_eq
    linarith
  have hresc := pointedNashEntropy_parabolic_rescale Z.heatKernel (s := Z.T + w) (t := Z.T)
    (by linarith) (by linarith) le_rfl 1 one_pos Z.T Z.p
  rw [show (1 : ℝ) * (Z.T + w - Z.T) = w by ring,
    show (1 : ℝ) * (Z.T - Z.T) = 0 by ring] at hresc
  rw [show pointedNashEntropy Z.shiftMetric Z.shiftKernel w 0 Z.p =
    pointedNashEntropy Z.S.base.metric Z.K (Z.T + w) Z.T Z.p from hresc]
  change _ ≤ pointedNashEntropy Z.S.family.metric Z.K (Z.T + w) Z.T Z.p
  have hE : -Y ≤ pointedNashEntropy Z.S.family.metric Z.K (Z.T - 1) Z.T Z.p := Z.entropy
  rcases le_or_gt (-1) w with h1 | h1
  · have hanti := pointedNashEntropy_antitoneOn_scale Z.S Z.isSolutionOn Z.heatKernel
      Z.locallySmooth le_rfl Z.regularSlab Z.window hn Z.p
    have hmax : max 1 (w ^ 2) = 1 := max_eq_left (by nlinarith)
    rw [hmax, Real.log_one, mul_zero, add_zero]
    have h := hanti (a := -w) (b := 1) ⟨by linarith, by linarith⟩ ⟨one_pos, by linarith⟩
      (by linarith)
    simp only [sub_neg_eq_add] at h
    exact hE.trans h
  · have hR : ∀ y, -(Module.finrank ℝ E : ℝ) / 2 ≤ Z.S.scalar (Z.T - -w) y := by
      intro y
      have hh := scalar_lower_bound_from_finite_past Z.S Z.isSolutionOn
        (α := splittingStart Z.T Z.tolerance 1) (t := Z.T - -w) (by linarith)
        (fun x hx => (Ioc_subset_Icc_self.trans Z.window) ⟨hx.1, by linarith [hx.2]⟩)
        (fun x hx => Z.regularSlab ⟨hx.1, by linarith [hx.2]⟩) y
      have h2 : (Module.finrank ℝ E : ℝ) / (2 * (Z.T - -w - splittingStart Z.T Z.tolerance 1)) ≤
          (Module.finrank ℝ E : ℝ) / 2 :=
        div_le_div_of_nonneg_left hd.le two_pos (by linarith)
      rw [neg_div] at hh ⊢
      linarith
    obtain ⟨-, h2, -⟩ := pointedNashEntropy_two_scale Z.S Z.isSolutionOn Z.heatKernel
      Z.locallySmooth le_rfl Z.regularSlab Z.window hn one_pos (by linarith : (1 : ℝ) ≤ -w)
      (by linarith) Z.p hR
    have hc : 2 * (-(Module.finrank ℝ E : ℝ) / 2) / (Module.finrank ℝ E : ℝ) = -1 := by
      field_simp
    have harg : -w / 1 * (1 - (2 * (-(Module.finrank ℝ E : ℝ) / 2) /
        (Module.finrank ℝ E : ℝ)) * (-w - 1)) = w ^ 2 := by
      rw [hc]
      ring
    rw [harg] at h2
    have hmax : max 1 (w ^ 2) = w ^ 2 := max_eq_right (by nlinarith)
    rw [hmax]
    simp only [sub_neg_eq_add] at h2
    linarith

end LimitRow

/-- **`Lem_nu_Pstar_bound` (l.4668–4673) on limit-row slab limits.** At times `s ∈ [u, v]`,
`v < 0`, the pole measure of the limit gives every `P*(z; r)` with `t(z) ≥ a + σ`,
`r² ≤ σ / 4`, slice mass at most `C r^n`. The proof of `badRowLimitParabolicMassGen`, which
uses only the limit-row fields. -/
theorem limitRowPoleParabolicMass [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {X : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily X φ R o).flow)
      (Iic (0 : ℝ))}
    (hX : IsLimitRowSlabLimit X φ R C) {a u v σ : ℝ} (hau : a < u) (huv : u ≤ v) (hv : v < 0)
    (hσ : 0 < σ) :
    ∃ Cmass : ℝ, 0 < Cmass ∧
      ∀ z : R.flow.SpaceTime, a + σ ≤ (z.time : ℝ) →
        ∀ s : R.times, (s : ℝ) ∈ Icc u v →
          ∀ r : ℝ≥0, (r : ℝ) ^ 2 ≤ σ / 4 →
            ∃ hb : (z.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times,
              (R.conjugate.probability s : Measure (R.flow.Slice s))
                {y | (⟨s, y⟩ : R.flow.SpaceTime) ∈
                  R.flow.parabolicNeighborhood z r (r ^ 2) (r ^ 2) hb} ≤
                ENNReal.ofReal (Cmass * (r : ℝ) ^ Module.finrank ℝ E) := by
  obtain ⟨hφ, hRt, -, hRb, -, -, -, hconv⟩ := hX
  have hstart : Tendsto (fun k => (X (φ k)).shiftStart) atTop atBot :=
    (LimitRow.shiftStart_tendsto_atBot X hlim).comp hφ.tendsto_atTop
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hstart.eventually (eventually_le_atBot (min a (u - 1))))
  let Z : ℕ → LimitRow.{u} E Y := fun k => X (φ (k + N))
  have hZ : ∀ k, (Z k).shiftStart ≤ min a (u - 1) := fun k => hN (k + N) (Nat.le_add_left N k)
  let D : ℕ → RealTimeInterval := fun k =>
    RealTimeInterval.closed (Z k).shiftStart 0 (Z k).shiftStart_lt.le
  let S : ∀ k, SolutionOn (I := 𝓘(ℝ, E)) (M := (Z k).M) (D k) :=
    fun k => ⟨⟨(Z k).shiftMetric⟩⟩
  have hconv' := hconv.varyingSubsequence (ψ := fun k => k + N) (tendsto_add_atTop_nat N)
  have key : OrdConnected (Iic (0 : ℝ)) → OrdConnected R.times → a ∈ R.times →
      ∀ {Hc : ℝ≥0}, R.flow.IsHConcentrated Hc → ∀ w : R.times, v < (w : ℝ) →
      ∀ z : R.flow.SpaceTime, a + σ ≤ (z.time : ℝ) → ∀ s : R.times, (s : ℝ) ∈ Icc u v →
      ∀ r : ℝ≥0, (r : ℝ) ^ 2 ≤ σ / 4 →
        ∃ hb : (z.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times,
          (R.conjugate.probability s : Measure (R.flow.Slice s))
            {y | (⟨s, y⟩ : R.flow.SpaceTime) ∈
              R.flow.parabolicNeighborhood z r (r ^ 2) (r ^ 2) hb} ≤
            ENNReal.ofReal (RicciFlow.Bamler.Volume.transportSliceKernelMassConstant
              (Module.finrank ℝ E) (Y + (Module.finrank ℝ E : ℝ) / 2 * Real.log (max 1 (u ^ 2)))
              (-u) (u - a) (-v / 2) 3 2 3 1 * (r : ℝ) ^ Module.finrank ℝ E) :=
    apply_of_family_eq (exists_unitParabolicNeighborhood_mass_bound_at_every_limit_point
    (M := fun k => (Z k).M) (D := D) S (fun _ => ordConnected_Icc)
    (fun k => by simp [D, RealTimeInterval.closed])
    (fun k => (Z k).shift_isRicciFlowOn) (K := fun k => (Z k).shiftKernel)
    (fun k => (Z k).shift_isEvolvingHeatKernelOn) (T := 0)
    (Y := Y + (Module.finrank ℝ E : ℝ) / 2 * Real.log (max 1 (u ^ 2)))
    (L := -u) (δ := u - a) (m := -v)
    (fun k => (Z k).isGreatest_slab)
    (fun k => Icc_subset_Icc ((hZ k).trans (min_le_left _ _)) le_rfl) huv (sub_pos.2 hau)
    le_rfl (by linarith) (by linarith) (by linarith) hσ (fun k => (Z k).p)
    (fun k => (Z k).shift_entropy_ge_scale_of_start (by linarith)
      ((hZ k).trans (min_le_right _ _)))
    (𝓐 := Iic (0 : ℝ)) (J := ∅) R) (varyingReindex C (fun k => k + N)) hconv'
    (fun o => by cases o <;> rfl)
  refine ⟨max (RicciFlow.Bamler.Volume.transportSliceKernelMassConstant
    (Module.finrank ℝ E) (Y + (Module.finrank ℝ E : ℝ) / 2 * Real.log (max 1 (u ^ 2)))
    (-u) (u - a) (-v / 2) 3 2 3 1) 1, lt_max_of_lt_right one_pos, ?_⟩
  intro z hz s hs r hr
  obtain ⟨hb, hle⟩ := key ordConnected_Iic (by rw [hRt]; exact ordConnected_Iic)
    (by rw [hRt]; exact mem_Iic.2 (by linarith)) (hRb ∅ (empty_subset _)).concentrated
    ⟨0, by rw [hRt]; exact mem_Iic.2 le_rfl⟩ hv z hz s hs r hr
  refine ⟨hb, hle.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- **Theorem 15.28(b), every time, from (a)** (l.5017): `Thm1528NullEveryOfCoverStatement`. -/
theorem thm1528NullEveryOfCover {n Δ : ℕ} : Thm1528NullEveryOfCoverStatement.{u} E n Δ := by
  intro hcov _ hn hΔ h3 Y Z hlim φ R C hZ a M hlt hS rad hrad t ht
  classical
  have hmem : ∀ x : ℝ, x ≤ 0 → x ∈ R.times := fun x hx => (Set.ext_iff.mp hZ.2.1 x).2 hx
  have hΔ3 : (3 : ℝ) ≤ Δ := by exact_mod_cast h3
  have hI : OrdConnected R.times := by rw [hZ.2.1]; exact ordConnected_Iic
  obtain ⟨x0⟩ := nonempty_of_isProbabilityMeasure
    (R.conjugate.probability ⟨0, hmem 0 le_rfl⟩ : Measure (R.flow.Slice ⟨0, hmem 0 le_rfl⟩))
  let x₀ : R.flow.SpaceTime := ⟨⟨0, hmem 0 le_rfl⟩, x0⟩
  have hx₀ : (x₀.time : ℝ) = 0 := rfl
  obtain ⟨Tm, hTm⟩ : ∃ Tm : ℝ≥0, (Tm : ℝ) = -((a + (t : ℝ)) / 2) :=
    ⟨Real.toNNReal _, Real.coe_toNNReal _ (by linarith [ht.1, ht.2])⟩
  have hbase : (x₀.time : ℝ) - Tm ∈ R.times := hmem _ (by rw [hx₀]; linarith [Tm.coe_nonneg])
  have haT : a < -(Tm : ℝ) := by rw [hTm]; linarith [ht.1]
  have hconc : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated
  let U : ℕ → Set R.flow.SpaceTime := fun A =>
    R.flow.parabolicNeighborhood x₀ (A : ℝ≥0) Tm 0 hbase
  let ρ : R.flow.SpaceTime → ℝ≥0∞ := fun z => if z ∈ thm1528Star rad a then 0 else ⊤
  have hρle : ∀ (z : R.flow.SpaceTime) (r : ℝ≥0),
      ρ z ≤ (r : ℝ≥0∞) ↔ z ∈ thm1528Star rad a := by
    intro z r
    by_cases hz : z ∈ thm1528Star rad a <;> simp [ρ, hz]
  have hρ0 : ∀ z : R.flow.SpaceTime, ρ z = 0 ↔ z ∈ thm1528Star rad a := by
    intro z
    by_cases hz : z ∈ thm1528Star rad a <;> simp [ρ, hz]
  have hη : 0 < ((Δ : ℝ) - 2) / 2 := by linarith
  obtain ⟨Cm, hCm, hm⟩ := limitRowPoleParabolicMass hlim hZ (a := -(Tm : ℝ) - 1)
    (u := (t : ℝ)) (v := (t : ℝ)) (σ := 1) (by rw [hTm]; linarith [ht.1]) le_rfl ht.2
    one_pos
  have hpiece : ∀ A : ℕ, (R.conjugate.probability t : Measure (R.flow.Slice t))
      {y | (⟨t, y⟩ : R.flow.SpaceTime) ∈ U A ∧ ρ (⟨t, y⟩ : R.flow.SpaceTime) = 0} = 0 := by
    intro A
    obtain ⟨rb, Cs, hrb, hCs, hc⟩ := hcov hn hΔ Y (A : ℝ≥0) Tm (((Δ : ℝ) - 2) / 2) hη
    have hUt : ∀ z ∈ U A, -(Tm : ℝ) - 1 + 1 ≤ (z.time : ℝ) := by
      intro z hz
      obtain ⟨hzl, -, -⟩ := hz
      have : (x₀.time : ℝ) - Tm ≤ (z.time : ℝ) := hzl
      rw [hx₀] at this
      linarith
    refine (radius_zero_local_nullity_of_sublevel_covers R.flow R.conjugate (n := n) (Δ := Δ)
      (u := (t : ℝ)) (v := (t : ℝ)) hI (hmem _ (by linarith [Tm.coe_nonneg])) one_pos hrb hCs
      hCm hη (by linarith) ρ (U A) ?_ hUt ?_).2 (by linarith) t ⟨le_rfl, le_rfl⟩
    · intro q hq s hs r hr
      obtain ⟨hb, hle⟩ := hm q (hUt q hq) s hs r hr
      exact ⟨hb, by rwa [hn] at hle⟩
    · intro r hr
      obtain ⟨c, hcsub, hcard, hcov'⟩ :=
        hc Z hlim φ R C hZ a M hlt hS rad hrad haT x₀ hx₀ hbase r hr
      refine ⟨c, ?_, hcard, ?_⟩
      · intro q hq
        obtain ⟨⟨-, hqstar⟩, hqP⟩ := hcsub hq
        exact ⟨hqP, (hρle q r).2 hqstar⟩
      · intro z hz hzr
        exact hcov' z ⟨(hρle z r).1 hzr, hz⟩
  have hnull : (R.conjugate.probability t : Measure (R.flow.Slice t))
      {x | (⟨t, x⟩ : R.flow.SpaceTime) ∈ thm1528Star rad a} = 0 := by
    refine measure_mono_null (t := ⋃ A, {y | (⟨t, y⟩ : R.flow.SpaceTime) ∈ U A ∧
        ρ (⟨t, y⟩ : R.flow.SpaceTime) = 0}) ?_ (measure_iUnion_null hpiece)
    intro x hx
    have hy : (⟨(x₀.time : ℝ) - Tm, hbase⟩ : R.times) ≤ t := by
      change (x₀.time : ℝ) - Tm ≤ (t : ℝ)
      rw [hx₀, hTm]
      linarith [ht.1]
    have hfin := kernelProbability_wassersteinOnePrimal_ne_top R.flow hconc
      ⟨(x₀.time : ℝ) - Tm, hbase⟩ x₀.time t (sub_le_self _ Tm.coe_nonneg) hy x₀.point x
    obtain ⟨A, hA⟩ := exists_nat_gt (wassersteinOnePrimal
      (R.flow.kernelProbability ⟨(x₀.time : ℝ) - Tm, hbase⟩ x₀.time
        (sub_le_self _ Tm.coe_nonneg) x₀.point)
      (R.flow.kernelProbability ⟨(x₀.time : ℝ) - Tm, hbase⟩ t hy x)).toReal
    have hlt' : wassersteinOnePrimal
        (R.flow.kernelProbability ⟨(x₀.time : ℝ) - Tm, hbase⟩ x₀.time
          (sub_le_self _ Tm.coe_nonneg) x₀.point)
        (R.flow.kernelProbability ⟨(x₀.time : ℝ) - Tm, hbase⟩ t hy x) < (A : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).2 hA
    refine mem_iUnion.2 ⟨A, ⟨hy, ?_, ?_⟩, (hρ0 _).2 hx⟩
    · change (t : ℝ) ≤ (x₀.time : ℝ) + ((0 : ℝ≥0) : ℝ)
      rw [hx₀]
      simp only [NNReal.coe_zero, add_zero]
      exact ht.2.le
    · exact_mod_cast hlt'
  have hts : t < (⟨0, hmem 0 le_rfl⟩ : R.times) := by
    change (t : ℝ) < 0
    exact ht.2
  exact (ConjugateHeatFlow.measure_eq_zero_iff_isMeasureZeroSubset R.conjugate hts _).1 hnull

end RicciFlow.Bamler.Structure
