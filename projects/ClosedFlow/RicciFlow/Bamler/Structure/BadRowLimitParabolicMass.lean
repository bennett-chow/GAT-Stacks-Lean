/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BadRowSingularNull
import RicciFlow.Bamler.Structure.AllCenterLimitParabolicMass
import RicciFlow.Bamler.MetricFlow.PairVaryingSubsequence
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Bamler.Entropy.NashScaling

/-! # Parabolic mass bounds on a bad-row limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_nu_Pstar_bound`
(lines 4668–4673), for the pole measure of an `𝔽`-limit of bad rows
(`eq_F_convergence_codim_2`, proof of `Prop_eps_reg_codim_2`).

* `CodimTwoBadRowGen.shift_entropy_ge_scale`: the translated row has Nash entropy at
  least `-(Y + (n/2) log max(1, w²))` at every scale `-w`, provided the slab reaches
  `w - 1`. For `-w ≤ 1` this is monotonicity in the scale; for `-w > 1` it is the
  two-scale comparison (`pointedNashEntropy_two_scale`) with the scalar lower bound
  `R ≥ -n/2` from the finite past (`scalar_lower_bound_from_finite_past`).
* `badRowLimitParabolicMassGen`: the child `BadRowLimitParabolicMassGen`. Discard a
  finite prefix so that every slab starts below `min a (u - 1)`
  (`shiftStart_tendsto_atBot`, `ConvergesWithinOnCompacts.varyingSubsequence`), view
  each translated slab as a solution on `RealTimeInterval.closed shiftStart 0`, and apply
  `exists_unitParabolicNeighborhood_mass_bound_at_every_limit_point`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology

universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {Y : ℝ}

namespace CodimTwoBadRowGen

private local instance (X : CodimTwoBadRowGen.{u} E n Y) : MeasurableSpace X.M := borel _
private local instance (X : CodimTwoBadRowGen.{u} E n Y) : BorelSpace X.M := ⟨rfl⟩

/-- The translated row has a Nash entropy lower bound at every scale `-w` reached by its
slab with one unit to spare. -/
theorem shift_entropy_ge_scale [NeZero (Module.finrank ℝ E)] (Z : CodimTwoBadRowGen.{u} E n Y)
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
        (fun x hx => Z.slab ⟨hx.1, by linarith [hx.2]⟩)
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

end CodimTwoBadRowGen

/-- A consumer of every correspondence of a family of pairs, with its convergence, can be fed
a correspondence of a pointwise equal family. -/
theorem apply_of_family_eq {domains : Option ℕ → Set ℝ}
    {P P' : ∀ o, MetricFlowPair.{u} (domains o)} {A J : Set ℝ} {Goal : Prop}
    (key : ∀ C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A,
      ConvergesWithinOnCompacts P C J → Goal)
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P' o).flow) A)
    (hc : ConvergesWithinOnCompacts P' C J) (h : ∀ o, P o = P' o) : Goal := by
  obtain rfl : P = P' := funext h
  exact key C hc

/-- **`Lem_nu_Pstar_bound` (lines 4668–4673) on bad-row limits**: the child
`BadRowLimitParabolicMassGen`. -/
theorem badRowLimitParabolicMassGen (n : ℕ) : BadRowLimitParabolicMassGen.{u} E n := by
  intro _ hdim Y X hlim φ R C hX a u v σ hau huv hv hσ
  obtain ⟨hφ, hRt, -, hRb, -, -, -, hconv⟩ := hX
  have hstart : Tendsto (fun k => (X (φ k)).shiftStart) atTop atBot :=
    (CodimTwoBadRowGen.shiftStart_tendsto_atBot X hlim).comp hφ.tendsto_atTop
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hstart.eventually (eventually_le_atBot (min a (u - 1))))
  let Z : ℕ → CodimTwoBadRowGen.{u} E n Y := fun k => X (φ (k + N))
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
    (fun k => (Z k).shift_entropy_ge_scale (by linarith) ((hZ k).trans (min_le_right _ _)))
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
  rw [hdim]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end RicciFlow.Bamler.Structure
