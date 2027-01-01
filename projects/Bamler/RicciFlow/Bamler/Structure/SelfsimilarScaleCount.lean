/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarForward
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Combinatorics.MonotoneWindows
import RicciFlow.Analysis.SpecialFunctions.GeometricWindow

/-! # Uniformly few nonselfsimilar geometric scales

Bamler III, proof of `Prop_Quantitative_Strat_preliminary`:
actual Nash entropy supplies the bad-scale count. Overlapping entropy
windows cost their width, not the number of scales. The first window
of scales is counted separately, so only the original radius must lie
in the physical kernel slab.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- A bound uniform in the flow, pole, radius and number of scales.
It depends only on dimension, the original entropy lower bound,
the selfsimilarity tolerance and the geometric contraction factor. -/
def selfsimilarBadScaleBound (n : ℕ) (Y ε σ : ℝ) : ℕ :=
  let η := nashSelfsimilarThreshold n Y ε
  let h := geometricWindowLength σ η
  h + Nat.floor ((2 * (h : ℝ)) * Y / η)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

open Classical in
/-- Among any finite initial segment of geometric radii, only uniformly
many fail actual epsilon-selfsimilarity. There is no entropy-drop,
bad-scale-count or auxiliary geometric assumption in the input. -/
theorem card_not_selfsimilar_geometric_scales_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T ε r Y σ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (ha : a ≤ T - r ^ 2) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (p : M)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p) (m : ℕ) :
    ((Finset.range m).filter (fun j => ¬ IsAlmostSelfsimilar S K T ε (σ ^ j * r) p)).card ≤
      selfsimilarBadScaleBound (Module.finrank ℝ E) Y ε σ := by
  let η := nashSelfsimilarThreshold (Module.finrank ℝ E) Y ε
  let h := geometricWindowLength σ η
  let τ (j : ℕ) := (σ ^ j * r) ^ 2
  let F (j : ℕ) := pointedNashEntropy S.base.metric K (T - τ j) T p
  let P (j : ℕ) := ¬ IsAlmostSelfsimilar S K T ε (σ ^ j * r) p
  have hη : 0 < η := nashSelfsimilarThreshold_pos _ Y hε.1
  have hηε : η ≤ ε := (min_le_left _ _).trans
    (div_le_self hε.1.le (by have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E); linarith))
  have hηone : η ≤ 1 := hηε.trans hε.2.le
  have hpow : (σ ^ h) ^ 2 ≤ η := by
    have hs : σ ^ h ≤ 1 := pow_le_one₀ hσ.1.le hσ.2.le
    have hs0 : 0 ≤ σ ^ h := pow_nonneg hσ.1.le _
    have hηpow := pow_geometricWindowLength_le hσ hη
    change σ ^ h ≤ η at hηpow
    nlinarith only [hs, hs0, hηpow]
  have hτpos (j : ℕ) : 0 < τ j := sq_pos_of_pos (mul_pos (pow_pos hσ.1 _) hr)
  have hτanti : Antitone τ := by
    intro i j hij
    exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hσ.1.le _) hr.le)
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hσ.1.le hσ.2.le hij) hr.le) 2
  have hτbound (j : ℕ) : τ j ≤ r ^ 2 := by
    simpa only [τ, pow_zero, one_mul] using hτanti (Nat.zero_le j)
  have hτdomain (j : ℕ) : τ j ∈ Ioc (0 : ℝ) (T - a) :=
    ⟨hτpos j, (hτbound j).trans (by linarith only [ha])⟩
  have hN := pointedNashEntropy_antitoneOn_scale S hS hK hg hTb hflow hcarrier
    (Nat.pos_of_ne_zero (NeZero.ne _)) p
  have hFmono : Monotone F := fun i j hij => hN (hτdomain j) (hτdomain i) (hτanti hij)
  have hF0 : -Y ≤ F 0 := by simpa only [F, τ, pow_zero, one_mul] using hanchor
  have hFhi (j : ℕ) : F j ≤ 0 :=
    pointedNashEntropy_nonpos S hS hK hg hTb hflow hcarrier (hτdomain j) p
  have hshift (j l : ℕ) : τ (j + l) = τ j * (σ ^ l) ^ 2 := by
    dsimp only [τ]
    rw [pow_add]
    ring
  have hbad (j : ℕ) (hj : P (j + h)) : η ≤ F (j + 2 * h) - F j := by
    let ρ := σ ^ (j + h) * r
    have hρ : 0 < ρ := mul_pos (pow_pos hσ.1 _) hr
    have hρsq : ρ ^ 2 = τ (j + h) := rfl
    have hout : η⁻¹ * ρ ^ 2 ≤ τ j := by
      apply (inv_mul_le_iff₀' hη).mpr
      rw [hρsq, hshift]
      exact mul_le_mul_of_nonneg_left hpow (hτpos j).le
    have hin : τ (j + 2 * h) ≤ η * ρ ^ 2 := by
      rw [show j + 2 * h = (j + h) + h by omega, hshift, hρsq]
      exact (mul_le_mul_of_nonneg_left hpow (hτpos (j + h)).le).trans_eq (mul_comm _ _)
    have houter : η⁻¹ * ρ ^ 2 ∈ Ioc (0 : ℝ) (T - a) :=
      ⟨mul_pos (inv_pos.mpr hη) (sq_pos_of_pos hρ), hout.trans (hτdomain j).2⟩
    have hinner : η * ρ ^ 2 ∈ Ioc (0 : ℝ) (T - a) :=
      ⟨mul_pos hη (sq_pos_of_pos hρ),
        (mul_le_of_le_one_left (sq_nonneg ρ) hηone).trans (hτdomain (j + h)).2⟩
    have hlocalanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - ρ ^ 2) T p :=
      hanchor.trans (hN (hτdomain (j + h)) (by simpa only [τ, pow_zero, one_mul] using hτdomain 0)
        (hτbound (j + h)))
    have hd : η < pointedNashEntropy S.base.metric K (T - η * ρ ^ 2) T p -
        pointedNashEntropy S.base.metric K (T - η⁻¹ * ρ ^ 2) T p := by
      by_contra hh
      apply hj
      apply isAlmostSelfsimilar_of_nash_drop S hS hK hg hTb hflow hcarrier
        (by dsimp only [splittingStart]; linarith only [houter.2]) hη hε hρ le_rfl p hlocalanchor
      linarith only [le_of_not_gt hh]
    have hleft := hN houter (hτdomain j) hout
    have hright := hN (hτdomain (j + 2 * h)) hinner hin
    exact hd.le.trans (sub_le_sub hright hleft)
  have hcount := Finset.card_filter_range_le_of_monotone_window F m (2 * h)
    hFmono hF0 hFhi hη (fun j => P (j + h)) hbad
  have hall := Finset.card_filter_range_le_prefix_add_shift P m h
  have hh := hall.trans (Nat.add_le_add_left hcount h)
  simpa only [selfsimilarBadScaleBound, Nat.cast_mul, Nat.cast_ofNat, sub_neg_eq_add, zero_add]
    using hh

end RicciFlow.Bamler.Structure
