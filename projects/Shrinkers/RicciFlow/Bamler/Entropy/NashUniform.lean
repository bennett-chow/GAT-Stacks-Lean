/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashAffine

/-!
# A universal entropy-normalized heat-kernel bound

The actual compact kernel supplies a finite starting bound. The geometric
affine improvement applies to the finite real supremum of its normalized
values, eliminating that starting coefficient. The final coefficient is
defined before all geometric data and depends only on dimension and the
dimensionless original-slice scalar deficit.

This is the first, non-polynomial estimate in Bamler I, arXiv:2008.07093v3,
`Thm_HK_Linfty_bound`. The stronger polynomial scalar dependence is separate.
The geometric setting here is compact, connected, boundaryless and positive
dimensional; reconciliation with the source's ambient conventions is separate.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

/-- The coefficient in the source's signed scalar parameter is continuous
on the whole real line, including zero. -/
theorem continuous_entropy_kernel_coefficient {n : ℕ} (hn : 0 < n) :
    Continuous (fun u : ℝ => kernelBound n (max 0 (-u))) :=
  (continuousOn_kernelBound hn).comp_continuous
    (continuous_const.max continuous_id.neg) (fun u => le_max_left 0 (-u))

/-- A stronger scaled scalar lower bound can only decrease the selected
coefficient. -/
theorem entropy_kernel_coefficient_antitone {n : ℕ} (hn : 0 < n) :
    Antitone (fun u : ℝ => kernelBound n (max 0 (-u))) := by
  intro u v huv
  exact kernelBound_monotoneOn hn
    (show max 0 (-v) ∈ Ici (0 : ℝ) from le_max_left 0 (-v))
    (show max 0 (-u) ∈ Ici (0 : ℝ) from le_max_left 0 (-u))
    (max_le_max le_rfl (neg_le_neg huv))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- One explicit dimension/scalar coefficient bounds all shorter times and
both poles. No preliminary kernel bound or analytic conclusion is input. -/
theorem kernel_normalized_le_universal
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (κ : ℝ) (hκ : 0 ≤ κ) (hdeficit : -Rmin * (T - s) ≤ κ) :
    ∀ t ∈ Ioc s T, ∀ x w : M,
      (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (pointedNashEntropy S.family.metric K s t x) * |K x t w s| ≤
      kernelBound (Module.finrank ℝ E) κ := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  have hab : a < b := (has.trans_lt hsT).trans_le hTb
  obtain ⟨C, _, hC⟩ :=
    exists_entropy_normalized_kernel_bound S hS hK hab hg hflow hcarrier
  let P := {q : ℝ // q ∈ Ioc s T} × M × M
  let F : P → ℝ := fun p =>
    (p.1.val - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (pointedNashEntropy S.family.metric K s p.1.val p.2.1) *
        |K p.2.1 p.1.val p.2.2 s|
  let x₀ : M := Classical.arbitrary M
  let p₀ : P := (⟨T, hsT, le_rfl⟩, x₀, x₀)
  have hne : (Set.range F).Nonempty := ⟨F p₀, ⟨p₀, rfl⟩⟩
  have hbdd : BddAbove (Set.range F) := by
    refine ⟨C, ?_⟩
    rintro v ⟨p, rfl⟩
    exact hC s p.1.val has p.1.property.1 (p.1.property.2.trans hTb) p.2.1 p.2.2
  let Z := sSup (Set.range F)
  have hZ : 0 ≤ Z := by
    have hF : 0 ≤ F p₀ := by
      dsimp only [F, p₀]
      exact mul_nonneg
        (mul_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hsT) _).le (Real.exp_pos _).le)
        (abs_nonneg _)
    exact hF.trans (le_csSup hbdd ⟨p₀, rfl⟩)
  have hbootstrap (q : ℝ) (hq : q ∈ Ioc s T) (x w : M) :
      (q - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (pointedNashEntropy S.family.metric K s q x) * |K x q w s| ≤ Z :=
    le_csSup hbdd ⟨(⟨q, hq⟩, x, w), rfl⟩
  have himprove := kernel_normalized_affine_improvement S hS hK hg hflow hcarrier
    has hsT hTb hn Rmin hR κ hκ hdeficit hZ hbootstrap
  have hsup : Z ≤ kernelBound (Module.finrank ℝ E) κ / 2 + Z / 2 := by
    apply csSup_le hne
    rintro v ⟨p, rfl⟩
    exact himprove p.1.val p.1.property p.2.1 p.2.2
  have hZfinal : Z ≤ kernelBound (Module.finrank ℝ E) κ := by linarith only [hsup]
  intro t ht x w
  exact (hbootstrap t ht x w).trans hZfinal

/-- The entropy-normalized kernel upper bound, using the initial scalar
bound at the original reference time. The coefficient is explicitly a
function of dimension and scaled scalar deficit alone. -/
theorem kernel_le_entropy_normalized
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) (x w : M) :
    K x t w s ≤
      kernelBound (Module.finrank ℝ E) (max 0 (-Rmin * (t - s))) /
        (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-pointedNashEntropy S.family.metric K s t x) := by
  have h := kernel_normalized_le_universal S hS hK hg hflow hcarrier
    has hst htb hn Rmin hR (max 0 (-Rmin * (t - s)))
      (le_max_left _ _) (le_max_right _ _) t ⟨hst, le_rfl⟩ x w
  rw [abs_of_pos (hK.positive s t has hst htb x w)] at h
  have hpos : 0 < (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (pointedNashEntropy S.family.metric K s t x) :=
    mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hst) _) (Real.exp_pos _)
  have hd : K x t w s ≤
      kernelBound (Module.finrank ℝ E) (max 0 (-Rmin * (t - s))) /
        ((t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (pointedNashEntropy S.family.metric K s t x)) :=
    (le_div_iff₀ hpos).mpr (by simpa only [mul_comm] using h)
  calc
    K x t w s ≤ kernelBound (Module.finrank ℝ E) (max 0 (-Rmin * (t - s))) /
      ((t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (pointedNashEntropy S.family.metric K s t x)) := hd
    _ = _ := by rw [Real.exp_neg]; ring

/-- The first bound in `Thm_HK_Linfty_bound` with the source's scalar lower
bound on the whole slab. The explicit coefficient is independent of the
metric, total volume, collapsedness, and both poles. -/
theorem kernel_le_entropy_normalized_of_scalar_lower_slab
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ q ∈ Icc s t, ∀ y, Rmin ≤ metricScalarAt (S.family.metric q) y)
    (x w : M) :
    K x t w s ≤
      kernelBound (Module.finrank ℝ E) (max 0 (-Rmin * (t - s))) /
        (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-pointedNashEntropy S.family.metric K s t x) :=
  kernel_le_entropy_normalized S hS hK hg hflow hcarrier has hst htb hn Rmin
    (hR s ⟨le_rfl, hst.le⟩) x w

end RicciFlow.Bamler.Entropy
