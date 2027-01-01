import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.EnhancedProfileDefsC11E
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SeedsKL84Sub86DoublingFinal_O16
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic

/-!
# Backward scalar comparison above a curvature threshold
A Ricci-flow worldline carries a quadratic time-derivative estimate at high
scalar curvature. The following first-return argument does not need a derivative
bound at lower curvature. It also records the sharp comparison envelope.
This standalone download instantiates it on the incoming and final slabs of the
geometrization paper dependency, qinz1yang/differential-geometry at
bafefb7ce5ce7e40417641d67e6e95727b7bba1f (Lean 4.35.0-rc3).
-/

set_option autoImplicit false

open Set

namespace RicciFlow.Book.ScalarBarrier

/-- Until the first return to the terminal upper level, the inverse scalar is
C-Lipschitz in the relevant direction. Values below that level need no derivative estimate. -/
theorem inverse_drop_to_terminal_level {f : ℝ → ℝ} {a b s M C : ℝ}
    (hM : 0 < M) (hC : 0 ≤ C) (hs : s ∈ Icc a b) (hstart : M < f s)
    (hcont : ContinuousOn f (Icc a b)) (hterminal : f b ≤ M)
    (hhigh : ∀ t ∈ Ioo a b, M < f t →
      DifferentiableAt ℝ f t ∧ |deriv f t| ≤ C * (f t)^2) :
    M⁻¹ - (f s)⁻¹ ≤ C * (b - s) := by
  have hsb : Icc s b ⊆ Icc a b := Icc_subset_Icc hs.1 le_rfl
  let low := Icc s b ∩ f ⁻¹' Iic M
  have hcompact : IsCompact low :=
    (hcont.mono hsb).lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc M
  obtain ⟨u, hu⟩ := hcompact.exists_isLeast (show low.Nonempty from ⟨b, ⟨⟨hs.2, le_rfl⟩, hterminal⟩⟩)
  have hub : u ∈ Icc s b := hu.1.1
  have hsu : s < u := lt_of_le_of_ne hub.1 (by
    intro heq
    exact (not_le.mpr hstart) (heq ▸ hu.1.2))
  have hbefore : ∀ t ∈ Ico s u, M < f t := by
    intro t ht
    by_contra! hlow
    exact (not_le.mpr ht.2) (hu.2 (show t ∈ low from ⟨⟨ht.1, ht.2.le.trans hub.2⟩, hlow⟩))
  have hsub : Icc s u ⊆ Icc a b := Icc_subset_Icc hs.1 hub.2
  have hlevel : f u = M := by
    obtain ⟨v, hv, hev⟩ := intermediate_value_Icc' hsu.le (hcont.mono hsub)
      (show M ∈ Icc (f u) (f s) from ⟨hu.1.2, hstart.le⟩)
    have huv := hu.2 (show v ∈ low from ⟨⟨hv.1, hv.2.trans hub.2⟩, hev.le⟩)
    simpa [le_antisymm hv.2 huv] using hev
  have hpos : ∀ t ∈ Icc s u, 0 < f t := by
    intro t ht
    rcases ht.2.eq_or_lt with he | hlt
    · simpa [he, hlevel] using hM
    · exact hM.trans (hbefore t ⟨ht.1, hlt⟩)
  have hder (t : ℝ) (ht : t ∈ Ioo s u) := hhigh t
    (show t ∈ Ioo a b from ⟨hs.1.trans_lt ht.1, ht.2.trans_le hub.2⟩)
    (hbefore t ⟨ht.1.le, ht.2⟩)
  obtain ⟨z, hz, heq⟩ := exists_hasDerivAt_eq_slope (fun t => (f t)⁻¹)
    (fun t => -deriv f t / (f t)^2) hsu
    ((hcont.mono hsub).inv₀ (fun t ht => (hpos t ht).ne'))
    (fun t ht => (hder t ht).1.hasDerivAt.inv (hpos t ⟨ht.1.le, ht.2.le⟩).ne')
  have hCz : -deriv f z / (f z)^2 ≤ C := by
    rw [div_le_iff₀ (sq_pos_of_pos (hpos z ⟨hz.1.le, hz.2.le⟩))]
    exact (neg_le_abs _).trans (hder z hz).2
  rw [heq, hlevel, div_le_iff₀ (sub_pos.mpr hsu)] at hCz
  exact hCz.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hub.2 _) hC)

/-- If the terminal scalar is at most M, the earlier scalar lies below the
quadratic comparison solution. This applies across arbitrarily many returns
below M within a smooth time slab. -/
theorem backward_envelope {f : ℝ → ℝ} {a b s M C : ℝ}
    (hM : 0 < M) (hC : 0 ≤ C) (hs : s ∈ Icc a b)
    (hcont : ContinuousOn f (Icc a b)) (hterminal : f b ≤ M)
    (hhigh : ∀ t ∈ Ioo a b, M < f t →
      DifferentiableAt ℝ f t ∧ |deriv f t| ≤ C * (f t)^2)
    (hwindow : 0 < 1 - C*M*(b-s)) :
    f s ≤ M / (1 - C*M*(b-s)) := by
  rw [le_div_iff₀ hwindow]
  have htime : 0 ≤ C*M*(b-s) := mul_nonneg (mul_nonneg hC hM.le) (sub_nonneg.mpr hs.2)
  by_cases hlow : f s ≤ M
  · exact (mul_le_mul_of_nonneg_right hlow hwindow.le).trans (by nlinarith [mul_nonneg hM.le htime])
  have hhighStart := lt_of_not_ge hlow
  have hfs := hM.trans hhighStart
  have hinv := inverse_drop_to_terminal_level hM hC hs hhighStart hcont hterminal hhigh
  have hmul := mul_le_mul_of_nonneg_right hinv (mul_nonneg hM.le hfs.le)
  have he : (M⁻¹ - (f s)⁻¹) * (M*f s) = f s - M := by field_simp
  rw [he] at hmul
  nlinarith

/-- In particular, a backward time with C M Δt ≤ 1/2 at most doubles the bound.
This formulation also includes C = 0. -/
theorem backward_doubling {f : ℝ → ℝ} {a b s M C : ℝ}
    (hM : 0 < M) (hC : 0 ≤ C) (hs : s ∈ Icc a b)
    (hcont : ContinuousOn f (Icc a b)) (hterminal : f b ≤ M)
    (hhigh : ∀ t ∈ Ioo a b, M < f t →
      DifferentiableAt ℝ f t ∧ |deriv f t| ≤ C * (f t)^2)
    (hwindow : C*M*(b-s) ≤ 1/2) : f s ≤ 2*M := by
  have hpos : 0 < 1-C*M*(b-s) := by linarith
  refine (backward_envelope hM hC hs hcont hterminal hhigh hpos).trans ?_
  rw [div_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_right hwindow hM.le]

end RicciFlow.Book.ScalarBarrier

namespace RicciFlow.Book.ScalarBarrier

open Set DifferentialGeometry DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.LongTime
open scoped NNReal

universe u

private theorem envelope_of_canonical_time_bound {f θ : ℝ → ℝ} {a b s M : ℝ} {C : ℝ≥0}
    (hM : 0 < M) (hs : s ∈ Icc a b)
    (hdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (hcut : ∀ t ∈ Ioo a b, θ t ≤ M)
    (hcanon : ∀ t ∈ Ioo a b, θ t < f t → |derivWithin f (Iic t) t| ≤ C * (f t)^2)
    (hterminal : f b ≤ M) (hwindow : 0 < 1-(C:ℝ)*M*(b-s)) :
    f s ≤ M/(1-(C:ℝ)*M*(b-s)) := by
  refine backward_envelope hM C.coe_nonneg hs
    (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt) hterminal ?_ hwindow
  intro t ht hhigh
  have hd := hdiff t ⟨ht.1.le, ht.2.le⟩
  have h := hcanon t ht ((hcut t ht).trans_lt hhigh)
  rw [hd.derivWithin (uniqueDiffWithinAt_Iic t)] at h
  exact ⟨hd, h⟩

/-- On the incoming smooth slab of an actual event, the enhanced flow supplies
the high-curvature bound. An upper bound for the canonical-neighborhood
threshold and the terminal scalar value suffice for the sharp backward envelope. -/
theorem incoming_worldline_envelope {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ} (E : Ch11.EnhancedSurgeryProfile_C11E F δ)
    (n : ℕ) (i : Fin (F.tower.history n).eventCount)
    (y : ((F.tower.history n).stage i.castSucc).Carrier)
    {a b s M : ℝ} (hM : 0 < M) (hs : s ∈ Icc a b)
    (hslab : Icc a b ⊆ Ioo ((F.tower.history n).time i.castSucc) ((F.tower.history n).time i.succ))
    (hcan : ∀ t ∈ Ioo a b, (E.toAnalyticSurgeryProfile.parameters.neckRadius t^2)⁻¹ ≤ M)
    (hterminal : ((F.tower.history n).toHistory.event i).incoming.flow.scalar b y ≤ M)
    (hwindow : 0 < 1-(E.Ctime:ℝ)*M*(b-s)) :
    ((F.tower.history n).toHistory.event i).incoming.flow.scalar s y ≤
      M/(1-(E.Ctime:ℝ)*M*(b-s)) := by
  let G := ((F.tower.history n).toHistory.event i).incoming
  exact envelope_of_canonical_time_bound (f := fun t => G.flow.scalar t y) hM hs
    (fun t ht => (G.hasDerivAt_scalar_scalarEvolutionRate (hslab ht) y).differentiableAt) hcan
    (fun t ht => E.time_derivative.1 n i y t (hslab ⟨ht.1.le, ht.2.le⟩)) hterminal hwindow

/-- The same conclusion on a final smooth slab of any retained finite history.
There is no assumption on the scalar derivative at or below M. -/
theorem final_worldline_envelope {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : GC.Interface.RawSurgery P g} {δ : ℝ → ℝ} (E : Ch11.EnhancedSurgeryProfile_C11E F δ)
    (n : ℕ) (hlast : (F.tower.history n).time (Fin.last (F.tower.history n).eventCount) <
      (F.tower.history n).horizon)
    (y : ((F.tower.history n).stage (Fin.last (F.tower.history n).eventCount)).Carrier)
    {a b s M : ℝ} (hM : 0 < M) (hs : s ∈ Icc a b)
    (hslab : Icc a b ⊆ Ioo ((F.tower.history n).time (Fin.last (F.tower.history n).eventCount))
      (F.tower.history n).horizon)
    (hcan : ∀ t ∈ Ioo a b, (E.toAnalyticSurgeryProfile.parameters.neckRadius t^2)⁻¹ ≤ M)
    (hterminal : ((F.tower.history n).finalSlab hlast).flow.scalar b y ≤ M)
    (hwindow : 0 < 1-(E.Ctime:ℝ)*M*(b-s)) :
    ((F.tower.history n).finalSlab hlast).flow.scalar s y ≤
      M/(1-(E.Ctime:ℝ)*M*(b-s)) := by
  let G := (F.tower.history n).finalSlab hlast
  exact envelope_of_canonical_time_bound (f := fun t => G.flow.scalar t y) hM hs
    (fun t ht => DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.differentiableAt_scalar_time
      G.equation (hslab ht) y) hcan
    (fun t ht => E.time_derivative.2 n hlast y t (hslab ⟨ht.1.le, ht.2.le⟩)) hterminal hwindow

end RicciFlow.Book.ScalarBarrier
