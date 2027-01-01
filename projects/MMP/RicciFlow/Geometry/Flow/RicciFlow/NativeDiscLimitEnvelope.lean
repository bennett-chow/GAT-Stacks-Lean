/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCurrentPositive

/-! # Least upper semicontinuous terminal extension -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- A common upper speed after one positive restart makes
the pointwise left limit upper semicontinuous on the dense
open. Take the least upper semicontinuous extension. -/
def nativeDiscLimitEnvelopeContract : Prop :=
  ∀ {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y)
    (s T B C : ℝ) (f v : ℝ → Ω → ℝ) (φ : Ω → ℝ),
    Dense (Ω : Set Y) → s < T → (∀ t, Continuous (f t)) →
    (∀ t ∈ Ioo s T, ∀ x, HasDerivAt (fun r => f r x) (v t x) t) →
    (∀ t ∈ Ioo s T, ∀ x, |f t x| ≤ B ∧ v t x ≤ C) →
    (∀ x, Tendsto (fun t => f t x) (𝓝[<] T) (𝓝 (φ x))) →
    let P := Function.extend (Subtype.val : Ω → Y) φ (0 : Y → ℝ)
    let H := fun y => limsup P (𝓝[↑Ω] y)
    UpperSemicontinuous H ∧ (∀ y, |H y| ≤ B) ∧ (∀ x : Ω, H x = φ x) ∧
    (∀ y, ∀ b < H y, ∃ᶠ z in 𝓝 y, b < H z ∧ z ∈ Ω) ∧
    ∀ G : Y → ℝ, UpperSemicontinuous G → (∀ x : Ω, φ x ≤ G x) → H ≤ G

private lemma upper_clock {X : Type*} [TopologicalSpace X]
    (s T C : ℝ) (f v : ℝ → X → ℝ) (φ : X → ℝ) (hs : s < T)
    (hf : ∀ t, Continuous (f t))
    (hd : ∀ t ∈ Ioo s T, ∀ x, HasDerivAt (fun r => f r x) (v t x) t)
    (hv : ∀ t ∈ Ioo s T, ∀ x, v t x ≤ C)
    (hl : ∀ x, Tendsto (fun t => f t x) (𝓝[<] T) (𝓝 (φ x))) :
    UpperSemicontinuous φ := by
  let g := fun t x => f t x - C * t + C * T
  have ha (x : X) : AntitoneOn (fun t => g t x) (Ioo s T) := by
    have h (t) (ht : t ∈ Ioo s T) :
        HasDerivAt (fun r => g r x) (v t x - C) t := by
      have h := ((hd t ht x).sub ((hasDerivAt_id' t).const_mul C)).add_const (C * T)
      rw [mul_one] at h
      exact h
    exact antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => v t x - C)
      (convex_Ioo _ _) (fun t ht => (h t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => sub_nonpos.mpr (hv t (interior_subset ht) x))
  have hi : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hg (x : X) : Tendsto (fun t => g t x) (𝓝[<] T) (𝓝 (φ x)) := by
    simpa only [sub_add_cancel] using ((hl x).sub (hi.const_mul C)).add_const (C * T)
  intro x b hb
  obtain ⟨t, ht, hlt⟩ := ((show ∀ᶠ t in 𝓝[<] T, t ∈ Ioo s T from Ioo_mem_nhdsLT hs).and
    ((hg x).eventually (gt_mem_nhds hb))).exists
  have hc : Continuous (g t) := ((hf t).sub continuous_const).add continuous_const
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hlt)] with y hy
  refine lt_of_le_of_lt (le_of_tendsto (hg y) ?_) hy
  filter_upwards [Ioo_mem_nhdsLT ht.2] with r hr
  exact ha y ht ⟨ht.1.trans hr.1, hr.2⟩ hr.1.le

/-- Subtract a common linear slope to get upper semicontinuity
on the regular locus. At its boundary use only regular points,
so any initial convention off the open is irrelevant. -/
theorem native_disc_limit_envelope : nativeDiscLimitEnvelopeContract := by
  intro Y _ Ω s T B C f v φ hd hs hf hv hb hl P H
  have hφ := upper_clock s T C f v φ hs hf hv (fun t ht x => (hb t ht x).2) hl
  have he (x : Ω) : P x = φ x := Subtype.val_injective.extend_apply _ _ x
  have hB (y : Y) (hy : y ∈ Ω) : |P y| ≤ B := by
    let x : Ω := ⟨y, hy⟩
    change |P (x : Y)| ≤ B
    rw [he]
    exact le_of_tendsto (hl x).abs (eventually_of_mem (Ioo_mem_nhdsLT hs)
      fun t ht => (hb t ht x).1)
  have hn (y : Y) : NeBot (𝓝[↑Ω] y) := mem_closure_iff_nhdsWithin_neBot.mp (hd y)
  have hu (y : Y) : ∀ᶠ z in 𝓝[↑Ω] y, P z ≤ B :=
    eventually_mem_nhdsWithin.mono fun z hz => (abs_le.mp (hB z hz)).2
  have hd' (y : Y) : ∀ᶠ z in 𝓝[↑Ω] y, -B ≤ P z :=
    eventually_mem_nhdsWithin.mono fun z hz => (abs_le.mp (hB z hz)).1
  have hsup (y) := isBoundedUnder_of_eventually_le (hu y)
  have hinf (y) := isCoboundedUnder_le_of_eventually_le _ (hd' y)
  have heq (x : Ω) : H x = φ x := by
    apply le_antisymm
    · apply (limsup_le_iff (hinf x) (hsup x)).mpr
      intro b h
      rw [← map_nhds_subtype_val x, eventually_map]
      exact (hφ x b h).mono fun z hz => (he z).trans_lt hz
    apply le_limsup_of_le (hsup x)
    intro b hb'
    exact (he x).symm.trans_le (hb'.self_of_nhdsWithin x.property)
  refine ⟨?_, ?_, heq, ?_, ?_⟩
  · intro y b hb'
    obtain ⟨c, h₁, h₂⟩ := exists_between hb'
    have hh : ∀ᶠ z in 𝓝[↑Ω] y, P z < c := eventually_lt_of_limsup_lt h₁ (hsup y)
    filter_upwards [eventually_nhds_nhdsWithin.mpr hh] with z hz
    exact lt_of_le_of_lt (limsup_le_of_le (hinf z) (hz.mono fun _ h => h.le)) h₂
  · intro y
    refine abs_le.mpr ⟨?_, limsup_le_of_le (hinf y) (hu y)⟩
    exact le_limsup_of_frequently_le (hd' y).frequently (hsup y)
  · intro y b hb'
    refine (frequently_nhdsWithin_iff.mp (frequently_lt_of_lt_limsup (hinf y) hb')).mono ?_
    rintro z ⟨hz, hz'⟩
    let x : Ω := ⟨z, hz'⟩
    exact ⟨hz.trans_eq ((he x).trans (heq x).symm), hz'⟩
  intro G hG h₁ y
  apply (limsup_le_iff (hinf y) (hsup y)).mpr
  intro b hb'
  filter_upwards [eventually_mem_nhdsWithin, (hG y b hb').filter_mono nhdsWithin_le_nhds]
    with z hz ht
  let x : Ω := ⟨z, hz⟩
  exact (he x).trans_lt ((h₁ x).trans_lt ht)

end DifferentialGeometry.PDE.RicciFlow
end
