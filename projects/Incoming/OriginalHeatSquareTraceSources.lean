/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatSquareTrace
import OriginalForwardHeatMassSources

/-! # Recover the initial value on the same physical heat path -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- No smoothness or global uniform continuity of the initial datum is required. -/
def nativeHeatSquareContinuityContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ s T : ℝ, s < T → Ico s T ⊆ D.regular →
    ∀ (f : M → ℝ) (u : ℝ → C^∞⟮I, M; ℝ⟯), Continuous f →
    nativeInteriorHeat S s T u → nativeInitialSquare S s f u →
    (∀ b ∈ Ioo s T, ∃ C : ℝ, ∀ t ∈ Ioc s b, ∀ x, |u t x| ≤ C) →
    ∃ U, nativeContinuousHeat S s T U ∧ U s = f ∧ ∀ t ∈ Ioo s T, ∀ x, U t x = u t x

open DifferentialGeometry.Geometry.Connection
open private compact_trial_bounds from RicciFlow.Geometry.Flow.RicciFlow.NativeCompactTrials
variable {D : RealTimeInterval}
local notation "Sc" => C^∞⟮I, M; ℝ⟯

private lemma initial_neighborhood (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {s b T : ℝ} (hb : b ∈ Ioo s T) (hr : Ico s T ⊆ D.regular)
    {f : M → ℝ} {u : ℝ → Sc} (hf : Continuous f)
    (hu : nativeInteriorHeat S s T u) (hz : nativeInitialSquare S s f u)
    {C : ℝ} (hc : ∀ r ∈ Ioc s b, ∀ y, |u r y| ≤ C)
    {U : ℝ → M → ℝ} (hs : U s = f) (he : ∀ r ∈ Ioo s T, ∀ y, U r y = u r y)
    (x : M) : ContinuousWithinAt (fun p : ℝ × M => U p.1 p.2)
      (Ico s T ×ˢ (univ : Set M)) (s,x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε ^ 2 / 4
  have hη : 0 < η := by unfold η; positivity
  let O := {y | (f y - f x) ^ 2 < η}
  have ho : IsOpen O := isOpen_lt ((hf.sub continuous_const).pow 2) continuous_const
  have hx : x ∈ O := by simpa [O] using hη
  obtain ⟨ψ, hψ, hsup, ht, hp, hnear⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact (I := I)
      isCompact_singleton ho (singleton_subset_iff.mpr hx)
  let χ : Sc := ⟨ψ, hψ⟩
  obtain ⟨_, A, hA, hΔ⟩ := compact_trial_bounds S hS (fun _ => χ)
    (χ.contMDiff.comp contMDiff_snd).contMDiffOn (tsupport χ) hsup
    (fun _ => Subset.rfl) s b T hb.2 hr
  let R := (C + |f x|) ^ 2
  have hbound (r : ℝ) (h : r ∈ Ioc s b) (y : M) : (u r y - f x) ^ 2 ≤ R := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (add_le_add (hc r h y) le_rfl)) 2
  have hlow (r : ℝ) (h : r ∈ Ioc s b) (y : M) :
      -A ≤ ΔG (S.family.metric r) χ y := by
    have hd := hΔ r h y
    rw [deriv_const, zero_sub, abs_neg] at hd
    exact (abs_le.mp hd).1
  have hbar := native_heat_square_barrier S hS s b T hb.1 hb.2 hr f u hf hu hz
    χ (f x) η R A hsup hp hη.le (sq_nonneg _) hA
    (fun y hy => le_of_lt (ht hy)) hbound hlow
  have hχ : ∀ᶠ y in 𝓝 x, χ y = 1 :=
    eventually_nhdsSet_iff_forall.mp hnear x (mem_singleton _)
  have htime : Continuous (fun p : ℝ × M => R * A * (p.1 - s)) :=
    continuous_const.mul (continuous_fst.sub continuous_const)
  have hw : ∀ᶠ p : ℝ × M in 𝓝 (s,x), R * A * (p.1 - s) < η :=
    htime.continuousAt.eventually (gt_mem_nhds (by simpa using hη))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hw, continuous_snd.continuousAt.eventually hχ,
    continuous_snd.continuousAt.eventually (ho.mem_nhds hx),
    continuous_fst.continuousAt.eventually (gt_mem_nhds hb.1)] with p ht' hy hy' hpb
  intro h
  rw [hs, Real.dist_eq]
  suffices hh : (U p.1 p.2 - f x) ^ 2 < ε ^ 2 by
    nlinarith only [sq_abs (U p.1 p.2 - f x), hh, hε]
  rcases h.1.1.eq_or_lt with h' | h'
  · change s = p.1 at h'
    rw [← h', hs]
    exact lt_trans (show (f p.2 - f x) ^ 2 < η from hy') (by unfold η; nlinarith)
  rw [he _ ⟨h', h.1.2⟩]
  have hv := hbar p.1 ⟨h', le_of_lt hpb⟩ p.2
  rw [show χ p.2 = 1 from hy, sub_self, mul_zero, add_zero] at hv
  unfold η at ht' hv
  nlinarith only [hv, ht', sq_nonneg ε]

/-- Patch the continuous source onto the same smooth interior path. -/
theorem native_heat_square_continuity (S : SolutionOn (I := I) (M := M) D) :
    nativeHeatSquareContinuityContract S := by
  intro hS s T hst hr f u hf hu hz hcap
  let U : ℝ → M → ℝ := fun r => if r = s then f else ⇑(u r)
  have hs : U s = f := ite_eq_left rfl
  have he (r : ℝ) (h : r ∈ Ioo s T) (x : M) : U r x = u r x := by
    simp only [U, ite_eq_right h.1.ne']
  refine ⟨U, ⟨?_, ⟨u, hu, he⟩, ?_⟩, hs, he⟩
  · rintro ⟨t,x⟩ ⟨⟨h,h'⟩,_⟩
    change s ≤ t at h
    rcases h.eq_or_lt with e | h
    · subst t
      obtain ⟨b, hb, ht⟩ := exists_between hst
      obtain ⟨C, hc⟩ := hcap b ⟨hb, ht⟩
      exact initial_neighborhood S hS ⟨hb, ht⟩ hr hf hu hz hc hs he x
    have ht : (t,x) ∈ Ioo s T ×ˢ (univ : Set M) := ⟨⟨h, h'⟩, mem_univ _⟩
    have hcont : ContinuousOn (fun p : ℝ × M => U p.1 p.2) (Ioo s T ×ˢ univ) :=
      hu.1.continuousOn.congr (fun p hp => he p.1 hp.1 p.2)
    exact (hcont.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ht)).continuousWithinAt
  intro b hb
  obtain ⟨C, hc⟩ := hcap b hb
  refine ⟨C, fun r h x => ?_⟩
  rw [he _ ⟨h.1, h.2.trans_lt hb.2⟩]
  exact hc r h x

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_heat_square_continuity))

end DifferentialGeometry.PDE.RicciFlow
end
