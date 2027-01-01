/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalPositivity.Potential

/-! # Strong positivity on arbitrary closed time intervals

The local barrier argument follows the pinned strong maximum principle, using
compact sublevels rather than compactness of the ambient manifold.
-/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open SmoothBumpFunction
open scoped Manifold ContDiff Topology Pointwise
namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem positivity_on_subinterval
    [I.Boundaryless]
    [T2Space M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {s T : Real}
    (X : Real → (x : M) → TangentSpace I x)
    (hgrad_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (Icc s T ×ˢ (univ : Set M)))
    (hheat_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
        (Icc s T ×ˢ (univ : Set M)))
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (Icc s T ×ˢ (univ : Set M)))
    (hu_nonneg : ∀ t ∈ Set.Icc s T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc s T, s < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc s T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc s T, s < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc s T, s < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (V : ℝ → M → ℝ) (ell : ℝ)
    (hV : ∀ t ∈ Icc s T, ∀ x, ell ≤ V t x)
    (hu_super : ∀ t ∈ Icc s T, s < t → ∀ x,
      V t x * u t x ≤ derivWithin (fun q => u q x) (Icc s T) t -
        heatOperatorWithDrift G t (X t) (u t) x)
    {a b : ℝ} (hsa : s ≤ a) (hab : a < b) (hbT : b ≤ T) :
    (∀ c : M, 0 < u b c → ∀ y : M, 0 < u b y) ∧
      (∀ c : M, 0 < u a c → ∀ y : M, 0 < u b y) := by
  let G' : MetricConnectionFamily (I := I) (M := M) ℝ :=
    { metric := fun t => G.metric (a + t)
      connection := fun t => G.connection (a + t)
      metricCompatible := fun t => G.metricCompatible (a + t) }
  let X' : ℝ → (x : M) → TangentSpace I x := fun t => X (a + t)
  let v : ℝ → M → ℝ := fun t => u (a + t)
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hmap : MapsTo (fun t : ℝ => a + t) (Icc 0 (b - a)) (Icc s T) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hmap2 : MapsTo (fun p : ℝ × M => (a + p.1, p.2))
      (spacetimeSlab (M := M) (b - a)) (Icc s T ×ˢ (univ : Set M)) :=
    fun p hp => ⟨hmap hp.1, mem_univ p.2⟩
  have hFcont : Continuous (fun p : ℝ × M => (a + p.1, p.2)) :=
    (continuous_const.add continuous_fst).prodMk continuous_snd
  have hgrad' : ∀ rho : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ rho →
      ContinuousOn (fun p : ℝ × M => (G'.metric p.1).inner p.2
        (gradientFun (G'.metric p.1) rho p.2) (gradientFun (G'.metric p.1) rho p.2))
        (spacetimeSlab (M := M) (b - a)) := by
    intro rho hrho
    exact (hgrad_cont rho hrho).comp hFcont.continuousOn hmap2
  have hheat' : ∀ rho : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ rho →
      ContinuousOn (fun p : ℝ × M => heatOperatorWithDrift G' p.1 (X' p.1) rho p.2)
        (spacetimeSlab (M := M) (b - a)) := by
    intro rho hrho
    exact (hheat_cont rho hrho).comp hFcont.continuousOn hmap2
  have hvcont : ContinuousOn (fun p : ℝ × M => v p.1 p.2)
      (spacetimeSlab (M := M) (b - a)) := hu_cont.comp hFcont.continuousOn hmap2
  have hvtime : ∀ t ∈ Icc 0 (b - a), 0 < t → ∀ x,
      DifferentiableWithinAt ℝ (fun q => v q x) (Icc 0 (b - a)) t := by
    intro t ht htpos x
    exact (hu_time (a + t) (hmap ht) (by linarith) x).comp t (by fun_prop) hmap
  have hshift : a +ᵥ Icc (0 : ℝ) (b - a) = Icc a b := by
    ext t
    constructor
    · rintro ⟨q, hq, rfl⟩
      constructor <;> dsimp <;> linarith [hq.1, hq.2]
    · intro ht
      refine ⟨t - a, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp⟩
  have hsub : Icc a b ⊆ Icc s T := fun _ ht => ⟨hsa.trans ht.1, ht.2.trans hbT⟩
  have hvsuper : ∀ t ∈ Icc 0 (b - a), 0 < t → ∀ x,
      V (a + t) x * v t x ≤ parabolicOperatorWithDrift G' (b - a) X' v t x := by
    intro t ht htpos x
    have hderiv := derivWithin_comp_const_add (fun q => u q x) a (Icc 0 (b - a)) t
    rw [hshift] at hderiv
    have hat : a + t ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hderiv' := derivWithin_subset hsub ((uniqueDiffOn_Icc hab) (a + t) hat)
      (hu_time (a + t) (hmap ht) (by linarith) x)
    unfold parabolicOperatorWithDrift
    rw [show (fun q => v q x) = (fun q => u (a + q) x) from rfl, hderiv, hderiv']
    exact hu_super (a + t) (hmap ht) (by linarith) x
  have hp := terminal_positivity_of_lower_bounded_potential G' hlen X' hgrad' hheat'
    v hvcont (fun t ht x => hu_nonneg (a + t) (hmap ht) x) hvtime
    (fun t ht htpos x => hu_mdiff (a + t) (hmap ht) (by linarith) x)
    (fun t ht htpos x => hu_grad (a + t) (hmap ht) (by linarith) x)
    (fun t => V (a + t)) ell (fun t ht x => hV (a + t) (hmap ht) x) hvsuper
  simpa only [v, add_sub_cancel, add_zero] using hp

/-- Positivity at a terminal point spreads to the whole connected terminal slice
on an arbitrary closed time interval, including its one-sided upper endpoint. -/
theorem terminal_positive_everywhere_on
    [I.Boundaryless]
    [T2Space M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {s T : Real}
    (X : Real → (x : M) → TangentSpace I x)
    (hgrad_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (Icc s T ×ˢ (univ : Set M)))
    (hheat_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
        (Icc s T ×ˢ (univ : Set M)))
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (Icc s T ×ˢ (univ : Set M)))
    (hu_nonneg : ∀ t ∈ Set.Icc s T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc s T, s < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc s T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc s T, s < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc s T, s < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (V : ℝ → M → ℝ) (ell : ℝ)
    (hV : ∀ t ∈ Icc s T, ∀ x, ell ≤ V t x)
    (hu_super : ∀ t ∈ Icc s T, s < t → ∀ x,
      V t x * u t x ≤ derivWithin (fun q => u q x) (Icc s T) t -
        heatOperatorWithDrift G t (X t) (u t) x)
    (hT : s < T) {c : M} (hc : 0 < u T c) (y : M) : 0 < u T y := by
  exact (positivity_on_subinterval G X hgrad_cont hheat_cont u hu_cont hu_nonneg
        hu_time hu_mdiff hu_grad
        V ell hV hu_super le_rfl hT le_rfl).1 c hc y

/-- Positivity at any point of an earlier slice forces positivity everywhere
at every strictly later time. No smoothness at the initial slice is required. -/
theorem positive_on_later_slices
    [I.Boundaryless]
    [T2Space M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {s T : Real}
    (X : Real → (x : M) → TangentSpace I x)
    (hgrad_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (Icc s T ×ˢ (univ : Set M)))
    (hheat_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
        (Icc s T ×ˢ (univ : Set M)))
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (Icc s T ×ˢ (univ : Set M)))
    (hu_nonneg : ∀ t ∈ Set.Icc s T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc s T, s < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc s T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc s T, s < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc s T, s < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (V : ℝ → M → ℝ) (ell : ℝ)
    (hV : ∀ t ∈ Icc s T, ∀ x, ell ≤ V t x)
    (hu_super : ∀ t ∈ Icc s T, s < t → ∀ x,
      V t x * u t x ≤ derivWithin (fun q => u q x) (Icc s T) t -
        heatOperatorWithDrift G t (X t) (u t) x)
    {a b : ℝ} (hsa : s ≤ a) (hab : a < b) (hbT : b ≤ T)
    {c : M} (hc : 0 < u a c) (y : M) : 0 < u b y := by
  exact (positivity_on_subinterval G X hgrad_cont hheat_cont u hu_cont hu_nonneg
        hu_time hu_mdiff hu_grad
        V ell hV hu_super hsa hab hbT).2 c hc y

/-- A terminal zero of a nonnegative supersolution forces zero on every past
slice of the closed interval. The direction is toward earlier time. -/
theorem zero_on_past_of_terminal_zero
    [I.Boundaryless]
    [T2Space M] [ConnectedSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {s T : Real}
    (X : Real → (x : M) → TangentSpace I x)
    (hgrad_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) rho p.2)
          (gradientFun (I := I) (G.metric p.1) rho p.2))
        (Icc s T ×ˢ (univ : Set M)))
    (hheat_cont : ∀ (rho : M → Real),
      ContMDiff I 𝓘(Real, Real) ∞ rho →
      ContinuousOn (fun p : Real × M =>
        heatOperatorWithDrift (I := I) G p.1 (X p.1) rho p.2)
        (Icc s T ×ˢ (univ : Set M)))
    (u : Real → M → Real)
    (hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (Icc s T ×ˢ (univ : Set M)))
    (hu_nonneg : ∀ t ∈ Set.Icc s T, ∀ x : M, 0 ≤ u t x)
    (hu_time : ∀ t ∈ Set.Icc s T, s < t → ∀ x : M,
      DifferentiableWithinAt Real (fun s => u s x) (Set.Icc s T) t)
    (hu_mdiff : ∀ t ∈ Set.Icc s T, s < t → ∀ x : M,
      MDifferentiableAt I 𝓘(Real, Real) (u t) x)
    (hu_grad : ∀ t ∈ Set.Icc s T, s < t → ∀ x : M,
      MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t) (u t) y) x)
    (V : ℝ → M → ℝ) (ell : ℝ)
    (hV : ∀ t ∈ Icc s T, ∀ x, ell ≤ V t x)
    (hu_super : ∀ t ∈ Icc s T, s < t → ∀ x,
      V t x * u t x ≤ derivWithin (fun q => u q x) (Icc s T) t -
        heatOperatorWithDrift G t (X t) (u t) x)
    (hT : s < T) {y : M} (hy : u T y = 0) :
    ∀ t ∈ Icc s T, ∀ x : M, u t x = 0 := by
  intro t ht x
  apply le_antisymm _ (hu_nonneg t ht x)
  by_contra hnot
  have hpos : 0 < u t x := lt_of_not_ge hnot
  have hterminal : 0 < u T y := by
    rcases ht.2.eq_or_lt with heq | hlt
    · subst t
      exact terminal_positive_everywhere_on G X hgrad_cont hheat_cont u hu_cont hu_nonneg
        hu_time hu_mdiff hu_grad
        V ell hV hu_super hT hpos y
    · exact positive_on_later_slices G X hgrad_cont hheat_cont u hu_cont hu_nonneg
        hu_time hu_mdiff hu_grad
        V ell hV hu_super ht.1 hlt le_rfl hpos y
  rw [hy] at hterminal
  exact lt_irrefl 0 hterminal

end RicciFlow.Analysis.Parabolic
