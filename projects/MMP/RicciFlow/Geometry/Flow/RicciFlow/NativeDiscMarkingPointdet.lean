/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointfubini

/-! # The physical determinant in the resolution frame -/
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

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

/-- The physical volume equation in a fixed holomorphic frame. The chart can
be centered outside the evolving open set. The real coordinate Jacobian takes
the pointwise Gram density back to this fixed chart. -/
def nativeDiscPointDet {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (n : ℕ) {δ : Type*} [Fintype δ] (D₀ : δ → M.Opens) (α : δ → ℝ)
    (Ω : TopologicalSpace.Opens Y) (χ : Form F Ω 2) (T : ℝ)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Ω) (ν : ℝ → C^∞⟮𝓘(ℝ, F), Ω; ℝ⟯) : Prop :=
  ∃ (ℓ : ℕ) (z : δ → M) (K : AlgebraicCycle M ℤ) (U : X → X.Opens) (d : X → X.functionField),
    0 < ℓ ∧ Function.Injective z ∧
    (∀ i, Order.coheight (z i) = 1 ∧ (D₀ i : Set M) = (closure {z i})ᶜ) ∧
    (∀ j, j ∈ U j ∧ d j ≠ 0) ∧
    (∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x) ∧
  ∀ e : X.functionField →+* M.functionField,
    (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
      e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
        algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) →
    (∀ x : M, Order.coheight x = 1 →
      (ℓ : ℝ) * K x = (Scheme.ord (X := M) (e (d (p₀ x))) x : ℝ) +
        ℓ * ∑ i, Set.indicator {z i} (fun _ => α i) x) ∧
  ∀ p : Y, ∃ (t : Fin n → M.presheaf.stalk (m p)) (k : δ → Fin n),
    IsLocalRing.maximalIdeal (M.presheaf.stalk (m p)) = Ideal.span (Set.range t) ∧
    Set.InjOn k {i | z i ⤳ m p} ∧
    (∀ i, ∀ hi : z i ⤳ m p, Ideal.comap (M.presheaf.stalkSpecializes hi).hom
      (IsLocalRing.maximalIdeal (M.presheaf.stalk (z i))) = Ideal.span {t (k i)}) ∧
    ∃ (L : M.Opens) (f : M.functionField) (j : X) (A C : Y → ℝ) (b : Y → ℂ),
      m p ∈ L ∧ p₀ (m p) ∈ U j ∧ f ≠ 0 ∧
      (∀ x ∈ L, Order.coheight x = 1 → Scheme.ord (X := M) f x = K x) ∧
      (∀ hp : p ∈ Ω, let x : Ω := ⟨p, hp⟩
        let R := fun z => ((extChartAt 𝓘(ℝ, F) x).symm z).val
        let G := fun z => Real.log (A (R z)) - (1 / (ℓ : ℝ)) * Real.log (C (R z))
        ∀ u w : TangentSpace 𝓘(ℝ, F) x,
          χ x ![u, w] = 2 * modelDdc G (extChartAt 𝓘(ℝ, F) x x) u w) ∧
      ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ A y ∧ 0 < A y ∧
        ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ C y ∧ 0 < C y ∧
        ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ b y ∧ b y ≠ 0 ∧
        ∀ hy' : y ∈ Ω, ∀ a : M.presheaf.stalk (m y),
          algebraMap (M.presheaf.stalk (m y)) M.functionField a = f ^ ℓ / e (d j) →
          ∀ t ∈ Ioo 0 T, let x : Ω := ⟨y, hy'⟩
          let J₀ := |(tangentCoordChange 𝓘(ℝ, F) p y y : F →L[ℝ] F).det|
          Real.exp (-(ν t x / 2)) * ((n.factorial : ℝ) * (J₀ * chartDensity (g t) x x)) =
            A y * (‖ε y a * b y ^ ℓ‖ ^ 2 / C y) ^ (1 / (ℓ : ℝ))

/-- Recover the time-independent reference weight from any one proper clock.
The same weight works everywhere, for all proper times and the same frames. -/
def nativeDiscMarkingPointdetContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [T2Space Y] [CompactSpace Y] (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (n : ℕ) {δ : Type*} [Fintype δ] (D₀ : δ → M.Opens) (α : δ → ℝ)
    {X : Scheme.{0}} [IsIntegral X] (p : M ⟶ X),
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    (∀ t : M, (∀ i, t ∈ D₀ i) ↔ ∃ U : X.Opens, p t ∈ U ∧ IsIso (p ∣_ U)) →
    let Ω := nativeDiscPointDomain p m
    letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) Ω.isOpen)
    ∀ (T t₀ : ℝ), t₀ ∈ Ioo 0 T → ∀ (χ : Form F Ω 2)
      (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Ω) (ν : ℝ → C^∞⟮𝓘(ℝ, F), Ω; ℝ⟯),
      nativeDiscPointDet p F m ε n D₀ α Ω χ T g ν →
      let ρ := fun t x => riemannianVolumeDensity (h.restrictOpen Ω) (g t) x
      let W := fun x => Real.exp (-(ν t₀ x / 2)) * ρ t₀ x
      nativeDiscPointCanonical p F h m ε n D₀ α Ω W χ ∧
      ∀ t ∈ Ioo 0 T, ∀ x : Ω, Real.exp (-(ν t x / 2)) * ρ t x = W x ∧
        ν t x = 2 * Real.log (ρ t x / W x)

open private field_on_stalks transition_order from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdivisor
open private quotient_ord from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcartier
open private coefficient_section from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurvature

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]

private lemma physical_frame [T2Space Y] (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (Ω : TopologicalSpace.Opens Y) [SigmaCompactSpace Ω]
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) Ω) (p : Y) (x : Ω)
    (hx : x.val ∈ (chartAt F p).source) (a N : ℝ) :
    a * riemannianVolumeDensity (h.restrictOpen Ω) g x * (N * chartDensity h p x.val) =
    a * (N * (|(tangentCoordChange 𝓘(ℝ, F) p x.val x.val : F →L[ℝ] F).det| *
      chartDensity g x x)) := by
  have hh : chartDensity (h.restrictOpen Ω) x x = chartDensity h x.val x.val := by
    have hg : DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (h.restrictOpen Ω) x x =
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix h x.val x.val := by
      ext i j
      exact Geometry.Riemannian.Geodesic.chartGram_open h Ω x x (mem_chart_source F x.val) i j
    unfold chartDensity
    rw [hg]
  have hp : 0 < chartDensity h x.val x.val :=
    chartDensity_pos h x.val (by
      simpa only [TangentBundle.trivializationAt_baseSet] using mem_chart_source F x.val)
  have hj := chartDensity_pullback_eq_abs_det_jacobian h x.val p
    (x := x.val) (by simpa only [TangentBundle.trivializationAt_baseSet] using
      mem_chart_source F x.val) (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)
  rw [riemannianVolumeDensity_apply_of_mem_chart_source _ _ x (mem_chart_source F x), hh, hj]
  field_simp

/-- A local Cartier frame at the physical point works for every clock.
The reference density is recovered in the very same charts, even at
centers outside the open set, by the real coordinate determinant. -/
theorem native_disc_marking_pointdet : nativeDiscMarkingPointdetContract := by
  intro M _ _ F _ _ _ Y _ _ _ _ _ h m ε n δ _ D₀ α X _ p hnorm hD Ω T t₀ ht₀ χ g ν
    hdet ρ W
  let : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) Ω.isOpen)
  obtain ⟨ℓ, z, K, U, d, hℓ, hz, hd, hu, ht, H⟩ := hdet
  constructor
  · refine ⟨ℓ, z, K, U, d, hℓ, hz, hd, hu, ht, ?_⟩
    intro e he
    obtain ⟨hdisc, hl⟩ := H e he
    refine ⟨hdisc, ?_⟩
    intro y
    obtain ⟨t, k, hmax, hinj, hcom, L, f, j, A, C, b, hL, hU, hf, hK, hc, hw⟩ := hl y
    refine ⟨t, k, hmax, hinj, hcom, L, f, j, A, C, b, hL, hU, hf, hK, hc, ?_⟩
    filter_upwards [hw, (chartAt F y).open_source.mem_nhds (mem_chart_source F y)] with x hx hx'
    obtain ⟨ha, ha', hC, hC', hb, hb', heq⟩ := hx
    refine ⟨ha, ha', hC, hC', hb, hb', ?_⟩
    intro hΩ a ha
    exact (physical_frame h Ω (g t₀) y ⟨x, hΩ⟩ hx' (Real.exp (-(ν t₀ ⟨x, hΩ⟩ / 2)))
      (n.factorial : ℝ)).trans (heq hΩ a ha t₀ ht₀)
  intro t ht' x
  obtain ⟨O, hxO, hi⟩ : ∃ O : X.Opens, p (m x.val) ∈ O ∧ IsIso (p ∣_ O) :=
    interior_subset (s := {y | ∃ O : X.Opens, p (m y) ∈ O ∧ IsIso (p ∣_ O)}) x.property
  have hO : Nonempty O := ⟨⟨_, hxO⟩⟩
  obtain ⟨e, he⟩ := field_on_stalks p O hO hi
  obtain ⟨hdisc, hl⟩ := H e he
  obtain ⟨_, _, -, -, -, R, f, j, A, C, b, hx, hj, hf, hK, -, hw⟩ := hl x.val
  have hne := (map_ne_zero_iff e e.injective).mpr (hu j).2
  have ho (y : M) (hy : y ∈ (R ⊓ p ⁻¹ᵁ U j : M.Opens)) (hc : Order.coheight y = 1)
      (ha : ∀ i, y ≠ z i) : Scheme.ord (X := M) (f ^ ℓ / e (d j)) y = 0 := by
    apply quotient_ord f _ hf hne y ℓ
    obtain ⟨a, ha', heq⟩ := ht j (p y) hy.2
    rw [hK y hy.1 hc, transition_order p e he y hc _ _ (hu (p y)).2 a ha' heq]
    have hzero : ∑ i, Set.indicator {z i} (fun _ => α i) y = 0 := by
      apply Finset.sum_eq_zero
      exact fun i _ => Set.indicator_of_notMem (show y ∉ ({z i} : Set M) from ha i) _
    have hd' := hdisc y hc
    rw [hzero, mul_zero, add_zero] at hd'
    exact_mod_cast hd'
  have haway := (hD (m x.val)).mpr ⟨O, hxO, hi⟩
  obtain ⟨V, hy, a, -, heq⟩ := coefficient_section p hnorm D₀ hD z hd _ haway
    (R ⊓ p ⁻¹ᵁ U j) ⟨hx, hj⟩ _ (div_ne_zero (pow_ne_zero ℓ hf) hne) ho
  obtain ⟨-, -, -, -, -, -, hval⟩ := hw.self_of_nhds
  let s := M.presheaf.germ V (m x.val) hy a
  have hfix := hval x.property s (heq _ hy)
  have hconst : Real.exp (-(ν t x / 2)) * ρ t x = W x := by
    have hdens : 0 < chartDensity h x.val x.val :=
      chartDensity_pos h x.val (by
        simpa only [TangentBundle.trivializationAt_baseSet] using mem_chart_source F x.val)
    apply mul_right_cancel₀ (mul_pos (show (0 : ℝ) < n.factorial by positivity) hdens).ne'
    have hform := fun r => physical_frame h Ω (g r) x.val x (mem_chart_source F x.val)
      (Real.exp (-(ν r x / 2))) (n.factorial : ℝ)
    exact (hform t).trans (((hfix t ht').trans (hfix t₀ ht₀).symm).trans (hform t₀).symm)
  refine ⟨hconst, ?_⟩
  have hp : 0 < ρ t x := riemannianVolumeDensity_pos _ _ x
  have hratio : ρ t x / W x = Real.exp (ν t x / 2) := by
    rw [← hconst, Real.exp_neg]
    field_simp
  rw [hratio, Real.log_exp]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
