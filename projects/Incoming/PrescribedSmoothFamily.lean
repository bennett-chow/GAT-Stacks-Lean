/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming metric identification.
-/
import PrescribedMetricFamily
import SmoothSources
import OneSideEstimates

/-! # The same incoming heat rows for both distance inequalities

Keep the smoothing clause returned for the very rows in the heat formula.
Use the actual terminal completion as the label space in the gap order
needed for the outgoing comparison.
-/

noncomputable section

open Metric GromovHausdorff
open Set Filter MeasureTheory Manifold Bundle ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology BoundedContinuousFunction

namespace MMPCheck

universe u

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type u} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V]

attribute [local instance] ComplexManifold.realIsManifold
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, F)
local notation "vol" => riemannianVolumeMeasure II V

/-- Use the zero-offset scalar frame and the marked witnesses from the
incoming application. The same family of rows gives the maximum over
tests on each completion and the supremum over all proper times. -/
theorem prescribed_smooth_family
    {T τ : ℝ} (hτ : τ ∈ Ioo 0 T) {A B : Form F V 2} {H K : V → V → ℝ}
    (ha : nativeDiscPointModel H A) (hb : nativeDiscPointModel K B)
    {φ : ℝ → C^∞⟮II, V; ℝ⟯} {g h : ℝ → SmoothRiemannianMetric II V}
    (hg : ∀ s ∈ Ioo 0 T, CanonicalKahler.Hermitian (g s) ∧
      canonicalFundamentalForm (g s) =
        A + s • (T⁻¹ • (B - A)) + manifoldDdc J (φ s) (φ s).contMDiff)
    (hh : ∀ s ∈ Ioo 0 T, ∀ x : V, ∀ v w : TangentSpace II x,
      (h s).inner x v w = localDdc (fun y =>
        (1 - s / T) * (H x y - 0) + s / T * (K x y - (0 + T * 0)) + φ s y)
          x v (J x w))
    {Y N : Type*} [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace N]
    {p : V → Y} {πC : Y → N} (hs : nativeDiscPointSource h T p πC)
    {W : Type*} {q : W → N} {j : W → V} (l : ∀ s, N → Lp ℝ 2 (vol (h s)))
    {U X : Type*} [MetricSpace X] {i : U → X} {b : U → N}
    (hc : nativeDiscPointCommonLimit h T (πC ∘ p) (fun s => properRowGap (h s) (l s))
      (fun s => vol (h s)) l i b) :
    let I := RealTimeInterval.openInterval 0 T τ hτ
    let S : SolutionOn (I := II) (M := V) I := { base := { metric := h } }
    let R : SolutionOn (I := II) (M := V) I := { base := { metric := g } }
    IsSolutionOn S → (∃ Q, nativeDiscHeatEvolution S T Q) →
    let ν := fun s => vol (h s)
    ((∀ Q, nativeDiscHeatEvolution S T Q →
        (∀ s ∈ Ioo 0 T, nativeDiscRowTrace (ν s) q j T (Q s) (l s) ∧
          ∀ k, nativeDiscRowTrace (ν s) q j T (Q s) k → k = l s) ∧
        ∀ a ∈ Ioo 0 T, ∀ y,
          nativeFixedPoleHeat a T (fun s => nativeRowMeasure (ν s) (l s y)) Q) ∧
      (∀ Q, nativeDiscHeatEvolution S T Q → ∀ s ∈ Ioo 0 T,
        let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
        let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
        nativeDiscPointProbability (ν s) q j T (Q s) (l s) ∧ nativeDiscPointDualGap (ν s) (l s)) ∧
      ∀ Q, nativeDiscHeatEvolution S T Q → ∀ s ∈ Ioo 0 T,
        let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
        let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
        nativeDiscPointAllRows (ν s) (πC ∘ p) T (Q s) (l s) ∧
        SmoothSources (h s) (ν s) (l s) ∧
        ∀ f : V →ᵇ ℝ, ∀ t ∈ Ioo s T, ∀ x y, |Q s t f y - Q s t f x| ≤
          Real.sqrt (‖f‖ ^ 2 / (2 * (t - s))) * (riemannianEDistOf (h t) x y).toReal) →
    ∃ _ : CompactSpace X, ∃ _ : Nonempty X, ∃ e : X ≃ₜ N, (∀ x, e (i x) = b x) ∧
    (∀ u : X → N, Continuous u → (∀ x, u (i x) = b x) → u = e) ∧
    EqOn h g (Ioo 0 T) ∧ IsSolutionOn R ∧ nativeDiscPointSource g T p πC ∧
    (∃ Q, nativeDiscHeatEvolution R T Q) ∧
    ∃ r : ∀ s, N → Lp ℝ 2 (vol (g s)), SameProperRows h g T l r ∧
      ProperHeatRows R T q j (πC ∘ p) r ∧
      (∀ s ∈ Ioo 0 T, SmoothSources (g s) (vol (g s)) (r s)) ∧
      (∀ s ∈ Ioo 0 T,
        let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
        let : PseudoMetricSpace V := (g s).toPseudoMetricSpace
        nativeDiscPointDualGap (vol (g s)) (r s)) ∧
      let G := fun s => properRowGap (g s) (r s)
      let D := fun y z => dist (e.symm y) (e.symm z)
      nativeDiscPointGapOrder (id : X → X) e T G ∧
      nativeDiscPointJoint g T (πC ∘ p) e G ∧
      nativeDiscPointRowVariation (fun s => vol (g s)) r T D ∧
      (∀ {W' Z : Type*} [MetricSpace Z] (i : W' → Z) (b : W' → N),
        nativeDiscMarkedLimit i b T G →
        nativeDiscPointCommonLimit g T (πC ∘ p) G (fun s => vol (g s)) r i b) ∧
      (∀ y z, IsLUB ((fun s => G s y z) '' Ioo 0 T) (D y z)) ∧
      (∀ s ∈ Ioo 0 T,
        let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
        let : PseudoMetricSpace V := (g s).toPseudoMetricSpace
        let C := UniformSpace.Completion V
        letI : MeasurableSpace C := borel C
        let ρ := fun y => (nativeRowMeasure (vol (g s)) (r s y)).map (fun x : V => (x : C))
        ∀ y z, IsGreatest {a : ℝ | ∃ f : C → ℝ, LipschitzWith 1 f ∧
          |(∫ x, f x ∂ρ y) - ∫ x, f x ∂ρ z| = a} (G s y z)) ∧
      ∃ L : ℝ → Slice.{u} X, (∀ t ∈ Ioo (-T) 0, Represents (g (T + t)) p πC e (L t)) ∧
        let mark := fun t => (L t).map
        let E := graphError mark
        let H₀ := fun t => ghDist (L t).space X
        let R₀ := fun t => ⨆ y, diam ((mark t) ⁻¹' {y})
        markedAt mark (𝓝[<] 0) ∧ (∀ t, H₀ t ≤ E t / 2 ∧ R₀ t ≤ E t) ∧
          Tendsto E (𝓝[<] 0) (𝓝 0) ∧ Tendsto H₀ (𝓝[<] 0) (𝓝 0) ∧
          Tendsto R₀ (𝓝[<] 0) (𝓝 0) := by
  intro I S R hS hQ ν hrows
  obtain ⟨hX, hn, e, hei, hu, _, _, ho, hj, hv, _⟩ := hc
  have hr₀ : ProperHeatRows S T q j (πC ∘ p) l := by
    refine ⟨hrows.1, hrows.2.1, ?_⟩
    intro Q hQ s ht
    have hx := hrows.2.2 Q hQ s ht
    exact ⟨hx.1, hx.2.2⟩
  obtain ⟨he, hR, hsrc, hP, r, hr, hr₁, hall⟩ :=
    prescribed_marked_family hτ ha hb hg hh hs l hj ho hv hS hQ hr₀
  obtain ⟨hj₁, hv₁, hcomm, hsup, hmax, L, rep, marked⟩ := hall
  refine ⟨hX, hn, e, hei, hu, he, hR, hsrc, hP, r, hr, hr₁, ?_, ?_, ?_, hj₁, hv₁, hcomm,
    hsup, hmax, L, rep, marked, one_side_estimates (fun t => (L t).map)
      (fun t => (L t).onto) (𝓝[<] 0) marked⟩
  · intro s ht
    obtain ⟨Q, hQ⟩ := hQ
    exact hr s ht (fun m k => SmoothSources m (vol m) k) (hrows.2.2 Q hQ s ht).2.1
  · intro s ht
    obtain ⟨P, hP⟩ := hP
    exact (hr₁.2.1 P hP s ht).2
  · intro u hu
    have huu : u = e := Homeomorph.ext fun x => hu x
    subst u
    exact prescribed_gap_ordered (prescribed_row_gap hr) ho

end MMPCheck

end
