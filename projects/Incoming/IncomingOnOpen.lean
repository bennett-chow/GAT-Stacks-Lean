/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming metric identification.
-/
import PrescribedSmoothFamily
import PrescribedMetricGaps

/-! # The incoming conclusions on the completion of the isomorphism open

Every measure, solution and proper completion refers to the prescribed
family. Its extension outside the physical time interval is immaterial.
-/

noncomputable section

open Metric GromovHausdorff CategoryTheory AlgebraicGeometry
open Set Filter MeasureTheory Manifold Bundle ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology BoundedContinuousFunction

namespace MMPCheck

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V]

attribute [local instance] ComplexManifold.realIsManifold
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, F)
local notation "vol" => riemannianVolumeMeasure II V

variable {M M' : Scheme.{0}}
variable {Y N W : Type} [TopologicalSpace Y] [TopologicalSpace N]

/-- Heat tests, the terminal distance and the marked family use one and
the same homeomorphism from the completion of O to the target. -/
def IncomingOnOpen {T τ : ℝ} (hτ : τ ∈ Ioo 0 T) (g : ℝ → SmoothRiemannianMetric II V)
    (π₀ : M ⟶ M') (rV : V → (Spec (CommRingCat.of ℂ) ⟶ M))
    (p : V → Y) (πC : Y → N) (q : W → N) (j : W → V)
    (O : TopologicalSpace.Opens V) [PreconnectedSpace O] (k : SmoothRiemannianMetric II O) : Prop :=
  nativeDiscPointLimit (fun t => (g t).restrictOpen O) k T ∧
  let : LocallyCompactSpace O := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace O := k.toPseudoMetricSpace
  let X := UniformSpace.Completion O
  let i := fun x : O => (x : X)
  let b := fun x : O => πC (p x.val)
  let I := RealTimeInterval.openInterval 0 T τ hτ
  let R : SolutionOn (I := II) (M := V) I := { base := { metric := g } }
  ∃ _ : CompactSpace X, ∃ _ : Nonempty X, ∃ e : X ≃ₜ N, (∀ x, e (i x) = b x) ∧
  (∀ u : X → N, Continuous u → (∀ x, u (i x) = b x) → u = e) ∧
  IsSolutionOn R ∧ nativeDiscPointSource g T p πC ∧
  (∃ Q, nativeDiscHeatEvolution R T Q) ∧
  ∃ r : ∀ s, N → Lp ℝ 2 (vol (g s)),
    ProperHeatRows R T q j (πC ∘ p) r ∧
    (∀ s ∈ Ioo 0 T, SmoothSources (g s) (vol (g s)) (r s)) ∧
    (∀ s ∈ Ioo 0 T,
      let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
      let : PseudoMetricSpace V := (g s).toPseudoMetricSpace
      nativeDiscPointDualGap (vol (g s)) (r s)) ∧
    let G := fun s => properRowGap (g s) (r s)
    let D := fun y z => dist (e.symm y) (e.symm z)
    nativeDiscPointFull π₀ rV O b k T G ∧
    nativeDiscPointCommonLimit g T (πC ∘ p) G (fun s => vol (g s)) r i b ∧
    nativeDiscPointGapOrder (id : X → X) e T G ∧
    nativeDiscPointJoint g T (πC ∘ p) e G ∧
    nativeDiscPointRowVariation (fun s => vol (g s)) r T D ∧
    (∀ {W' Z : Type} [MetricSpace Z] (i : W' → Z) (b : W' → N),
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
    ∃ L : ℝ → Slice.{0} X, (∀ t ∈ Ioo (-T) 0, Represents (g (T + t)) p πC e (L t)) ∧
      let mark := fun t => (L t).map
      let E := graphError mark
      let H₀ := fun t => ghDist (L t).space X
      let R₀ := fun t => ⨆ y, diam ((mark t) ⁻¹' {y})
      markedAt mark (𝓝[<] 0) ∧ (∀ t, H₀ t ≤ E t / 2 ∧ R₀ t ≤ E t) ∧
        Tendsto E (𝓝[<] 0) (𝓝 0) ∧ Tendsto H₀ (𝓝[<] 0) (𝓝 0) ∧
        Tendsto R₀ (𝓝[<] 0) (𝓝 0)

/-- Move the marked output to the supplied family, preserving the actual
terminal tensor, trace maps and completion. -/
theorem incoming_on_open [CompactSpace Y]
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
    {p : V → Y} {πC : Y → N} (hs : nativeDiscPointSource h T p πC)
    {q : W → N} {j : W → V} (l : ∀ s, N → Lp ℝ 2 (vol (h s)))
    (O : TopologicalSpace.Opens V) [PreconnectedSpace O] (k : SmoothRiemannianMetric II O)
    (hk : nativeDiscPointLimit (fun t => (h t).restrictOpen O) k T)
    {π₀ : M ⟶ M'} {rV : V → (Spec (CommRingCat.of ℂ) ⟶ M)}
    (full : nativeDiscPointFull π₀ rV O (fun x => πC (p x.val)) k T
      (fun s => properRowGap (h s) (l s)))
    (hc : let : LocallyCompactSpace O := Manifold.locallyCompact_of_finiteDimensional II
      let : PseudoMetricSpace O := k.toPseudoMetricSpace
      nativeDiscPointCommonLimit h T (πC ∘ p) (fun s => properRowGap (h s) (l s))
        (fun s => vol (h s)) l (fun x : O => (x : UniformSpace.Completion O))
          (fun x : O => πC (p x.val))) :
    let I := RealTimeInterval.openInterval 0 T τ hτ
    let S : SolutionOn (I := II) (M := V) I := { base := { metric := h } }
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
    IncomingOnOpen hτ g π₀ rV p πC q j O k := by
  intro I S hS hQ ν rows
  let : LocallyCompactSpace O := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace O := k.toPseudoMetricSpace
  obtain ⟨ht, hn, e, hei, hu, he, hsol, src, heat, r, same, hrows⟩ :=
    prescribed_smooth_family (q := q) (j := j) hτ ha hb hg hh hs l hc hS hQ rows
  have hf := prescribed_gap_full (hτ.1.trans hτ.2) (prescribed_row_gap same) full
  obtain ⟨proper, smooth, dual, gap, joint, variation, common, rest⟩ := hrows
  refine ⟨prescribed_smooth_limit (hτ.1.trans hτ.2) ?_ hk, ht, hn, e, hei, hu,
    hsol, src, heat, r, proper, smooth, dual, hf,
    common (fun x : O => (x : UniformSpace.Completion O)) (fun x => πC (p x.val)) hf.1,
    gap, joint, variation, common, rest⟩
  intro t htime
  exact congrArg (fun m : SmoothRiemannianMetric II V => m.restrictOpen O) (he htime)

end MMPCheck
end
