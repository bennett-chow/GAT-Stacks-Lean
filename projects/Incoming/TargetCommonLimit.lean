/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted use of the retained open and its actual target completion.
-/
import AtlasCompletion
import RetainedOpen
import PrescribedSmoothFamily

/-! # The common limit on the completion of the target open

Select the inverse image using the given scheme morphism. The map on
ordinary points fixes the marking of that inverse image and the target
label of each proper row. Move the marked limit to the target inclusion
before invoking the common-limit clause with these same rows.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry UniformSpace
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
    {N : Type u} [TopologicalSpace N]

attribute [local instance] ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)

/-- Use the underlying point map z of the ordinary target. The open D₀
is the retained inverse image in O. Its biholomorphism f to S₀ must
induce the original morphism on points. The output maps are the two
canonical inclusions of S₀ into its completion and the target. -/
theorem target_common_limit [MeasurableSpace V]
    {M M' : Scheme.{0}} {π₀ : M ⟶ M'} {rV : V → (Spec (CommRingCat.of ℂ) ⟶ M)}
    {O : TopologicalSpace.Opens V} [PreconnectedSpace O]
    {k : SmoothRiemannianMetric II O} {T : ℝ} {G : ℝ → N → N → ℝ}
    {p : V → N} {h : ℝ → SmoothRiemannianMetric II V}
    {μ : ℝ → Measure V} {l : ∀ s, N → Lp ℝ 2 (μ s)}
    (full : nativeDiscPointFull π₀ rV O (fun x => p x.val) k T G)
    (hall : ∀ {W Z : Type u} [MetricSpace Z] (j : W → Z) (b : W → N),
      nativeDiscMarkedLimit j b T G → nativeDiscPointCommonLimit h T p G μ l j b)
    (U : M'.Opens) (z : N → M')
    (hz : ∀ x, z (p x) = π₀ (rV x (IsLocalRing.closedPoint ℂ))) :
    ∃ D₀ : TopologicalSpace.Opens O,
      (∀ x : O, x ∈ D₀ ↔ π₀ (rV x.val (IsLocalRing.closedPoint ℂ)) ∈ U) ∧
      let S₀ := z ⁻¹' (U : Set M')
      (∀ x : O, x ∈ D₀ ↔ p x.val ∈ S₀) ∧
      ∀ [ConnectedSpace D₀] [ChartedSpace F S₀] [IsManifold IC ∞ S₀],
      ∀ f : D₀ ≃ₘ⟮IC, IC⟯ S₀, (∀ x, (f x).val = p x.val.val) →
      let d : S₀ ≃ₘ⟮II, II⟯ D₀ :=
        ⟨f.symm.toEquiv, SchwarzPotential.contMDiff_real_of_complex f.symm.contMDiff,
          SchwarzPotential.contMDiff_real_of_complex f.contMDiff⟩
      let : T2Space S₀ := f.toHomeomorph.t2Space
      let m := Diffeomorph.pullbackMetricCross (k.restrictOpen D₀) d
      let : ConnectedSpace S₀ := f.surjective.connectedSpace f.continuous
      let : LocallyCompactSpace S₀ := Manifold.locallyCompact_of_finiteDimensional II
      let : PseudoMetricSpace S₀ := m.toPseudoMetricSpace
      let X := Completion S₀
      let i := fun x : S₀ => (x : X)
      let b := (Subtype.val : S₀ → N)
      nativeDiscMarkedLimit i b T G ∧ nativeDiscPointCommonLimit h T p G μ l i b := by
  obtain ⟨D₀, hd, hr⟩ := retained_open (p := p) full hall U
  refine ⟨D₀, hd, ?_⟩
  intro S₀
  refine ⟨?_, ?_⟩
  · intro x
    change x ∈ D₀ ↔ z (p x.val) ∈ U
    rw [hz]
    exact hd x
  intro _ _ _ f he d _ m _ _ _ X i b
  let : LocallyCompactSpace D₀ := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace D₀ := (k.restrictOpen D₀).toPseudoMetricSpace
  obtain ⟨_, _, hm, _⟩ := @hr inferInstance inferInstance
  obtain ⟨_, _, _, _, _, hmove⟩ := atlas_marked_completion f (k.restrictOpen D₀)
    (fun x => p x.val.val) b he
  have hmark : nativeDiscMarkedLimit i b T G := hmove hm
  exact ⟨hmark, hall i b hmark⟩

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure II V

/-- Specialize the same-row comparison to the actual completion X of S₀.
The family, terminal homeomorphism, variation, smoothing, heat extrema
and graph estimates all refer to this one choice. -/
theorem target_prescribed_family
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
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {p : V → Y} {πC : Y → N} (hs : nativeDiscPointSource h T p πC)
    {W : Type*} {q : W → N} {j : W → V} (l : ∀ s, N → Lp ℝ 2 (vol (h s)))
    {M M' : Scheme.{0}} {π₀ : M ⟶ M'} {rV : V → (Spec (CommRingCat.of ℂ) ⟶ M)}
    {O : TopologicalSpace.Opens V} [PreconnectedSpace O] {k : SmoothRiemannianMetric II O}
    (full : nativeDiscPointFull π₀ rV O (fun x => πC (p x.val)) k T
      (fun s => properRowGap (h s) (l s)))
    (hall : ∀ {W' Z : Type u} [MetricSpace Z] (a : W' → Z) (c : W' → N),
      nativeDiscMarkedLimit a c T (fun s => properRowGap (h s) (l s)) →
      nativeDiscPointCommonLimit h T (πC ∘ p) (fun s => properRowGap (h s) (l s))
        (fun s => vol (h s)) l a c)
    (U : M'.Opens) (z : N → M')
    (hz : ∀ x, z (πC (p x)) = π₀ (rV x (IsLocalRing.closedPoint ℂ))) :
    ∃ D₀ : TopologicalSpace.Opens O,
      (∀ x : O, x ∈ D₀ ↔ π₀ (rV x.val (IsLocalRing.closedPoint ℂ)) ∈ U) ∧
      let S₀ := z ⁻¹' (U : Set M')
      (∀ x : O, x ∈ D₀ ↔ πC (p x.val) ∈ S₀) ∧
      ∀ [ConnectedSpace D₀] [ChartedSpace F S₀] [IsManifold IC ∞ S₀],
      ∀ f : D₀ ≃ₘ⟮IC, IC⟯ S₀, (∀ x, (f x).val = πC (p x.val.val)) →
      let d : S₀ ≃ₘ⟮II, II⟯ D₀ :=
        ⟨f.symm.toEquiv, SchwarzPotential.contMDiff_real_of_complex f.symm.contMDiff,
          SchwarzPotential.contMDiff_real_of_complex f.contMDiff⟩
      let : T2Space S₀ := f.toHomeomorph.t2Space
      let m := Diffeomorph.pullbackMetricCross (k.restrictOpen D₀) d
      let : ConnectedSpace S₀ := f.surjective.connectedSpace f.continuous
      let : LocallyCompactSpace S₀ := Manifold.locallyCompact_of_finiteDimensional II
      let : PseudoMetricSpace S₀ := m.toPseudoMetricSpace
      let X := Completion S₀
      let i := fun x : S₀ => (x : X)
      let b := (Subtype.val : S₀ → N)
      nativeDiscMarkedLimit i b T (fun s => properRowGap (h s) (l s)) ∧
      nativeDiscPointCommonLimit h T (πC ∘ p) (fun s => properRowGap (h s) (l s))
        (fun s => vol (h s)) l i b ∧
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
        EqOn (fun s => properRowGap (h s) (l s)) G (Ioo 0 T) ∧
        nativeDiscMarkedLimit i b T G ∧
        nativeDiscPointCommonLimit g T (πC ∘ p) G (fun s => vol (g s)) r i b ∧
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
  obtain ⟨D₀, hd, ht⟩ := target_common_limit (p := πC ∘ p) full hall U z hz
  refine ⟨D₀, hd, ?_⟩
  intro S₀
  refine ⟨ht.1, ?_⟩
  intro _ _ _ f he d _ m _ _ _ X i b
  obtain ⟨hm, hc⟩ := ht.2 f he
  refine ⟨hm, hc, ?_⟩
  intro I S R hS hQ ν rows
  obtain ⟨hX, hn, e, hei, hu, heq, hR, hsrc, hP, r, hr, hrows, hsm, hdual,
    hord, hj, hv, hcomm, hrest⟩ :=
    prescribed_smooth_family (q := q) (j := j) (i := i) (b := b)
      hτ ha hb hg hh hs l hc hS hQ rows
  have hgap := prescribed_row_gap hr
  have hmark := prescribed_gap_marked (hτ.1.trans hτ.2) hgap hm
  have hactual := native_disc_marking_pointcommonlimit g T (πC ∘ p) e
    (fun s => properRowGap (g s) (r s)) (fun s => vol (g s)) r hj
    (hord e (fun _ => rfl)) hv i b hmark
  exact ⟨hX, hn, e, hei, hu, heq, hR, hsrc, hP, r, hr, hrows, hsm, hdual,
    hgap, hmark, hactual, hord, hj, hv, hcomm, hrest⟩

end MMPCheck

end
