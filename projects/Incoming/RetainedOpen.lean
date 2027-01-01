/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the Chow–Lu terminal open and its marking.
-/
import PrescribedMetricFamily

/-! # The incoming limit on the chosen target open

The resolution can remove additional regular points. Use the full
isomorphism open on the source before selecting the given scheme open
on the target. The native common-limit theorem then uses the completion
of this very restriction, with its original algebraic marking.
-/

noncomputable section

open Set Filter MeasureTheory Manifold Bundle ComplexManifold ComplexManifold.PotentialCurrent
open CategoryTheory AlgebraicGeometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology

namespace MMPCheck

universe u

/-- Forget the intermediate membership in the full isomorphism open. When
the map is an isomorphism over U, this leaves exactly its regular inverse
image. In particular its connectedness transfers to the retained carrier. -/
theorem retained_carrier {V : Type*} [TopologicalSpace V]
    {X X' : Scheme.{0}} (f : X ⟶ X') (z : V → X) (U : X'.Opens) (hu : IsIso (f ∣_ U))
    {O : TopologicalSpace.Opens V}
    (ho : ∀ x, x ∈ O ↔ ∃ D : X'.Opens, f (z x) ∈ D ∧ IsIso (f ∣_ D))
    {D : TopologicalSpace.Opens O} (hd : ∀ x : O, x ∈ D ↔ f (z x.val) ∈ U) :
    ∃ a : D ≃ₜ {x : V // f (z x) ∈ U}, (∀ x : D, (a x).val = x.val.val) ∧
      (ConnectedSpace D ↔ ConnectedSpace {x : V // f (z x) ∈ U}) := by
  let W := {x : V // f (z x) ∈ U}
  let i : W → O := fun x => ⟨x.val, (ho x.val).2 ⟨U, x.property, hu⟩⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  let a : D ≃ₜ W :=
    { toFun := fun x => ⟨x.val.val, (hd x.val).1 x.property⟩
      invFun := fun x => ⟨i x, (hd (i x)).2 x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := hi.subtype_mk _ }
  exact ⟨a, fun _ => rfl, a.connectedSpace_iff⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type u} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V]

attribute [local instance] ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, F)

/-- The full open carries smooth convergence for the supplied family.
On each further open the restricted terminal tensor is the unique limit
of both tangent slots of the restricted metrics. -/
theorem retained_metric_limit {T : ℝ} {h g : ℝ → SmoothRiemannianMetric II V}
    {O : TopologicalSpace.Opens V} {k : SmoothRiemannianMetric II O}
    (hT : 0 < T) (he : EqOn h g (Ioo 0 T))
    (hl : nativeDiscPointLimit (fun t => (h t).restrictOpen O) k T) :
    nativeDiscPointLimit (fun t => (g t).restrictOpen O) k T ∧
    ∀ D : TopologicalSpace.Opens O,
      nativeDiscPointMetricLimit (fun t => (g t).restrictOpen O) T D (k.restrictOpen D) ∧
      ∀ k', nativeDiscPointMetricLimit (fun t => (g t).restrictOpen O) T D k' →
        k' = k.restrictOpen D := by
  have hr : EqOn (fun t => (h t).restrictOpen O) (fun t => (g t).restrictOpen O)
      (Ioo 0 T) := fun _ ht => congrArg (fun m => m.restrictOpen O) (he ht)
  have hs := prescribed_smooth_limit hT hr hl
  refine ⟨hs, ?_⟩
  intro D
  have hd : nativeDiscPointMetricLimit (fun t => (g t).restrictOpen O) T D
      (k.restrictOpen D) := fun x v w => hs.1 x.val v w
  refine ⟨hd, ?_⟩
  intro k' hk'
  apply SmoothRiemannianMetric.ext_inner
  exact fun x v w => tendsto_nhds_unique (hk' x v w) (hd x v w)

variable [SigmaCompactSpace V] [ConnectedSpace V] {N : Type*} [TopologicalSpace N]

/-- Retain the exact inverse image inside O. Distances and volumes agree
for every smooth metric on O. The same proper gaps and rows determine
the common marked limit on the completion of the restricted metric. -/
theorem retained_open [MeasurableSpace V]
    {X X' : Scheme.{0}} {f : X ⟶ X'} {r : V → (Spec (CommRingCat.of ℂ) ⟶ X)}
    {O : TopologicalSpace.Opens V} [PreconnectedSpace O]
    {k : SmoothRiemannianMetric II O} {T : ℝ} {G : ℝ → N → N → ℝ}
    {p : V → N} {h : ℝ → SmoothRiemannianMetric II V}
    {μ : ℝ → Measure V} {l : ∀ s, N → Lp ℝ 2 (μ s)}
    (hf : nativeDiscPointFull f r O (fun x => p x.val) k T G)
    (hall : ∀ {W Z : Type u} [MetricSpace Z] (j : W → Z) (b : W → N),
      nativeDiscMarkedLimit j b T G → nativeDiscPointCommonLimit h T p G μ l j b)
    (U : X'.Opens) :
    ∃ D : TopologicalSpace.Opens O,
      (∀ x : O, x ∈ D ↔ f (r x.val (IsLocalRing.closedPoint ℂ)) ∈ U) ∧
      ∀ [Nonempty D] [PreconnectedSpace D],
      letI : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen II O.isOpen)
      letI : SigmaCompactSpace D := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen II D.isOpen)
      let : LocallyCompactSpace D := Manifold.locallyCompact_of_finiteDimensional II
      let i := (Subtype.val : D → O)
      DenseRange i ∧
      (∀ m : SmoothRiemannianMetric II O,
        letI : MeasurableSpace O := borel O
        letI : BorelSpace O := ⟨rfl⟩
        letI : MeasurableSpace D := borel D
        letI : BorelSpace D := ⟨rfl⟩
        (∀ x y : D, riemannianEDistOf (m.restrictOpen D) x y = riemannianEDistOf m (i x) (i y)) ∧
        MeasurePreserving i (riemannianVolumeMeasure II D (m.restrictOpen D))
          (riemannianVolumeMeasure II O m)) ∧
      let : PseudoMetricSpace D := (k.restrictOpen D).toPseudoMetricSpace
      let j := fun x : D => (x : UniformSpace.Completion D)
      let b := fun x : D => p x.val.val
      nativeDiscMarkedLimit j b T G ∧ nativeDiscPointCommonLimit h T p G μ l j b ∧
      ∀ e : UniformSpace.Completion D ≃ₜ N, (∀ x, e (j x) = b x) → ∀ x y : D,
        dist (e.symm (b x)) (e.symm (b y)) = (riemannianEDistOf k (i x) (i y)).toReal := by
  obtain ⟨D, hd, hret⟩ := hf.2 U
  refine ⟨D, hd, ?_⟩
  intro hn hp
  let : LocallyCompactSpace D := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace D := (k.restrictOpen D).toPseudoMetricSpace
  obtain ⟨hdense, hvol, hmark⟩ := @hret hn hp
  have hcommon := hall (fun x : D => (x : UniformSpace.Completion D))
    (fun x : D => p x.val.val) hmark
  refine ⟨hdense, hvol, hmark, hcommon, ?_⟩
  intro e he x y
  rw [← he x, ← he y, e.symm_apply_apply, e.symm_apply_apply,
    UniformSpace.Completion.dist_eq, dist_edist, (k.restrictOpen D).toPseudoMetricSpace_edist,
    (hvol k).1]

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure II V

/-- Apply the prescribed-solution theorem using the homeomorphism supplied
by the common limit on the chosen completion. Its marking, order, joint
estimate and variation all refer to the same homeomorphism. -/
theorem retained_marked_family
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
    {U X : Type*} [MetricSpace X] {i : U → X} {b : U → N}
    (hc : nativeDiscPointCommonLimit h T (πC ∘ p) (fun s => properRowGap (h s) (l s))
      (fun s => vol (h s)) l i b) :
    let I := RealTimeInterval.openInterval 0 T τ hτ
    let S : SolutionOn (I := II) (M := V) I := { base := { metric := h } }
    let R : SolutionOn (I := II) (M := V) I := { base := { metric := g } }
    IsSolutionOn S → (∃ Q, nativeDiscHeatEvolution S T Q) →
    ProperHeatRows S T q j (πC ∘ p) l →
    ∃ _ : CompactSpace X, ∃ _ : Nonempty X, ∃ e : X ≃ₜ N, (∀ x, e (i x) = b x) ∧
    (∀ u : X → N, Continuous u → (∀ x, u (i x) = b x) → u = e) ∧
    EqOn h g (Ioo 0 T) ∧ IsSolutionOn R ∧ nativeDiscPointSource g T p πC ∧
    (∃ Q, nativeDiscHeatEvolution R T Q) ∧
    ∃ r : ∀ s, N → Lp ℝ 2 (vol (g s)), SameProperRows h g T l r ∧
      ProperHeatRows R T q j (πC ∘ p) r ∧
      let G := fun s => properRowGap (g s) (r s)
      let D := fun y z => dist (e.symm y) (e.symm z)
      nativeDiscPointJoint g T (πC ∘ p) e G ∧
      nativeDiscPointRowVariation (fun s => vol (g s)) r T D ∧
      (∀ {W' Z : Type*} [MetricSpace Z] (a : W' → Z) (c : W' → N),
        nativeDiscMarkedLimit a c T G →
        nativeDiscPointCommonLimit g T (πC ∘ p) G (fun s => vol (g s)) r a c) ∧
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
        markedAt (fun t => (L t).map) (𝓝[<] 0) := by
  intro I S R hS hQ hrows
  obtain ⟨hX, hn, e, hei, hu, _, _, ho, hj, hv, _⟩ := hc
  exact ⟨hX, hn, e, hei, hu,
    prescribed_marked_family hτ ha hb hg hh hs l hj ho hv hS hQ hrows⟩

end MMPCheck

end
