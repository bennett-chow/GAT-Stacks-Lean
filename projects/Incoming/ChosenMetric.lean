/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming metric identification.
-/
import IncomingOnOpen
import TargetCommonLimit
import RetainedSmooth

/-! # The sharp marked estimates on the completion of the chosen open

The proper-time heat rows are those of the regular locus. Their gaps
identify the two terminal distances and the new graph uses the actual
target marking.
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

local notation "IC" => 𝓘(ℂ, F)

/-- The heat and metric conclusions with the canonical labels on a fixed
completion X. The space of initial data remains V. -/
def ChosenHeat {T τ : ℝ} (hτ : τ ∈ Ioo 0 T) (g : ℝ → SmoothRiemannianMetric II V)
    (p : V → Y) (πC : Y → N) (q : W → N) (j : W → V) {S X : Type} [MetricSpace X]
    (i : S → X) (b : S → N) : Prop :=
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
    nativeDiscMarkedLimit i b T G ∧
    nativeDiscPointCommonLimit g T (πC ∘ p) G (fun s => vol (g s)) r i b ∧
    (∀ a b, D a b = limUnder (𝓝[<] T) (fun s => G s a b)) ∧
    nativeDiscPointJoint g T (πC ∘ p) e G ∧
    nativeDiscPointRowVariation (fun s => vol (g s)) r T D ∧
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

/-- Prescribe a target open. Supply the chart identification on the full
inverse image, independently of all metric and heat data. -/
theorem chosen_metric [CompactSpace Y]
    {T τ : ℝ} {hτ : τ ∈ Ioo 0 T} {g : ℝ → SmoothRiemannianMetric II V}
    {π₀ : M ⟶ M'} {rV : V → (Spec (CommRingCat.of ℂ) ⟶ M)}
    {p : V → Y} {πC : Y → N} {q : W → N} {j : W → V}
    {O : TopologicalSpace.Opens V} [PreconnectedSpace O] {k : SmoothRiemannianMetric II O}
    (hin : IncomingOnOpen hτ g π₀ rV p πC q j O k)
    (U : M'.Opens) (z : N → M')
    (hz : ∀ x, z (πC (p x)) = π₀ (rV x (IsLocalRing.closedPoint ℂ))) :
    let S := z ⁻¹' (U : Set M')
    ∀ [ChartedSpace F S] [IsManifold IC ∞ S] [ConnectedSpace S],
    (∀ D₀ : TopologicalSpace.Opens O,
      (∀ x : O, x ∈ D₀ ↔ π₀ (rV x.val (IsLocalRing.closedPoint ℂ)) ∈ U) →
      ConnectedSpace D₀ ∧ ∃ f : D₀ ≃ₘ⟮IC, IC⟯ S, ∀ x, (f x).val = πC (p x.val.val)) →
    ∃ D₀ : TopologicalSpace.Opens O,
      (∀ x : O, x ∈ D₀ ↔ π₀ (rV x.val (IsLocalRing.closedPoint ℂ)) ∈ U) ∧
      nativeDiscPointLimit (fun s => ((g s).restrictOpen O).restrictOpen D₀)
        (k.restrictOpen D₀) T ∧
      ∃ f : D₀ ≃ₘ⟮IC, IC⟯ S, (∀ x, (f x).val = πC (p x.val.val)) ∧
      let d : S ≃ₘ⟮II, II⟯ D₀ :=
        ⟨f.symm.toEquiv, SchwarzPotential.contMDiff_real_of_complex f.symm.contMDiff,
          SchwarzPotential.contMDiff_real_of_complex f.contMDiff⟩
      let : T2Space S := f.toHomeomorph.t2Space
      let m := Diffeomorph.pullbackMetricCross (k.restrictOpen D₀) d
      let : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional II
      let : PseudoMetricSpace S := m.toPseudoMetricSpace
      let X := UniformSpace.Completion S
      let i := fun x : S => (x : X)
      let b := (Subtype.val : S → N)
      ChosenHeat hτ g p πC q j i b := by
  intro S _ _ _ chart
  obtain ⟨hk, _, _, e₀, _, _, sol, src, heat, r, proper, smooth, dual, full, _, _,
    joint, _, hall, hsup, hmax, _⟩ := hin
  obtain ⟨D₀, hd, _, hmove⟩ :=
    target_common_limit (p := πC ∘ p) full hall U z hz
  obtain ⟨conn, f, hf⟩ := chart D₀ hd
  refine ⟨D₀, hd, retained_smooth hk D₀, f, hf, ?_⟩
  intro d' hT₂ m' lc pm X₀ inj mark₀
  have moved := hmove f hf
  obtain ⟨ht, hn, e, hei, hu, hdist, _, _, hj, hv, _⟩ := moved.2
  let G := fun s => properRowGap (g s) (r s)
  obtain ⟨_, L, rep, marked⟩ :=
    incoming_family g T (hτ.1.trans hτ.2) p πC e G src hj
  refine ⟨ht, hn, e, hei, hu, sol, src, heat, r, proper, smooth, dual, moved.1, moved.2,
    fun a b => congrFun (congrFun hdist a) b, hj, hv, ?_, hmax, L, rep, marked,
    one_side_estimates (fun t => (L t).map) (fun t => (L t).onto) (𝓝[<] 0) marked⟩
  intro a b
  have heq := congrFun (congrFun (joint.1.trans hdist.symm) a) b
  exact Eq.mp (congrArg (IsLUB ((fun s => G s a b) '' Ioo 0 T)) heq) (hsup a b)

end MMPCheck
end
