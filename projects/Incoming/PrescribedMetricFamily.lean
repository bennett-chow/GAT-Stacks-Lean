/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming metric identification.
-/
import PrescribedMetricHeat
import IncomingFamily

/-! # The marked incoming family and heat formula for the supplied solution

Apply the native witnesses on the regular locus after the affine frame has
been supplied. The comparison is with the given contraction on every
positive proper slice. The variable in the signed family is t = s - T.
-/

noncomputable section

open Set Filter MeasureTheory Manifold Bundle ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology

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
theorem prescribed_marked_family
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
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] {e : X ≃ₜ N}
    {W : Type*} {q : W → N} {j : W → V}
    (l : ∀ s, N → Lp ℝ 2 (vol (h s)))
    (hj : nativeDiscPointJoint h T (πC ∘ p) e (fun s => properRowGap (h s) (l s)))
    (ho : nativeDiscPointOrdered T (fun s => properRowGap (h s) (l s))
      (fun y z => dist (e.symm y) (e.symm z)))
    (hv : nativeDiscPointRowVariation (fun s => vol (h s)) l T
      (fun y z => dist (e.symm y) (e.symm z))) :
    let I := RealTimeInterval.openInterval 0 T τ hτ
    let S : SolutionOn (I := II) (M := V) I := { base := { metric := h } }
    let R : SolutionOn (I := II) (M := V) I := { base := { metric := g } }
    IsSolutionOn S → (∃ Q, nativeDiscHeatEvolution S T Q) →
    ProperHeatRows S T q j (πC ∘ p) l →
    EqOn h g (Ioo 0 T) ∧ IsSolutionOn R ∧ nativeDiscPointSource g T p πC ∧
    (∃ Q, nativeDiscHeatEvolution R T Q) ∧
    ∃ r : ∀ s, N → Lp ℝ 2 (vol (g s)), SameProperRows h g T l r ∧
      ProperHeatRows R T q j (πC ∘ p) r ∧
      let G := fun s => properRowGap (g s) (r s)
      let D := fun y z => dist (e.symm y) (e.symm z)
      nativeDiscPointJoint g T (πC ∘ p) e G ∧
      nativeDiscPointRowVariation (fun s => vol (g s)) r T D ∧
      (∀ {U Z : Type*} [MetricSpace Z] (i : U → Z) (b : U → N),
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
        markedAt (fun t => (L t).map) (𝓝[<] 0) := by
  intro I S R hS hQ hrows
  have hT : 0 < T := hτ.1.trans hτ.2
  have he := prescribed_metric_zero ha hb hg hh
  have hR : IsSolutionOn R := IsSolutionOn.congr_metric (D := I) (g := h) (h := g) hS he
  have hsrc := prescribed_source he hs
  obtain ⟨Q, hQ⟩ := hQ
  have hQ' := prescribed_heat_evolution (A := S) (B := R) he hQ
  obtain ⟨r, hr⟩ := prescribed_rows he l
  have hrows' := prescribed_heat_rows (A := S) (B := R) he hr hrows
  refine ⟨he, hR, hsrc, ⟨Q, hQ'⟩, r, hr, hrows', ?_⟩
  intro G D
  obtain ⟨hj', hv', hcommon⟩ := prescribed_row_limit hT he hr hj ho hv
  have ho' := prescribed_gap_ordered (prescribed_row_gap hr) ho
  refine ⟨hj', hv', hcommon, fun y z => (ho' y z).2.1, ?_,
    (incoming_family g T hT p πC e G hsrc hj').2⟩
  intro s ht
  have hdual := (hrows'.2.1 Q hQ' s ht).2
  exact fun y z => (hdual.2.2 y z).1

end MMPCheck

end
