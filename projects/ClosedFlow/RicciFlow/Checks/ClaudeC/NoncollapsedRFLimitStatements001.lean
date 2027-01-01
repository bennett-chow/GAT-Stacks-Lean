import RicciFlow.Bamler.Structure.NoncollapsedRFLimit
import RicciFlow.Bamler.Structure.Thm216WitnessPrime
import RicciFlow.Bamler.MetricFlow.EuclideanFlowTangent
import RicciFlow.Bamler.MetricFlow.PairQuotient
import RicciFlow.Bamler.MetricFlow.PairIntrinsicDistance
import RicciFlow.Bamler.MetricFlow.MeasureZeroSubsets
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel

/-! # Interface check (Claude C): the ConeALE boxes against our §2.3 setting

Every projection the eleven ConeALE box statements use (handoff
`the project notes`, appendix) is `#check`ed on `NoncollapsedRFLimit`, and each box is
stated as a `Prop` with the handoff's binders and quantifier order, verbatim except for the
`theorem … :` header turned into `∀ …,`. Nothing here is proved; this shows that the interface
typechecks. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open scoped NNReal ENNReal
open RicciFlow.Bamler.Structure

namespace BamStructBoxes

section Projections

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

#check (L.flow : Bamler.MetricFlow L.limit.times)
#check (L.limit : Bamler.MetricFlowPair (limitTimes Tinf))
#check (L.limit.times : Set ℝ)
#check L.C
#check (L.J : Set ℝ)
#check (L.toSmoothSeq : SmoothSeq n)
#check fun i => L.g i
#check fun i => L.K i
#check pairFamily L.toSmoothSeq Tinf L.limit
#check (L.nash : ∀ t : L.limit.times, L.flow.Slice t → ℝ → ℝ)
#check (L.limitNash : ℝ → ℝ)
#check (L.regSpacetime : RicciFlow.Geometry.RicciFlowSpacetime L.limit.times L.flow.regularPart)
#check (L.regSpacetime.IsRicciFlat : Prop)
#check (L.regSpacetime.scalar : L.flow.regularPart → ℝ)
#check L.regSpacetime.IsWorldlineOn
#check (L.regSliceVolume : ∀ s : L.limit.times, Set (L.flow.Slice s) → ℝ≥0∞)
#check (L.Thm214Nash : Prop)
#check (L.flow.singularPart : Set L.flow.SpaceTime)
#check L.flow.IsMeasureZeroSubset
#check (L.flow.IsStatic : Prop)
#check (Thm216Witness L : Type 1)
#check fun (W : ℝ) => (Thm218Witness L W : Type 1)
#check fun (Wt : Thm216Witness L) => (Wt.Sm.slice : ∀ t, L.flow.Slice t ≃ᵢ Wt.X)
#check fun (W : ℝ) (Wt : Thm218Witness L W) => (Wt.Sm.phi : ∀ t, L.flow.Slice t → Wt.X)

end Projections

/-- Box #1, `bamStruct_thm_2_16`. -/
def bamStruct_thm_2_16_Statement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (_hRic : L.regSpacetime.IsRicciFlat),
    L.flow.IsStatic ∧ Nonempty (Thm216Witness L)

/-- Box #7, `bamStruct_thm_2_18e`. -/
def bamStruct_thm_2_18e_Statement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ)
    (_hW : ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W)
    (h1 : (-1 : ℝ) ∈ L.limit.times),
    ∃ Wt : Thm218Witness L W,
      ∀ (x : Wt.X) (lam : ℕ → ℝ≥0) [hlam : ∀ j, NeZero (lam j)],
        Tendsto (fun j => (lam j : ℝ)) atTop atTop →
        ∀ (X' : Type) [MetricSpace X'] [CompleteSpace X'] [ProperSpace X'] (x' : X'),
          ConeALE.PointedGHConverges (X := fun j => ScaledMetric (lam j) Wt.X)
            (fun _ => ScaledMetric.mk x) x' →
          ∀ y : L.flow.Slice ⟨-1, h1⟩, Wt.Sm.phi ⟨-1, h1⟩ y = x →
            ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ Q : Bamler.MetricFlowPair.{0} (Iic (0 : ℝ)),
              @Bamler.MetricFlow.IsTangentFlowAlong _ L.flow ⟨-1, h1⟩ y Q (lam ∘ g)
                (fun j => hlam (g j)) ∧ Q.IsFullyDefinedOn (Iic 0) ∧
              Q.flow.IsFutureContinuous ∧
              Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn n) ∧
              ∃ (_ : MeasurableSpace X') (_ : BorelSpace X'),
                Nonempty (Bamler.MetricFlow.StaticConeModel
                  (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).flow X')

/-- Box #6, `bamStruct_thm_2_5`. -/
def bamStruct_thm_2_5_Statement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hI : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.OrdConnected)
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (hcompat : Bamler.MetricFlow.SmoothConvergence.RegularPartsCompatible
      (pairFamily L.toSmoothSeq Tinf L.limit)),
    ∀ x : L.flow.SpaceTime, x ∈ L.flow.regularPart →
      Bamler.MetricFlow.SmoothConvergence.IsSmoothAt
        (P := pairFamily L.toSmoothSeq Tinf L.limit) L.C (∅ : Set ℝ) hI hIn hcompat x

/-- Box #9, `bamStruct_thm_2_6`. -/
def bamStruct_thm_2_6_Statement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (t : L.limit.times) (x : L.flow.Slice t)
    (Q : Bamler.MetricFlowPair.{0} (Iic (0 : ℝ))) (_hQ : L.flow.IsTangentFlowAt t x Q),
    (∃ Q' : Bamler.MetricFlowPair.{0} (Iic (0 : ℝ)),
        (∀ T : ℝ, 0 < T →
          Bamler.MetricFlowPair.fDistance (Q.restrict (Icc_subset_Iic_self : Icc (-T) 0 ⊆ _))
            (Q'.restrict (Icc_subset_Iic_self : Icc (-T) 0 ⊆ _)) ∅ = 0) ∧
        (Q'.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).flow.IsMetricSoliton
          (Q'.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).conjugate) ∧
      ((⟨t, x⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart →
        ∀ T : ℝ, 0 < T →
          Bamler.MetricFlowPair.fDistance (Q.restrict (Icc_subset_Iic_self : Icc (-T) 0 ⊆ _))
            ((Bamler.gaussianSoliton n).restrict (Icc_subset_Iic_self : Icc (-T) 0 ⊆ _)) ∅ = 0) ∧
      (Q.IsAEIsometricOn (Bamler.gaussianSoliton n) ∅ →
        (⟨t, x⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart)

/-- Box #2, `bamStruct_add_2_7`. -/
def bamStruct_add_2_7_Statement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    L.Thm214Nash ∧
    ∀ (t : L.limit.times) (x : L.flow.Slice t) (Q : Bamler.MetricFlowPair.{0} (Iic (0 : ℝ))),
      L.flow.IsTangentFlowAt t x Q →
      ∃ (Y₀' τ₀' : ℝ) (L' : NoncollapsedRFLimit n Y₀' τ₀' ⊤),
        ∀ a b : ℝ, a < b → ∀ hb : b < 0,
          Bamler.MetricFlowPair.fDistance
            (L'.limit.restrict (Icc_subset_limitTimes_top (a := a) hb))
            (Q.restrict (Icc_subset_Iic_zero (a := a) hb)) ∅ = 0

/-- Box #5, `bamStruct_thm_2_18`. -/
def bamStruct_thm_2_18_Statement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ)
    (_hW : ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W),
    Nonempty (Thm218Witness L W)

/-- Box #10, `bamStruct_thm_2_16e`. -/
def bamStruct_thm_2_16e_Statement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (_hRic : L.regSpacetime.IsRicciFlat),
    ∃ Wt : Thm216Witness L,
      (∀ (x : Wt.X) (lam : ℕ → ℝ≥0) [∀ j, NeZero (lam j)],
        Tendsto (fun j => (lam j : ℝ)) atTop atTop →
        ∀ (X' : Type) [MetricSpace X'] [CompleteSpace X'] [ProperSpace X'] (x' : X'),
          ConeALE.PointedGHConverges (X := fun j => ScaledMetric (lam j) Wt.X)
            (fun _ => ScaledMetric.mk x) x' → IsMetricCone x') ∧
      FlowTangentCorrespondence n L.flow Wt.X (fun t y => Wt.Sm.slice t y)

/-- Box #1′: box #1 with `Thm216Witness'` (Claim 22.9(a) in the (22.5′) form; the printed
form is false for `T_∞ = ∞`, Lane A 2026-11-29). -/
def bamStruct_thm_2_16_Statement' : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (_hRic : L.regSpacetime.IsRicciFlat),
    L.flow.IsStatic ∧ Nonempty (Thm216Witness' L)

/-- Box #10′: box #10 with `Thm216Witness'` (Claim 22.9(a) in the (22.5′) form). -/
def bamStruct_thm_2_16e_Statement' : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (_hRic : L.regSpacetime.IsRicciFlat),
    ∃ Wt : Thm216Witness' L,
      (∀ (x : Wt.X) (lam : ℕ → ℝ≥0) [∀ j, NeZero (lam j)],
        Tendsto (fun j => (lam j : ℝ)) atTop atTop →
        ∀ (X' : Type) [MetricSpace X'] [CompleteSpace X'] [ProperSpace X'] (x' : X'),
          ConeALE.PointedGHConverges (X := fun j => ScaledMetric (lam j) Wt.X)
            (fun _ => ScaledMetric.mk x) x' → IsMetricCone x') ∧
      FlowTangentCorrespondence n L.flow Wt.X (fun t y => Wt.Sm.slice t y)

/-- Box #11, `bamStruct_lemma_22_2_worldline` (with source correction SC-1). -/
def bamStruct_lemma_22_2_worldline_Statement : Prop :=
  ∀ (n : ℕ) [NeZero n] (Y₀ τ₀ : ℝ),
    ∀ ε > (0 : ℝ), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (s t : L.limit.times) (hst : s < t)
      (γ : ℝ → L.flow.regularPart) (x : L.flow.Slice t) (y : L.flow.Slice s),
      ENNReal.ofReal (ε - s) < Tinf →
      L.regSpacetime.IsWorldlineOn γ (Icc (s : ℝ) t) →
      ((γ t : L.flow.SpaceTime) = ⟨t, x⟩) → ((γ s : L.flow.SpaceTime) = ⟨s, y⟩) →
      let Λ := ∫ τ in (0 : ℝ)..((t : ℝ) - s),
        Real.sqrt τ * L.regSpacetime.scalar (γ ((t : ℝ) - τ))
      let N := L.nash t x ((t : ℝ) - s)
      let r := C * Real.sqrt (1 + Λ / (2 * Real.sqrt ((t : ℝ) - s)) - N) *
        Real.sqrt ((t : ℝ) - s)
      -- (22.3)
      (4 * Real.pi * ((t : ℝ) - s)) ^ (-(n : ℝ) / 2) *
          Real.exp (-(Λ / (2 * Real.sqrt ((t : ℝ) - s)))) ≤
        L.flow.regularPartHeatKernel ⟨t, x⟩ ⟨s, y⟩ ∧
      -- radicand of `r`: presupposed by Bamler's formula
      (0 ≤ 1 + Λ / (2 * Real.sqrt ((t : ℝ) - s)) - N →
        -- (22.4)
        ProbabilityMeasure.wassersteinOne
            (⟨Measure.dirac y, inferInstance⟩ : ProbabilityMeasure (L.flow.Slice s))
            (L.flow.kernelProbability s t hst.le x) ≤ ENNReal.ofReal r ∧
        -- (22.5), corrected (SC-1): ball at time `s` about `y = γ(s)`
        ENNReal.ofReal (c * Real.exp N * r ^ n) ≤ L.regSliceVolume s (ball y r))

/-- Box #11′, `bamStruct_lemma_22_2_worldline` with SC-1 and the corrected (22.5′):
`(t - s) ^ (n / 2)` replaces the printed `r ^ n`, which is false (Bryant tip worldline;
`the project notes`). Added 2026-11-29; the unprimed box is kept. -/
def bamStruct_lemma_22_2_worldline_Statement' : Prop :=
  ∀ (n : ℕ) [NeZero n] (Y₀ τ₀ : ℝ),
    ∀ ε > (0 : ℝ), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (s t : L.limit.times) (hst : s < t)
      (γ : ℝ → L.flow.regularPart) (x : L.flow.Slice t) (y : L.flow.Slice s),
      ENNReal.ofReal (ε - s) < Tinf →
      L.regSpacetime.IsWorldlineOn γ (Icc (s : ℝ) t) →
      ((γ t : L.flow.SpaceTime) = ⟨t, x⟩) → ((γ s : L.flow.SpaceTime) = ⟨s, y⟩) →
      let Λ := ∫ τ in (0 : ℝ)..((t : ℝ) - s),
        Real.sqrt τ * L.regSpacetime.scalar (γ ((t : ℝ) - τ))
      let N := L.nash t x ((t : ℝ) - s)
      let r := C * Real.sqrt (1 + Λ / (2 * Real.sqrt ((t : ℝ) - s)) - N) *
        Real.sqrt ((t : ℝ) - s)
      -- (22.3)
      (4 * Real.pi * ((t : ℝ) - s)) ^ (-(n : ℝ) / 2) *
          Real.exp (-(Λ / (2 * Real.sqrt ((t : ℝ) - s)))) ≤
        L.flow.regularPartHeatKernel ⟨t, x⟩ ⟨s, y⟩ ∧
      -- radicand of `r`: presupposed by Bamler's formula
      (0 ≤ 1 + Λ / (2 * Real.sqrt ((t : ℝ) - s)) - N →
        -- (22.4)
        ProbabilityMeasure.wassersteinOne
            (⟨Measure.dirac y, inferInstance⟩ : ProbabilityMeasure (L.flow.Slice s))
            (L.flow.kernelProbability s t hst.le x) ≤ ENNReal.ofReal r ∧
        -- (22.5′), corrected (SC-1): ball at time `s` about `y = γ(s)`
        ENNReal.ofReal (c * Real.exp N * ((t : ℝ) - s) ^ ((n : ℝ) / 2)) ≤
          L.regSliceVolume s (ball y r))

/-- Box #8, `bamStruct_thm_2_4b`. -/
def bamStruct_thm_2_4b_Statement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (t : L.limit.times),
    L.flow.IsMeasureZeroSubset t
      {x : L.flow.Slice t | (⟨t, x⟩ : L.flow.SpaceTime) ∈ L.flow.singularPart}

/-- Box #3, `bamStruct_thm_2_10`. -/
def bamStruct_thm_2_10_Statement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (t' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).times)
    (x' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.Slice (t' o))
    (_hconv : L.C.PointConvergesWithin t' x' ∅)
    (τ : ℝ) (_hτ : 0 < τ) (_hτT : ENNReal.ofReal (τ - (t' none : ℝ)) < Tinf),
    Tendsto (fun i : ℕ => RicciFlow.Bamler.Entropy.pointedNashEntropy (L.g i) (L.K i)
        ((t' (some i) : ℝ) - τ) (t' (some i)) (x' (some i)).val)
      atTop (𝓝 (L.nash (t' none) (x' none) τ))

/-- Box #4, `bamStruct_thm_2_11`. -/
def bamStruct_thm_2_11_Statement : Prop :=
  ∀ (n : ℕ) [NeZero n],
    ∃ εn : ℝ, 0 < εn ∧
    ∀ {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
      (t : L.limit.times) (x : L.flow.Slice t) (N0 : ℝ),
      Tendsto (fun τ => L.nash t x τ) (𝓝[>] 0) (𝓝 N0) →
      -- first assertion
      (∀ (Q : Bamler.MetricFlowPair.{0} (Iic (0 : ℝ))) (hQ : Q.HasSingletonSlice 0),
        L.flow.IsTangentFlowAt t x Q → Q.IsFullyDefinedOn (Iic 0) →
          Q.flow.IsFutureContinuous → Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn n) →
          (∀ τ > (0 : ℝ), Q.basedNash n hQ τ = N0) ∧
            Tendsto (fun τ => Q.basedNash n hQ τ) (𝓝[>] 0) (𝓝 N0)) ∧
      -- the `ε_n`-gap
      (-εn ≤ N0 → N0 = 0 ∧ (⟨t, x⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart)

end BamStructBoxes

#print axioms RicciFlow.Bamler.Structure.isMetricCone_tip
#print axioms RicciFlow.Bamler.Structure.hasMinkowskiDimLE_empty
#print axioms RicciFlow.Bamler.Structure.limitTimes_nontrivial
#print axioms RicciFlow.Bamler.Structure.NoncollapsedRFLimit.times_eq
#print axioms BamStructBoxes.bamStruct_thm_2_16_Statement
#print axioms BamStructBoxes.bamStruct_thm_2_11_Statement
#print axioms BamStructBoxes.bamStruct_lemma_22_2_worldline_Statement'
#print axioms BamStructBoxes.bamStruct_thm_2_16_Statement'
#print axioms BamStructBoxes.bamStruct_thm_2_16e_Statement'
