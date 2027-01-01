/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1545b

/-! # Restriction-branch support rows with bounded pole times

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (l.5245),
Theorem 15.45(b), Claim `Cl_rrm_RRstar_conv` (a) (l.4764) and `Lem_tdrrm` (g) (l.4752).

An add-only repair of `NashSupportRow` (`NashTransferCore.lean`), whose `realize` field has
two defects:

1. its first disjunct `HEq P (support pair)` relates pairs over different index types and
   yields no usable description of `P`;
2. nothing bounds the pole times `top_k` above the limit times, while the Nash lower bounds
   downstream (Bamler I, Corollary 5.11 and Theorem 5.9) degrade as `top_k - t(x_k)` grows.

* `NashSupportRow' E τ₀ Y₀ P`: the same data, with `realize` the restriction branch only.
* `NashSupportRow'.toNashSupportRow`: the projection to the old structure (second disjunct).
* `MetricFlowPair.restrict_self_of_times_eq`: a pair over `I` defined at all of `I` is its own
  restriction to `I`, so whole rows are restriction-branch rows
  (`NashSupportRow'.point_spec_self`).
* Primed statements: each old statement with `ρ : ∀ k, NashSupportRow' …` and the bound
  `hTop : ∃ T, ∀ k, (ρ k).top ≤ T`. Each old statement implies its primed form
  (`*_prime_of_old`), and the old closures hold for the primed forms over primed children.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u uE

/-! ## Restriction of a pair to its own ambient set -/

namespace Bamler.MetricFlow

/-- Restricting a flow along an equality of time sets is heterogeneously the flow itself. -/
theorem restrict_heq_of_eq {T T' : Set ℝ} (F : MetricFlow.{u} T) (h : T' ⊆ T) (e : T' = T) :
    HEq (F.restrict h) F := by
  subst e
  rfl

/-- Restricting a conjugate heat flow along an equality of time sets is itself. -/
theorem conjugate_restrict_heq_of_eq {T T' : Set ℝ} (F : MetricFlow.{u} T)
    (μ : F.ConjugateHeatFlow) (h : T' ⊆ T) (e : T' = T) :
    HEq (μ.restrict F h) μ := by
  subst e
  rfl

/-- A space-time point of a restriction along an equality of time sets is the same point. -/
theorem spaceTime_restrict_heq_of_eq {T T' : Set ℝ} (F : MetricFlow.{u} T) (h : T' ⊆ T)
    (e : T' = T) (z : (F.restrict h).SpaceTime) :
    HEq z (⟨⟨z.time.1, h z.time.2⟩, z.point⟩ : F.SpaceTime) := by
  subst e
  rfl

end Bamler.MetricFlow

namespace Bamler.MetricFlowPair

/-- **A pair defined at every ambient time is its own restriction.** -/
theorem restrict_self_of_times_eq {I : Set ℝ} (P : MetricFlowPair.{u} I) (hP : P.times = I) :
    P.restrict subset_rfl = P := by
  obtain ⟨times, subset, null_compl, flow, conjugate, fullSupport⟩ := P
  dsimp only at hP
  subst hP
  have e : times ∩ times = times := inter_self times
  unfold MetricFlowPair.restrict
  dsimp only
  exact (MetricFlowPair.mk.injEq ..).mpr ⟨e, MetricFlow.restrict_heq_of_eq flow _ e,
    MetricFlow.conjugate_restrict_heq_of_eq flow conjugate _ e⟩

end Bamler.MetricFlowPair

namespace RicciFlow.Bamler.Structure

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **A noncollapsed support row, restriction branch.** The data of `NashSupportRow`, with `P`
the restriction to `I ⊆ D` of the support pair of the conjugate heat kernel based at the pole
`p` (at the greatest time `t₀` of the closed connected Ricci flow `(M, (g_t)_{t ∈ D})`), and
`point` the inclusion. Whole rows are the case `I = D`
(`MetricFlowPair.restrict_self_of_times_eq`). -/
structure NashSupportRow' (τ₀ Y₀ : ℝ) {I : Set ℝ} (P : MetricFlowPair.{u} I) where
  /-- The closed manifold. -/
  M : Type u
  [topology : TopologicalSpace M]
  [charted : ChartedSpace E M]
  [smooth : IsManifold 𝓘(ℝ, E) ∞ M]
  [t2 : T2Space M]
  [compact : CompactSpace M]
  [connected : ConnectedSpace M]
  /-- The time domain. -/
  D : Set ℝ
  ordConnected : D.OrdConnected
  /-- The metrics. -/
  metric : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M
  isRicciFlowOn : RicciFlow.Geometry.Flow.IsRicciFlowOn metric D
  /-- The full heat kernel. -/
  kernel : KernelFunction M
  isKernel : IsEvolvingHeatKernelOn metric D kernel
  /-- The pole time, the greatest time of the domain. -/
  top : ℝ
  isGreatest : IsGreatest D top
  /-- The pole. -/
  pole : M
  /-- The ambient times of `P` are times of the flow. -/
  ambient_subset : I ⊆ D
  /-- The noncollapsing time is a time of the flow. -/
  noncollapsed_mem : top - τ₀ ∈ D
  /-- The noncollapsing bound at the pole. -/
  noncollapsed : -Y₀ ≤ pointedNashEntropy metric kernel (top - τ₀) top pole
  /-- The point map. -/
  point : P.flow.SpaceTime → M
  /-- `P` is the restriction of the support pair to `I`, and `point` is the inclusion. -/
  realize :
    P = (MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn ordConnected isRicciFlowOn isKernel).conjugateHeatKernelOfGreatest
          isGreatest pole)).restrict ambient_subset ∧
      ∀ (z : P.flow.SpaceTime) (z' : ((MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn ordConnected isRicciFlowOn isKernel).conjugateHeatKernelOfGreatest
          isGreatest pole)).restrict ambient_subset).flow.SpaceTime),
        HEq z z' → point z = z'.point.val

attribute [instance] NashSupportRow'.topology NashSupportRow'.charted NashSupportRow'.smooth
  NashSupportRow'.t2 NashSupportRow'.compact NashSupportRow'.connected

variable {E}

namespace NashSupportRow'

variable {τ₀ Y₀ : ℝ} {I : Set ℝ} {P : MetricFlowPair.{u} I}

/-- **The projection to the old structure**, through the restriction disjunct. -/
def toNashSupportRow (ρ : NashSupportRow'.{u} E τ₀ Y₀ P) : NashSupportRow.{u} E τ₀ Y₀ P where
  M := ρ.M
  D := ρ.D
  ordConnected := ρ.ordConnected
  metric := ρ.metric
  isRicciFlowOn := ρ.isRicciFlowOn
  kernel := ρ.kernel
  isKernel := ρ.isKernel
  top := ρ.top
  isGreatest := ρ.isGreatest
  pole := ρ.pole
  ambient_subset := ρ.ambient_subset
  noncollapsed_mem := ρ.noncollapsed_mem
  noncollapsed := ρ.noncollapsed
  point := ρ.point
  realize := Or.inr ρ.realize

/-- Bamler's curvature radius `r_Rm` of a row at the row point of a space-time point. -/
def radius (ρ : NashSupportRow'.{u} E τ₀ Y₀ P) (z : P.flow.SpaceTime) : ℝ≥0∞ :=
  ρ.toNashSupportRow.radius z

/-- **Whole rows satisfy the point clause of the restriction branch.** For a pair `Q` defined
at every ambient time and the restriction `Q.restrict subset_rfl`, heterogeneously equal points
have the same underlying point; this is the shape of the point clause of `realize` when
`P = Q`, `I = D`. -/
theorem point_spec_self {D : Set ℝ} (Q : MetricFlowPair.{u} D) (hQ : Q.times = D)
    (z : Q.flow.SpaceTime) (z' : (Q.restrict subset_rfl).flow.SpaceTime) (h : HEq z z') :
    z = ⟨⟨z'.time.1, z'.time.2.2⟩, z'.point⟩ := by
  have e : D ∩ Q.times = Q.times := by rw [hQ, inter_self]
  exact eq_of_heq (h.trans
    (MetricFlow.spaceTime_restrict_heq_of_eq Q.flow inter_subset_right e z'))

end NashSupportRow'

/-! ## Primed statements -/

variable (E) in
/-- **The Nash-entropy transfer core, primed**: `NashTransferCoreStatement` for
restriction-branch rows with bounded pole times. -/
def NashTransferCoreStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ),
    Setting P C W (bamlerHn (Module.finrank ℝ E)) →
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ X : ∀ o, (P o).flow.SpaceTime, X none ∈ (P none).flow.regularPart →
      (∃ s ∈ I none, ((X none).time : ℝ) < s) →
      C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W →
      ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop,
        Icc (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ⊆ (ρ k).D ∧
        -ε ≤ pointedNashEntropy (ρ k).metric (ρ k).kernel
          (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ((ρ k).point (X (some k)))

variable (E) in
/-- **Child (a), primed**: `NashTransferEntropyConvergenceStatement` for restriction-branch
rows with bounded pole times (Bamler III `Thm_NN_in_limit` (a), l.5251). -/
def NashTransferEntropyConvergenceStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ (X : ∀ o, (P o).flow.SpaceTime) (r : ℝ), 0 < r →
      ∀ hbase : ((X none).time : ℝ) - r ^ 2 ∈ (P none).times,
      C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W →
      (P none).flow.kernel ⟨_, hbase⟩ (X none).time
          (show ((X none).time : ℝ) - r ^ 2 ≤ (X none).time from sub_le_self _ (sq_nonneg r))
          (X none).point
          {y | (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∉
            smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 →
      Tendsto (fun k => pointedNashEntropy (ρ k).metric (ρ k).kernel
          (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ((ρ k).point (X (some k))))
        atTop (𝓝 (limitPointedNash (P none).flow (Module.finrank ℝ E) (X none) (r ^ 2)))

variable (E) in
/-- **Child (c), primed**: `NashTransferSmallScaleStatement` for restriction-branch rows with
bounded pole times (Bamler III `Thm_NN_in_limit` (c), l.5256). -/
def NashTransferSmallScaleStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ z : (P none).flow.SpaceTime, z ∈ (P none).flow.regularPart →
      (∃ s ∈ I none, (z.time : ℝ) < s) →
      ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∃ hbase : (z.time : ℝ) - r ^ 2 ∈ (P none).times,
        (P none).flow.kernel ⟨_, hbase⟩ z.time
            (show (z.time : ℝ) - r ^ 2 ≤ z.time from sub_le_self _ (sq_nonneg r)) z.point
            {y | (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∉
              smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 ∧
        -ε ≤ limitPointedNash (P none).flow (Module.finrank ℝ E) z (r ^ 2)

variable (E) in
/-- **Theorem 15.45(b), primed**: `Thm1545bStatement` for restriction-branch rows with bounded
pole times (Bamler III `Thm_NN_in_limit` (b), l.5245–5256). -/
def Thm1545bStatement' : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ R : (P none).flow.SpaceTime → ℝ≥0∞,
      (∀ X : ∀ o, (P o).flow.SpaceTime, (∃ s ∈ I none, ((X none).time : ℝ) < s) →
        C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W →
        Tendsto (fun k => (ρ k).radius (X (some k))) atTop (𝓝 (R (X none)))) →
    ∀ (x : (P none).flow.SpaceTime) (r : ℝ), 0 < r → (∃ s ∈ I none, (x.time : ℝ) < s) →
      ∀ hwin : Icc ((x.time : ℝ) - r ^ 2) x.time ⊆ (P none).times,
      (P none).flow.kernel ⟨_, hwin ⟨le_rfl, sub_le_self _ (sq_nonneg r)⟩⟩ x.time
          (show (x.time : ℝ) - r ^ 2 ≤ x.time from sub_le_self _ (sq_nonneg r)) x.point
          {y | (⟨⟨_, hwin ⟨le_rfl, sub_le_self _ (sq_nonneg r)⟩⟩, y⟩ :
              (P none).flow.SpaceTime) ∉
            smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 →
      -ε₀ ≤ limitPointedNash (P none).flow (Module.finrank ℝ E) x (r ^ 2) →
      x ∈ smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' ∧
        ENNReal.ofReal (ε₀ * r) ≤ R x

variable (E) in
/-- **Theorem 15.45(b), intrinsic form, primed**: `Thm1545bIntrinsicStatement` for
restriction-branch rows with bounded pole times. -/
def Thm1545bIntrinsicStatement' : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ (x : (P none).flow.SpaceTime) (r : ℝ), 0 < r → (∃ s ∈ I none, (x.time : ℝ) < s) →
      ∀ hwin : Icc ((x.time : ℝ) - r ^ 2) x.time ⊆ (P none).times,
      (P none).flow.kernel ⟨_, hwin ⟨le_rfl, sub_le_self _ (sq_nonneg r)⟩⟩ x.time
          (show (x.time : ℝ) - r ^ 2 ≤ x.time from sub_le_self _ (sq_nonneg r)) x.point
          {y | (⟨⟨_, hwin ⟨le_rfl, sub_le_self _ (sq_nonneg r)⟩⟩, y⟩ :
              (P none).flow.SpaceTime) ∉
            smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 →
      -ε₀ ≤ limitPointedNash (P none).flow (Module.finrank ℝ E) x (r ^ 2) →
      x ∈ smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' ∧
        ∃ h : x ∈ (P none).flow.regularPart, ∃ Tstar ∈ Ioc (0 : ℝ) ((ε₀ * r) ^ 2),
          let 𝓢 := (P none).flow.regularPartSpacetime (hS.ordConnected_times none) (hIn none)
            (hS.regularPartsCompatible' none)
          Subtype.val '' 𝓢.extendedOpenParabolicNbhd ⟨x, h⟩ (ENNReal.ofReal (ε₀ * r)) Tstar ⊆
              smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' ∧
            𝓢.IsExtendedOpenUnscathed ⟨x, h⟩ (ENNReal.ofReal (ε₀ * r)) Tstar ∧
            𝓢.RmBoundedOn (𝓢.extendedOpenParabolicNbhd ⟨x, h⟩ (ENNReal.ofReal (ε₀ * r)) Tstar)
              ((ε₀ * r) ^ 2)⁻¹

variable (E) in
/-- **Claim `Cl_rrm_RRstar_conv` (a), primed** (Bamler III, TeX l.4764):
`RowRadiusFloorSmoothStatement` for restriction-branch rows with bounded pole times. -/
def RowRadiusFloorSmoothStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ X : ∀ o, (P o).flow.SpaceTime, (∃ s ∈ I none, ((X none).time : ℝ) < s) →
      C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W →
      ∀ c : ℝ, 0 < c → (∀ᶠ k in atTop, ENNReal.ofReal c ≤ (ρ k).radius (X (some k))) →
      X none ∈ smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'

variable (E) in
/-- **`Lem_tdrrm` (g) from a radius floor, primed** (Bamler III, TeX l.4752):
`RowRadiusFloorGeometryStatement` for restriction-branch rows with bounded pole times. -/
def RowRadiusFloorGeometryStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ X : ∀ o, (P o).flow.SpaceTime, (∃ s ∈ I none, ((X none).time : ℝ) < s) →
      C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W →
      ∀ c : ℝ, 0 < c → Icc (((X none).time : ℝ) - c ^ 2) (X none).time ⊆ (P none).times →
      (∀ᶠ k in atTop, ENNReal.ofReal c ≤ (ρ k).radius (X (some k))) →
      ∀ h : X none ∈ (P none).flow.regularPart, ∃ Tstar ∈ Ioc (0 : ℝ) (c ^ 2),
        let 𝓢 := (P none).flow.regularPartSpacetime (hS.ordConnected_times none) (hIn none)
          (hS.regularPartsCompatible' none)
        Subtype.val '' 𝓢.extendedOpenParabolicNbhd ⟨X none, h⟩ (ENNReal.ofReal c) Tstar ⊆
            smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' ∧
          𝓢.IsExtendedOpenUnscathed ⟨X none, h⟩ (ENNReal.ofReal c) Tstar ∧
          𝓢.RmBoundedOn (𝓢.extendedOpenParabolicNbhd ⟨X none, h⟩ (ENNReal.ofReal c) Tstar)
            (c ^ 2)⁻¹

/-! ## The old statements imply the primed ones -/

theorem nashTransferCore_prime_of_old (h : NashTransferCoreStatement.{u} E) :
    NashTransferCoreStatement'.{u} E := by
  intro I P A C W hS τ₀ Y₀ hτ₀ ρ _ X hreg htop hconv ε hε
  exact h P C W hS τ₀ Y₀ hτ₀ (fun k => (ρ k).toNashSupportRow) X hreg htop hconv ε hε

theorem nashTransferEntropyConvergence_prime_of_old
    (h : NashTransferEntropyConvergenceStatement.{u} E) :
    NashTransferEntropyConvergenceStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ _ X r hr hbase hconv hnull
  exact h P C W hS hIn τ₀ Y₀ hτ₀ (fun k => (ρ k).toNashSupportRow) X r hr hbase hconv hnull

theorem nashTransferSmallScale_prime_of_old (h : NashTransferSmallScaleStatement.{u} E) :
    NashTransferSmallScaleStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ _ z hreg htop ε hε
  exact h P C W hS hIn τ₀ Y₀ hτ₀ (fun k => (ρ k).toNashSupportRow) z hreg htop ε hε

theorem thm1545b_prime_of_old (h : Thm1545bStatement.{u} E) : Thm1545bStatement'.{u} E := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  refine ⟨ε₀, hε₀, ?_⟩
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ _ R hR x r hr hlt hwin hnull hN
  exact h P C W hS hIn τ₀ Y₀ hτ₀ (fun k => (ρ k).toNashSupportRow) R hR x r hr hlt hwin hnull hN

theorem thm1545bIntrinsic_prime_of_old (h : Thm1545bIntrinsicStatement.{u} E) :
    Thm1545bIntrinsicStatement'.{u} E := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  refine ⟨ε₀, hε₀, ?_⟩
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ _ x r hr hlt hwin hnull hN
  exact h P C W hS hIn τ₀ Y₀ hτ₀ (fun k => (ρ k).toNashSupportRow) x r hr hlt hwin hnull hN

theorem rowRadiusFloorSmooth_prime_of_old (h : RowRadiusFloorSmoothStatement.{u} E) :
    RowRadiusFloorSmoothStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ _ X hlt hconv c hc hev
  exact h P C W hS hIn τ₀ Y₀ hτ₀ (fun k => (ρ k).toNashSupportRow) X hlt hconv c hc hev

theorem rowRadiusFloorGeometry_prime_of_old (h : RowRadiusFloorGeometryStatement.{u} E) :
    RowRadiusFloorGeometryStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ _ X hlt hconv c hc hwin hev hreg
  exact h P C W hS hIn τ₀ Y₀ hτ₀ (fun k => (ρ k).toNashSupportRow) X hlt hconv c hc hwin hev hreg

/-! ## The closures for the primed statements -/

/-- **The primed core, closed over the primed children (a) and (c).** -/
theorem nashTransferCore'_of_children
    (ha : NashTransferEntropyConvergenceStatement'.{u} E)
    (hc : NashTransferSmallScaleStatement'.{u} E) :
    NashTransferCoreStatement'.{u} E := by
  intro I P A C W hS τ₀ Y₀ hτ₀ ρ hTop X hreg htop hconv ε hε
  have hIn : ∀ o, (P o).times.Nontrivial := fun o =>
    hS.nontrivial_times o ⟨_, (X o).time.2⟩
  obtain ⟨r, hr, hbase, hnull, hN⟩ :=
    hc P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop (X none) hreg htop (ε / 2) (half_pos hε)
  refine ⟨r, hr, ?_⟩
  have hlim := ha P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop X r hr hbase hconv hnull
  have hlt : -ε < limitPointedNash (P none).flow (Module.finrank ℝ E) (X none) (r ^ 2) := by
    linarith
  filter_upwards [NashSupportRow.eventually_Icc_subset hS (fun k => (ρ k).toNashSupportRow) X
    hbase hconv, hlim.eventually (lt_mem_nhds hlt)] with k hk hk2
  exact ⟨hk, hk2.le⟩

/-- **The common step, primed** (`exists_seq_radius_floor_of_nash` for primed rows). -/
theorem exists_seq_radius_floor_of_nash' (ha : NashTransferEntropyConvergenceStatement'.{u} E)
    {ε : ℝ}
    (hreg : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
        [T2Space M] [CompactSpace M] [ConnectedSpace M]
        (D : RealTimeInterval) (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D),
        OrdConnected D.carrier → interior D.carrier ⊆ D.regular →
        RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
        ∀ K : KernelFunction M, IsEvolvingHeatKernelOn S.base.metric D.carrier K →
          ∀ (x : M) (t r : ℝ), 0 < r →
            Icc (t - r ^ 2) t ⊆ D.carrier →
            -ε ≤ pointedNashEntropy S.base.metric K (t - r ^ 2) t x →
            ENNReal.ofReal (ε * r) ≤ curvatureRadius S x t)
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {W : Set ℝ}
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial)
    {τ₀ Y₀ : ℝ} (hτ₀ : 0 < τ₀) (ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)))
    (hTop : ∃ T : ℝ, ∀ k, (ρ k).top ≤ T)
    (x : (P none).flow.SpaceTime) {r : ℝ} (hr : 0 < r)
    (hbase : (x.time : ℝ) - r ^ 2 ∈ (P none).times)
    (hnull : (P none).flow.kernel ⟨_, hbase⟩ x.time
        (show (x.time : ℝ) - r ^ 2 ≤ x.time from sub_le_self _ (sq_nonneg r)) x.point
        {y | (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∉
          smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0)
    (hN : -(ε / 2) ≤ limitPointedNash (P none).flow (Module.finrank ℝ E) x (r ^ 2))
    (hε : 0 < ε) :
    ∃ X : ∀ o, (P o).flow.SpaceTime, X none = x ∧
      C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W ∧
      ∀ᶠ k in atTop, ENNReal.ofReal (ε * r) ≤ (ρ k).radius (X (some k)) := by
  obtain ⟨X, hX0, hXc, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun n => hS.fullyDefined (some n))
    (fun n => (hIn (some n)).nonempty) hS.hConcentrated x
  subst hX0
  refine ⟨X, rfl, hXc, ?_⟩
  have hlim := ha P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop X r hr hbase hXc hnull
  have hlt : -ε < limitPointedNash (P none).flow (Module.finrank ℝ E) (X none) (r ^ 2) := by
    linarith
  filter_upwards [NashSupportRow.eventually_Icc_subset hS (fun k => (ρ k).toNashSupportRow) X
    hbase hXc, hlim.eventually (lt_mem_nhds hlt)] with k hk hk2
  exact hreg (ρ k).toNashSupportRow.M (ρ k).toNashSupportRow.timeInterval
    (ρ k).toNashSupportRow.solution (ρ k).ordConnected (fun _ h => h) (ρ k).isRicciFlowOn
    (ρ k).kernel (ρ k).isKernel _ _ r hr hk hk2.le

/-- **Theorem 15.45(b), primed, closed over the primed children** (Theorem 15.45(a) and
`Cl_rrm_RRstar_conv` (a)), as in `thm1545b_of_children`. -/
theorem thm1545b'_of_children (ha : NashTransferEntropyConvergenceStatement'.{u} E)
    (hsm : RowRadiusFloorSmoothStatement'.{u} E) : Thm1545bStatement'.{u} E := by
  obtain ⟨ε, hε, -, hreg⟩ := exists_entropy_regularity_scale_model.{u} (E := E)
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop R hR x r hr hlt hwin hnull hN
  obtain ⟨X, hX0, hXc, hev⟩ :=
    exists_seq_radius_floor_of_nash' ha hreg hS hIn hτ₀ ρ hTop x hr _ hnull hN hε
  subst hX0
  have hc : 0 < ε / 2 * r := by positivity
  have hev' : ∀ᶠ k in atTop, ENNReal.ofReal (ε / 2 * r) ≤ (ρ k).radius (X (some k)) :=
    hev.mono fun k hk => (ENNReal.ofReal_le_ofReal (by nlinarith)).trans hk
  exact ⟨hsm P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop X hlt hXc _ hc hev',
    ge_of_tendsto (hR X hlt hXc) hev'⟩

/-- **Theorem 15.45(b), intrinsic form, primed, closed over the primed children**, as in
`thm1545b_intrinsic_of_children`. -/
theorem thm1545b_intrinsic'_of_children (ha : NashTransferEntropyConvergenceStatement'.{u} E)
    (hsm : RowRadiusFloorSmoothStatement'.{u} E)
    (hgeo : RowRadiusFloorGeometryStatement'.{u} E) :
    Thm1545bIntrinsicStatement'.{u} E := by
  obtain ⟨ε, hε, hε1, hreg⟩ := exists_entropy_regularity_scale_model.{u} (E := E)
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop x r hr hlt hwin hnull hN
  obtain ⟨X, hX0, hXc, hev⟩ :=
    exists_seq_radius_floor_of_nash' ha hreg hS hIn hτ₀ ρ hTop x hr _ hnull hN hε
  subst hX0
  have hc : 0 < ε / 2 * r := by positivity
  have hev' : ∀ᶠ k in atTop, ENNReal.ofReal (ε / 2 * r) ≤ (ρ k).radius (X (some k)) :=
    hev.mono fun k hk => (ENNReal.ofReal_le_ofReal (by nlinarith)).trans hk
  have hsmooth := hsm P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop X hlt hXc _ hc hev'
  have hRp := (lemma923_chart_uniform_bounded hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' (X none) hsmooth hlt).1
  have hsq : (ε / 2 * r) ^ 2 ≤ r ^ 2 := by
    have h1 : ε / 2 * r ≤ r := by nlinarith
    exact pow_le_pow_left₀ hc.le h1 2
  have hwin' : Icc (((X none).time : ℝ) - (ε / 2 * r) ^ 2) ((X none).time : ℝ) ⊆
      (P none).times := fun y hy => hwin ⟨by linarith [hy.1], hy.2⟩
  exact ⟨hsmooth, hRp, hgeo P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop X hlt hXc _ hc hwin' hev' hRp⟩

end RicciFlow.Bamler.Structure
