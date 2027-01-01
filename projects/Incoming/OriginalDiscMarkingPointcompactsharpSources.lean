/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcompactsharp
import OriginalDiscMarkingPointgaporderSources

/-! # Sharp heat propagation for the compact curve evolution -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

universe uChart uResolution uPt uTar uModel uGrad

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

/-- Sharp heat propagation for the compact curve evolution. -/
def nativeDiscIsoMarkingPointcompactsharpContract : Prop :=
  nativeDiscIsoMarkingPointgaporderContract.{uChart, uResolution} ∧
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [CompactSpace Y] [T2Space Y] [PreconnectedSpace Y] {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D) (T : ℝ),
    Ioo 0 T ⊆ D.regular → IsSolutionOn S →
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, F) Y (S.family.metric t)
    ∀ P, nativeDiscPointHeat S T P →
    nativeDiscPointPeak μ (Module.finrank ℝ F) T P →
      nativeDiscPointPropagation S T

open private proper_unit_distance from OriginalProperLipschitzSources
open private same_heat from OriginalContinuousHeatTraceSources
open DifferentialGeometry.Integral.DivergenceTheorem
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

private lemma compact_upper {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (hS : IsSolutionOn S)
    {s b d : ℝ} (hs : s ∈ Ioo 0 d) (hb : b ∈ Ioo s d)
    (hG : Ioo 0 d ⊆ D.regular)
    (hsl : ∀ a ∈ Ioo 0 d, ∀ t ∈ Ioo a d, nativeForcingSlab S a t d)
    (hvar : nativeDiscPointCompactVariance S d) :
    ∀ h u v w, nativeCompactStart S s b d h u → nativeCompactStart S s b d (h * h) v →
      nativeCompactStart S s b d
        ⟨_, normGradSqFun_contMDiff (S.family.metric s) h.contMDiff⟩ w →
      (∀ r ∈ Ioo s d, ∀ x, u r x ^ 2 ≤ v r x) →
      ∀ x, (v b x - u b x ^ 2) / (2 * (b - s)) ≤ w b x := by
  intro h u v w hu hv hw hj
  obtain ⟨hl, K, hk, hr⟩ := (hsl s hs b hb).2 s ⟨le_rfl, hb.1⟩
  have hreg : Ioo s d ⊆ D.regular := fun _ ht => hG ⟨hs.1.trans ht.1, ht.2⟩
  have hrev := hvar s hs u v hu.2.1 hv.2.1 hj
  have hi : Ioc s b ⊆ Ioo s d := fun _ ht => ⟨ht.1, ht.2.trans_lt hb.2⟩
  refine native_variance_upper S hS s b d hb.1 hb.2 hreg ?_ u v w hu.2.1 hv.2.1 hw.2.1
    hv.2.2.2.2 hw.2.2.2.2 (fun t ht => hrev t (hi ht)) ?_
  · intro a ha
    exact (hsl s hs b hb).2 a ⟨ha.1.le, ha.2⟩
  intro ε he
  obtain ⟨C, hC⟩ := hw.2.2.2.2
  obtain ⟨N, hn, _, hN⟩ := native_initial_rate S hS s b K C (Ioo s d) hb.1 (hG hs) hk
    isOpen_Ioo hreg hi hl hr _ w hw.1 hw.2.2.1 hw.2.1.1 hw.2.2.2.1 hC hw.2.1.2
  obtain ⟨δ, hd, hδ⟩ := native_variance_trace S hS s b d K hb.1 hb.2 (hG hs) hreg hk hl hr
    h u v hu hv (ε / 2) (half_pos he)
  have hp : 0 < N + 1 := by positivity
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hb.1
    (lt_add_of_pos_right s (lt_min hd (div_pos (half_pos he) hp))))
  obtain ⟨hab, hsmall⟩ := lt_min_iff.mp ha'
  obtain ⟨had, han⟩ := lt_min_iff.mp (sub_lt_iff_lt_add'.mpr hsmall)
  have hcost := (lt_div_iff₀ hp).mp han
  refine ⟨a, ⟨ha, hab⟩, fun x => ?_⟩
  have ht := (abs_le.mp (hδ a ⟨ha, hab.le⟩ had x)).2
  have hw' : -(N * (a - s)) ≤ w a x - normGradSqFun (S.family.metric s) h x :=
    (abs_le.mp (hN a ⟨ha.le, hab.le⟩ x)).1
  linarith only [ht, hw', hcost, ha]

private lemma compact_propagation [PreconnectedSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (T : ℝ) (hr : Ioo 0 T ⊆ D.regular)
    (hS : IsSolutionOn S) (hvar : nativeDiscPointCompactVariance S T)
    (h : ∀ a ∈ Ioo 0 T, ∃ A K, nativeScalarSmoothing S a T A K) :
    nativeDiscPointPropagation S T := by
  classical
  intro s hs f hf V hV hV₀ b hb x y
  obtain ⟨hv, hslab, _⟩ := native_disc_marking_pointheat S T hr hS
  let μ := riemannianVolumeMeasure II M (S.family.metric s)
  have hμ : IsFiniteMeasure μ := hv.2.1 s hs
  obtain ⟨A, K, hsm⟩ := h s hs
  have hsl (r) (hr : r ∈ Ico s T) := hslab r ⟨hs.1.trans_le hr.1, hr.2⟩
  have hs' : s ∈ Ico s T := ⟨le_rfl, hs.2⟩
  obtain ⟨P, hP⟩ := native_scalar_paths S hS s T A K hsl hsm
  obtain ⟨_, _, hlin⟩ := native_proper_heat_operators S s T P hS hsl
    (fun r hr g => (hP r hr g).1)
  choose! L he h1 hpos _ using hlin s hs'
  choose u hu he' hui using fun g => (hP s hs' g).2.2
  have hL : ∀ r ∈ Ioo s T, ∀ z, nativeHeatFunctional μ (A s r) (L r z) := by
    intro r hr z
    have hr' : r ∈ Ico s T := ⟨hr.1.le, hr.2⟩
    refine ⟨h1 r hr' z, fun g h' => ⟨hpos r hr' z g h', ?_⟩⟩
    rw [he r hr' z g]
    exact (hP s hs' g).2.1 h' r hr z
  have huL (g) (r) (hr : r ∈ Ioo s T) (z) : u g r z = L r z g :=
    (he' g r hr z).trans (he r ⟨hr.1.le, hr.2⟩ z g).symm
  have hlc : nativeOpenLogSlab S ⊤ b (b - s) := by
    let W : TopologicalSpace.Opens M := ⊤
    have : CompactSpace W := isCompact_iff_compactSpace.mp (show IsCompact (W : Set M) from
      isCompact_univ)
    let l : C^∞⟮II, W; ℝ⟯ := ContMDiffMap.const 1
    refine ⟨l, 0, fun _ => le_rfl, fun z =>
      (isClosed_le l.2.continuous continuous_const).isCompact, ?_⟩
    intro r _ g m
    refine ⟨fun _ => 0, integrable_zero _ _ _, le_of_eq (integral_zero _ _), ?_⟩
    intro z
    refine ⟨le_rfl, ?_⟩
    rw [neg_zero]
    exact le_of_eq (Δ_g_const g (-1) z).symm
  have hm (v : M →ᵇ ℝ) (r : ℝ) (h' : r ∈ Ioo s T) (z : M) :=
    native_heat_moment μ (A s r) ((hsm s hs').2.1 r h') (L r z) (hL r h' z) v
  have hbound (v : M →ᵇ ℝ) (r : ℝ) (h' : r ∈ Ioo s T) (z : M) : |u v r z| ≤ ‖v‖ := by
    rw [huL v r h']
    exact (hm v r h' z).2.1
  have hj (v : M →ᵇ ℝ) (r : ℝ) (h' : r ∈ Ioo s T) (z : M) :
      u v r z ^ 2 ≤ u (v * v) r z := by
    rw [huL v r h', huL (v * v) r h']
    exact (hm v r h' z).1
  have start (v : M →ᵇ ℝ) (ht : HasCompactSupport v)
      (hd : ContMDiff II 𝓘(ℝ) ∞ v) : nativeCompactStart S s b T ⟨v, hd⟩ (u v) := by
    obtain ⟨hv, ht'⟩ := hui v hd
    refine ⟨ht, hu v, ht'.mono ?_, hv, ‖v‖, fun r h' =>
      hbound v r ⟨h'.1, h'.2.trans_lt hb.2⟩⟩
    exact fun _ h' => ⟨⟨h'.1.1, h'.1.2.trans_lt hb.2⟩, h'.2⟩
  have hup (x : M) : (L b x (f * f) - (L b x f) ^ 2) / (2 * (b - s)) ≤ 1 := by
    refine native_proper_unit_variance S s b (A s b) (b - s) ⊤ hb.1 hlc
      (Eventually.of_forall fun _ => trivial) hμ ((hsm s hs').2.1 b hb)
      (sub_pos.mpr hb.1) (L b x) (hL b hb x) ?_ f hf
    intro a w ha hd hw
    let h : C^∞⟮II, M; ℝ⟯ := ⟨a, hd⟩
    have hwc : HasCompactSupport w := HasCompactSupport.of_compactSpace _
    have hwd : ContMDiff II 𝓘(ℝ) ∞ w := by
      rw [funext hw]
      exact normGradSqFun_contMDiff _ hd
    have h2 : HasCompactSupport (⇑(a * a)) := ha.mul_right (f' := (a : M → ℝ))
    have hw' := start w hwc hwd
    have hw'' : (⟨w, hwd⟩ : C^∞⟮II, M; ℝ⟯) =
        ⟨_, normGradSqFun_contMDiff (S.family.metric s) h.contMDiff⟩ := by
      ext z
      exact hw z
    rw [hw''] at hw'
    rw [← huL (a * a) b hb, ← huL a b hb, ← huL w b hb]
    exact compact_upper S hS hs hb hr hslab hvar h _ _ _ (start a ha hd)
      (start _ h2 (h * h).contMDiff) hw' (hj a) x
  have hunit (z : M) : normGradSqFun (S.family.metric b) (u f b) z ≤ 1 := by
    apply le_trans _ (hup z)
    rw [← huL _ b hb, ← huL _ b hb]
    apply (le_div_iff₀' (mul_pos two_pos (sub_pos.mpr hb.1))).mpr
    exact hvar s hs _ _ (hu f) (hu (f * f)) (hj f) b hb z
  have heq (z) : V b z = u f b z := by
    rw [he' f b hb]
    exact same_heat S hS (hsl s hs') hV (hP s hs' f).1.1 (fun w => by
      rw [hV₀]
      exact congrArg (fun g : M →ᵇ ℝ => g w) (hP s hs' f).1.2.symm) b ⟨hb.1.le, hb.2⟩ z
  rw [heq, heq]
  exact proper_unit_distance _ _ hunit x y
end

/-- The same short-time heat caps suffice for all the compact source tests. -/
theorem native_disc_iso_marking_pointcompactsharp :
    nativeDiscIsoMarkingPointcompactsharpContract := by
  refine ⟨native_disc_iso_marking_pointgaporder, ?_⟩
  intro F _ _ _ Y _ _ _ _ _ _ D S T hr hS μ P hp hcap
  have h := native_disc_marking_pointcompactsharp S T hr hS P hp hcap
  exact compact_propagation S T hr hS h.1 h.2

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointcompactsharp))

end DifferentialGeometry.PDE.RicciFlow
end
